-- lean/improves_bingo/AbsSatBingo/Model/SupportGraph.lean
import AbsSatBingo.Model.ZombieMin

/-!
# El grafo de apoyos (camino 5, paso 3)

Un estado cerrado es una `SecStruct` sobre sus vivos y sus aristas: cada exigencia del cierre (pareja con vecino
común en cada paso, padre e hijo de documento, padre e hijo comunes de una arista) tiene un **testigo** vivo. Sobre
una parte `V` de los vivos (con las aristas entre ellos, `RV`):

* **`SuppG z V a y`** (arista del grafo de apoyos `a → y`): alguna exigencia del cierre de `a` (sola o con un vecino
  `b ≠ y`) tiene a `y` como **único** testigo en `V`. Las aristas son las del grafo de owners; el grafo dice cuáles son
  imprescindibles.
* **Hoja**: un vivo sin aristas de entrada (nadie depende solo de él).

Resultados:

* **`closedOn_erase`**: quitar una hoja deja la parte cerrada.
* **`MinZombie.supp`**: en un zombi mínimo **ningún vivo es una hoja** (quitarla y revisar dejaría el estado
  válido, contra `MinZombie.drop_invalid`).
* **`MinZombie.cycle`**: por tanto, el grafo de apoyos de un zombi mínimo tiene un ciclo.
* **`carried_of_peel`**: si el grafo de apoyos **se desmonta por hojas** (`Peel`) hasta un vivo por paso, el estado
  lleva una camarilla. Es la forma «sin ciclos ⟹ camarilla» que se puede demostrar, y generaliza `carried_of_spine`
  (la espina es el caso sin hojas que quitar: un vivo por paso, `carried_of_pinned`).
* **`carried_of_acyclicOn`**: la misma conclusión si **toda** parte cerrada de los vivos tiene el grafo sin ciclos.

**Dónde se rompe la forma estática.** «Grafo de apoyos de `z` sin ciclos ⟹ camarilla» no sale tal cual: un estado
con un vivo por paso (una camarilla) tiene ciclos (cada vivo es el único apoyo de los demás en su paso), y quitar una
hoja puede convertir en único a otro testigo, así que la aciclicidad no pasa a la parte que queda. Por eso la forma
demostrada es la hereditaria (`Peel`, o sin ciclos en toda parte cerrada), y el ciclo del zombi mínimo hay que leerlo
junto a que el zombi tiene un paso con elección.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Utils.Alias
open AbsSatBin.Cnf
open AbsSatBin.GraphMap.CnfMapBin

namespace GPathB

open Driver Machine

-- ============================================================
-- Un resultado de grafos finitos: sin ciclos hay un mínimo
-- ============================================================

/-- En una lista no vacía, una relación transitiva e irreflexiva en sus elementos tiene un elemento sin anteriores. -/
theorem exists_min_of_trans {α : Type} (T : α → α → Prop) (htr : ∀ a b c, T a b → T b c → T a c) :
    ∀ L : List α, L ≠ [] → (∀ x ∈ L, ¬ T x x) → ∃ m ∈ L, ∀ w ∈ L, ¬ T w m := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons x rest ih =>
    intro _ hirr
    by_cases hr : rest = []
    · subst hr
      refine ⟨x, List.mem_cons_self .., fun w hw => ?_⟩
      rw [List.mem_singleton.mp hw]; exact hirr x (List.mem_cons_self ..)
    · obtain ⟨m, hm, hmin⟩ := ih hr (fun y hy => hirr y (List.mem_cons_of_mem _ hy))
      by_cases hxm : T x m
      · refine ⟨x, List.mem_cons_self .., fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hirr w (List.mem_cons_self ..)
        · exact fun hwx => hmin w hw (htr _ _ _ hwx hxm)
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hxm
        · exact hmin w hw

/-- **Todo vértice con un anterior ⟹ hay un ciclo**, en una lista finita no vacía. -/
theorem exists_cycle_of_pred {α : Type} (E : α → α → Prop) (L : List α) (hne : L ≠ [])
    (h : ∀ y ∈ L, ∃ a ∈ L, E a y) : ∃ x ∈ L, Relation.TransGen E x x := by
  refine Classical.byContradiction fun hno => ?_
  obtain ⟨m, hm, hmin⟩ := exists_min_of_trans (Relation.TransGen E) (fun _ _ _ => Relation.TransGen.trans) L hne
    (fun x hx hxx => hno ⟨x, hx, hxx⟩)
  obtain ⟨a, ha, hE⟩ := h m hm
  exact hmin a ha (Relation.TransGen.single hE)

-- ============================================================
-- Partes cerradas y el grafo de apoyos
-- ============================================================

/-- Las aristas de `z` entre vivos de `V`. -/
def RV (z : GPathB) (V : PathNodeId → Prop) (v w : PathNodeId) : Prop := V v ∧ V w ∧ z.Adj v w

/-- **`V` es una parte cerrada de `z`**: con las aristas entre ellos, sus vivos cumplen las reglas del review. -/
def ClosedOn (z : GPathB) (V : PathNodeId → Prop) : Prop := SecStruct z V (RV z V)

theorem closedOn_of_closedState {z : GPathB} (h : ClosedState z) : ClosedOn z (· ∈ z.alive) := h

/-- **El grafo de apoyos**: `a → y` si alguna exigencia del cierre de `a` tiene a `y` como único testigo en `V`. Las
cinco exigencias son las de `SecStruct`: la pareja `(a, b)` en el paso de `y`, el padre y el hijo de documento de `a`,
y el padre y el hijo de `a` comunes con un vecino `b`. -/
def SuppG (z : GPathB) (V : PathNodeId → Prop) (a y : PathNodeId) : Prop :=
  V a ∧ V y ∧ a ≠ y ∧
  ((∃ b, V b ∧ b ≠ y ∧ z.Adj a b ∧ ∀ r, V r → r.id.step = y.id.step → z.Adj a r → z.Adj b r → r = y) ∨
   (∃ n, z.node? a = some n ∧ a.parent_id.isNone = false ∧ ∀ p ∈ n.parents, V p → z.Adj a p → p = y) ∨
   (∃ n, z.node? a = some n ∧ a.id.step ≠ z.current_step - 1 ∧ ∀ s ∈ n.sons, V s → z.Adj a s → s = y) ∨
   (∃ b n, V b ∧ b ≠ y ∧ z.Adj a b ∧ a ≠ b ∧ z.node? a = some n ∧ 1 ≤ a.id.step ∧
      ∀ p ∈ n.parents, V p → z.Adj a p → z.Adj p b → p = y) ∨
   (∃ b n, V b ∧ b ≠ y ∧ z.Adj a b ∧ a ≠ b ∧ z.node? a = some n ∧ a.id.step + 1 < z.current_step ∧
      ∀ s ∈ n.sons, V s → z.Adj a s → z.Adj s b → s = y))

/-- `V` sin `y`. -/
def Erase (V : PathNodeId → Prop) (y : PathNodeId) (v : PathNodeId) : Prop := V v ∧ v ≠ y

/-- **Quitar una hoja deja la parte cerrada.** -/
theorem closedOn_erase {z : GPathB} {V : PathNodeId → Prop} (hc : ClosedOn z V) {y : PathNodeId}
    (hy : ¬ ∃ a, SuppG z V a y) : ClosedOn z (Erase V y) := by
  classical
  refine ⟨fun hv => hc.alive hv.1, fun hv => ⟨hv, hv, (hc.refl hv.1).2.2⟩,
    fun h => ⟨h.2.1, h.1, (adj_symm _ _ _).mp h.2.2⟩, fun h => ⟨h.1, h.2.1⟩, fun h => h.2.2, ?_, ?_, ?_, ?_⟩
  · -- pareja
    intro a b hab l h0 h1
    obtain ⟨r, hrl, har, hbr⟩ := hc.pair ⟨hab.1.1, hab.2.1.1, hab.2.2⟩ l h0 h1
    by_cases hry : r = y
    · subst hry
      have hall : ¬ ∀ r', V r' → r'.id.step = r.id.step → z.Adj a r' → z.Adj b r' → r' = r := fun hall =>
        hy ⟨a, hab.1.1, har.2.1, hab.1.2, Or.inl ⟨b, hab.2.1.1, hab.2.1.2, hab.2.2, hall⟩⟩
      obtain ⟨r', hr'⟩ := Classical.not_forall.mp hall
      by_cases hV : V r'
      · by_cases hs : r'.id.step = r.id.step
        · by_cases ha : z.Adj a r'
          · by_cases hb : z.Adj b r'
            · by_cases he : r' = r
              · exact absurd (fun _ _ _ _ => he) hr'
              · exact ⟨r', hs.trans hrl, ⟨hab.1, ⟨hV, he⟩, ha⟩, ⟨hab.2.1, ⟨hV, he⟩, hb⟩⟩
            · exact absurd (fun _ _ _ hb' => absurd hb' hb) hr'
          · exact absurd (fun _ _ ha' => absurd ha' ha) hr'
        · exact absurd (fun _ hs' => absurd hs' hs) hr'
      · exact absurd (fun hV' => absurd hV' hV) hr'
    · exact ⟨r, hrl, ⟨hab.1, ⟨har.2.1, hry⟩, har.2.2⟩, ⟨hab.2.1, ⟨hbr.2.1, hry⟩, hbr.2.2⟩⟩
  · -- documento
    intro a ha
    obtain ⟨n, hn, hp, hs⟩ := hc.node ha.1
    refine ⟨n, hn, fun hpi => ?_, fun hst => ?_⟩
    · obtain ⟨p, hpn, hap⟩ := hp hpi
      by_cases hpy : p = y
      · subst hpy
        have hall : ¬ ∀ p' ∈ n.parents, V p' → z.Adj a p' → p' = p := fun hall =>
          hy ⟨a, ha.1, hap.2.1, ha.2, Or.inr (Or.inl ⟨n, hn, hpi, hall⟩)⟩
        refine Classical.byContradiction fun hno => hall fun p' hp' hV ha' => Classical.byContradiction fun he =>
          hno ⟨p', hp', ha, ⟨hV, he⟩, ha'⟩
      · exact ⟨p, hpn, ha, ⟨hap.2.1, hpy⟩, hap.2.2⟩
    · obtain ⟨s, hsn, has⟩ := hs hst
      by_cases hsy : s = y
      · subst hsy
        have hall : ¬ ∀ s' ∈ n.sons, V s' → z.Adj a s' → s' = s := fun hall =>
          hy ⟨a, ha.1, has.2.1, ha.2, Or.inr (Or.inr (Or.inl ⟨n, hn, hst, hall⟩))⟩
        refine Classical.byContradiction fun hno => hall fun s' hs' hV ha' => Classical.byContradiction fun he =>
          hno ⟨s', hs', ha, ⟨hV, he⟩, ha'⟩
      · exact ⟨s, hsn, ha, ⟨has.2.1, hsy⟩, has.2.2⟩
  · -- padre común
    intro x w n hxw hne hn hx1
    obtain ⟨p, hpn, hxp, hpw⟩ := hc.par ⟨hxw.1.1, hxw.2.1.1, hxw.2.2⟩ hne hn hx1
    by_cases hpy : p = y
    · subst hpy
      have hall : ¬ ∀ p' ∈ n.parents, V p' → z.Adj x p' → z.Adj p' w → p' = p := fun hall =>
        hy ⟨x, hxw.1.1, hxp.2.1, hxw.1.2,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨w, n, hxw.2.1.1, hxw.2.1.2, hxw.2.2, hne, hn, hx1, hall⟩)))⟩
      refine Classical.byContradiction fun hno => hall fun p' hp' hV h1 h2 => Classical.byContradiction fun he =>
        hno ⟨p', hp', ⟨hxw.1, ⟨hV, he⟩, h1⟩, ⟨⟨hV, he⟩, hxw.2.1, h2⟩⟩
    · exact ⟨p, hpn, ⟨hxw.1, ⟨hxp.2.1, hpy⟩, hxp.2.2⟩, ⟨⟨hpw.1, hpy⟩, hxw.2.1, hpw.2.2⟩⟩
  · -- hijo común
    intro x w n hxw hne hn hx1
    obtain ⟨s, hsn, hxs, hsw⟩ := hc.son ⟨hxw.1.1, hxw.2.1.1, hxw.2.2⟩ hne hn hx1
    by_cases hsy : s = y
    · subst hsy
      have hall : ¬ ∀ s' ∈ n.sons, V s' → z.Adj x s' → z.Adj s' w → s' = s := fun hall =>
        hy ⟨x, hxw.1.1, hxs.2.1, hxw.1.2,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨w, n, hxw.2.1.1, hxw.2.1.2, hxw.2.2, hne, hn, hx1, hall⟩)))⟩
      refine Classical.byContradiction fun hno => hall fun s' hs' hV h1 h2 => Classical.byContradiction fun he =>
        hno ⟨s', hs', ⟨hxw.1, ⟨hV, he⟩, h1⟩, ⟨⟨hV, he⟩, hxw.2.1, h2⟩⟩
    · exact ⟨s, hsn, ⟨hxw.1, ⟨hxs.2.1, hsy⟩, hxs.2.2⟩, ⟨⟨hsw.1, hsy⟩, hxw.2.1, hsw.2.2⟩⟩

/-- En una parte cerrada con al menos dos pasos, todo vivo deja otro vivo de la parte en otro paso. -/
theorem exists_other {z : GPathB} {V : PathNodeId → Prop} (hc : ClosedOn z V) (hcs : 2 ≤ z.current_step)
    {y : PathNodeId} (hy : V y) : ∃ r, V r ∧ r ≠ y := by
  let l : Int := if y.id.step = 0 then 1 else 0
  have hl0 : 0 ≤ l := by simp only [l]; split <;> omega
  have hl1 : l < z.current_step := by simp only [l]; split <;> omega
  have hly : l ≠ y.id.step := by simp only [l]; split <;> omega
  obtain ⟨r, hrl, hyr, _⟩ := hc.pair (hc.refl hy) l hl0 hl1
  exact ⟨r, hyr.2.1, fun h => hly (by rw [← hrl, h])⟩

-- ============================================================
-- En el zombi mínimo no hay hojas, y hay un ciclo
-- ============================================================

/-- **En un zombi mínimo ningún vivo es una hoja del grafo de apoyos.** Si `y` lo fuera, los demás vivos seguirían
cerrados sin él, esa parte cerrada sobreviviría a quitar `y` y revisar, y el estado quedaría válido. -/
theorem MinZombie.supp {g₀ z : GPathB} (hm : MinZombie g₀ z) (hfi : FamInv g₀ z) (hcs : 2 ≤ z.current_step)
    {y : PathNodeId} (hy : y ∈ z.alive) : ∃ a, SuppG z (· ∈ z.alive) a y := by
  refine Classical.byContradiction fun hno => ?_
  have hcl : ClosedOn z (· ∈ z.alive) := hfi.closed hm.2.1.1
  have he := closedOn_erase hcl hno
  have hs : SecStruct (dropRev z [y]) (Erase (· ∈ z.alive) y) (RV z (Erase (· ∈ z.alive) y)) :=
    secStruct_review (sec_dirty (sec_killVertex he (fun h => h.2 rfl)) true)
  obtain ⟨r, hr, hry⟩ := exists_other hcl hcs hy
  have hv := isValid_of_sec hs (y := r) ⟨hr, hry⟩
  rw [hm.drop_invalid hfi.inv.nodup hy (List.mem_singleton_self y)] at hv
  exact absurd hv (by simp)

/-- **El grafo de apoyos de un zombi mínimo tiene un ciclo.** -/
theorem MinZombie.cycle {g₀ z : GPathB} (hm : MinZombie g₀ z) (hfi : FamInv g₀ z) (hcs : 2 ≤ z.current_step) :
    ∃ x ∈ z.alive, Relation.TransGen (SuppG z (· ∈ z.alive)) x x := by
  have hne : z.alive ≠ [] := by
    obtain ⟨q, hq, _⟩ := exists_alive_at hm.2.1.1 (k := 0) (Int.le_refl 0) (by omega)
    exact List.ne_nil_of_mem hq
  exact exists_cycle_of_pred _ _ hne (fun y hy => by
    obtain ⟨a, ha⟩ := hm.supp hfi hcs hy
    exact ⟨a, ha.1, ha⟩)

-- ============================================================
-- La forma contrapositiva: desmontar por hojas da una camarilla
-- ============================================================

/-- **El grafo de apoyos se desmonta por hojas**: quitando hojas una a una se llega a un vivo por paso. -/
inductive Peel (z : GPathB) : (PathNodeId → Prop) → Prop
  | pinned {V : PathNodeId → Prop} : PinnedFrom V 0 → Peel z V
  | leaf {V : PathNodeId → Prop} (y : PathNodeId) : V y → (¬ ∃ a, SuppG z V a y) → Peel z (Erase V y) → Peel z V

/-- **Desmontable por hojas ⟹ camarilla.** Generaliza `carried_of_spine`: la espina es el caso `pinned`. -/
theorem carried_of_peel {z : GPathB} (hdocs : AliveDocs z) (hb : Below z) (hz : AboveZero z) (hls : LinksStep z)
    (hcs : 2 ≤ z.current_step) {V : PathNodeId → Prop} (hp : Peel z V) :
    ClosedOn z V → (∃ v, V v) → ∃ S, Carried z S := by
  induction hp with
  | pinned hpin =>
    intro hc ⟨v, hv⟩
    obtain ⟨C, hC, _⟩ := carried_of_pinned hdocs hb hz hls hc hpin hv
    exact ⟨C, hC⟩
  | leaf y hy hno _ ih =>
    intro hc _
    obtain ⟨r, hr, hry⟩ := exists_other hc hcs hy
    exact ih (closedOn_erase hc hno) ⟨r, hr, hry⟩

/-- Sin ciclos en el grafo de apoyos de una parte no vacía hay una hoja. -/
theorem exists_leaf_of_acyclic {z : GPathB} {V : PathNodeId → Prop} (hV : ∀ v, V v → v ∈ z.alive)
    (hne : ∃ v, V v) (hac : ∀ x, V x → ¬ Relation.TransGen (SuppG z V) x x) :
    ∃ y, V y ∧ ¬ ∃ a, SuppG z V a y := by
  classical
  let L := z.alive.filter (fun v => decide (V v))
  have hmem : ∀ v, v ∈ L ↔ V v := fun v => by
    simp only [L, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hV v h, h⟩⟩
  obtain ⟨v, hv⟩ := hne
  obtain ⟨m, hm, hmin⟩ := exists_min_of_trans (Relation.TransGen (SuppG z V)) (fun _ _ _ => Relation.TransGen.trans)
    L (List.ne_nil_of_mem ((hmem v).mpr hv)) (fun x hx => hac x ((hmem x).mp hx))
  exact ⟨m, (hmem m).mp hm, fun ⟨a, ha⟩ => hmin a ((hmem a).mpr ha.1) (Relation.TransGen.single ha)⟩

/-- **Sin ciclos en toda parte cerrada con elección ⟹ camarilla.** Si toda parte cerrada de los vivos que no es ya un
vivo por paso tiene su grafo de apoyos sin ciclos, el estado cerrado y válido lleva una camarilla. -/
theorem carried_of_acyclicOn {z : GPathB} (hdocs : AliveDocs z) (hb : Below z) (hz : AboveZero z)
    (hls : LinksStep z) (hcs : 2 ≤ z.current_step) (hcl : ClosedState z) (hv : z.isValid = true)
    (hac : ∀ V : PathNodeId → Prop, (∀ v, V v → v ∈ z.alive) → ClosedOn z V → ¬ PinnedFrom V 0 →
      ∀ x, V x → ¬ Relation.TransGen (SuppG z V) x x) :
    ∃ S, Carried z S := by
  classical
  -- inducción en el número de vivos de la parte
  have key : ∀ n : Nat, ∀ V : PathNodeId → Prop, (∀ v, V v → v ∈ z.alive) →
      (z.alive.filter (fun v => decide (V v))).length ≤ n → ClosedOn z V → (∃ v, V v) → Peel z V := by
    intro n
    induction n with
    | zero =>
      intro V hV hn _ ⟨v, hv⟩
      have : v ∈ z.alive.filter (fun v => decide (V v)) := List.mem_filter.mpr ⟨hV v hv, by simp [hv]⟩
      have := List.length_pos_of_mem this
      omega
    | succ n ih =>
      intro V hV hn hc hne
      by_cases hpin : PinnedFrom V 0
      · exact Peel.pinned hpin
      · obtain ⟨y, hy, hno⟩ := exists_leaf_of_acyclic hV hne (hac V hV hc hpin)
        refine Peel.leaf y hy hno (ih _ (fun v hv => hV v hv.1) ?_ (closedOn_erase hc hno)
          (exists_other hc hcs hy |>.imp fun r h => ⟨h.1, h.2⟩))
        have hlt : (z.alive.filter (fun v => decide (Erase V y v))).length <
            (z.alive.filter (fun v => decide (V v))).length := by
          have e : z.alive.filter (fun v => decide (Erase V y v)) =
              (z.alive.filter (fun v => decide (V v))).filter (fun v => v != y) := by
            rw [List.filter_filter]
            congr 1; funext v
            by_cases hVv : V v <;> by_cases hvy : v = y <;> simp [Erase, hVv, hvy]
          rw [e]
          exact List.length_filter_lt_length_iff_exists.mpr
            ⟨y, List.mem_filter.mpr ⟨hV y hy, by simp [hy]⟩, by simp⟩
        omega
  obtain ⟨q, hq, _⟩ := exists_alive_at hv (k := 0) (Int.le_refl 0) (by omega)
  exact carried_of_peel hdocs hb hz hls hcs
    (key _ _ (fun _ h => h) (Nat.le_refl _) hcl ⟨q, hq⟩) hcl ⟨q, hq⟩

-- ============================================================
-- Paso 4: la reducción del lector a hojas en los zombis de la familia
-- ============================================================

variable {φ : Cnf}

/-- **Sin zombis visitados si todo zombi de la familia tiene una hoja.** El mínimo no tiene ninguna
(`MinZombie.supp`). -/
theorem noZombie_of_famLeaf (hb : Bounded φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ)
    (hleaf : ∀ z, DropFam kv.2 z → Zombie z → ∃ y ∈ z.alive, ¬ ∃ a, SuppG z (· ∈ z.alive) a y) :
    ∀ h, Visited kv.2 h → NoZombie h := by
  intro h hvis hv
  refine Classical.byContradiction fun hnc => ?_
  obtain ⟨hi, hcs2, hcomp⟩ := final_data hb hkv
  obtain ⟨z, hm⟩ := exists_minZombie ⟨h, DropFam.root hvis ⟨hv, hnc⟩, hv, hnc⟩
  have hfi := famInv hi hcs2 hcomp hm.1
  obtain ⟨y, hy, hno⟩ := hleaf z hm.1 hm.2.1
  exact hno (hm.supp hfi (by rw [hfi.step]; exact hcs2) hy)

/-- **El lector original decide `φ` si todo zombi de su familia tiene una hoja en el grafo de apoyos.** Calcado de
`readerVerdict_iff_classUP`: la solidez es la general y la completitud pasa por `NoZombie`. -/
theorem readerVerdict_iff_of_famLeaf (hb : Bounded φ)
    (hleaf : ∀ kv ∈ run φ, ∀ z, DropFam kv.2 z → Zombie z → ∃ y ∈ z.alive, ¬ ∃ a, SuppG z (· ∈ z.alive) a y) :
    readerVerdict φ = true ↔ Satisfiable φ :=
  ⟨readerVerdict_sound hb, fun hs => readerVerdict_of_sat_noZombie φ hb hs
    (fun kv hkv h hvis => noZombie_of_famLeaf hb hkv (hleaf kv hkv) h hvis)⟩

/-- **La misma reducción con «sin ciclos»**: si ningún zombi de la familia tiene un ciclo en su grafo de apoyos, el
lector decide. -/
theorem readerVerdict_iff_of_famAcyclic (hb : Bounded φ)
    (hac : ∀ kv ∈ run φ, ∀ z, DropFam kv.2 z → Zombie z →
      ∀ x ∈ z.alive, ¬ Relation.TransGen (SuppG z (· ∈ z.alive)) x x) :
    readerVerdict φ = true ↔ Satisfiable φ := by
  refine readerVerdict_iff_of_famLeaf hb fun kv hkv z hd hz => ?_
  obtain ⟨q, hq, _⟩ := exists_alive_at hz.1 (k := 0) (Int.le_refl 0) (by
    obtain ⟨hi, hcs2, hcomp⟩ := final_data hb hkv
    rw [(famInv hi hcs2 hcomp hd).step]; omega)
  obtain ⟨y, hy, hno⟩ := exists_leaf_of_acyclic (fun _ h => h) ⟨q, hq⟩ (hac kv hkv z hd hz)
  exact ⟨y, hy, hno⟩

/-- **Comprobación: el camino 1 cae dentro.** En `ClassUP` la familia no tiene zombis (`ZombieFacts`: la propagación
no llega a conflicto y `φ ∧ (literales fijados)` es insatisfacible), así que la hipótesis de hojas se cumple sin
más. -/
theorem famLeaf_of_classUP (hb : Bounded φ) (hC : ClassUP φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ) {z : GPathB}
    (hd : DropFam kv.2 z) (hz : Zombie z) : ∃ y ∈ z.alive, ¬ ∃ a, SuppG z (· ∈ z.alive) a y := by
  have hf := zombieFacts_of_fam hb hkv hd hz
  obtain ⟨a, hsat, hL⟩ := hC _ hf.noConflict
  exact absurd ⟨a, hsat, fun l h1 h2 => hL l ⟨h1, h2⟩⟩ hf.unsat

-- ============================================================
-- Paso 5 (pendiente, no se ataca): el ciclo retorcido
-- ============================================================

/-- **Ciclo retorcido** (pendiente). Dos vivos `u`, `v` del mismo ciclo del grafo de apoyos que no son vecinos: los
apoyos no cierran al dar la vuelta, y la distancia entre sus pasos pasa de la ventana (`w`). Es la forma que tomaría
en la máquina la construcción `C(H;K)` de Atserias–Kolaitis, Lemas 13–14
(`docs/reference/arxiv_teoremas_lector.md` §1). En un estado con un vivo por paso no hay ninguno: todos son vecinos. -/
def TwistedCycle (z : GPathB) (w : Int) : Prop :=
  ∃ x u v, Relation.TransGen (SuppG z (· ∈ z.alive)) x u ∧ Relation.TransGen (SuppG z (· ∈ z.alive)) u x ∧
    Relation.TransGen (SuppG z (· ∈ z.alive)) x v ∧ Relation.TransGen (SuppG z (· ∈ z.alive)) v x ∧
    ¬ z.Adj u v ∧ w ≤ (u.id.step - v.id.step).natAbs

/-- **El teorema de obstrucción buscado** (enunciado, pendiente): todo zombi mínimo tiene un ciclo retorcido más
largo que la ventana de tres pasos. Solo se ha demostrado que tiene un ciclo (`MinZombie.cycle`). -/
def TwistedObstruction (g₀ : GPathB) : Prop := ∀ z, MinZombie g₀ z → TwistedCycle z 3

end GPathB

-- ============================================================
-- Guardas de axiomas
-- ============================================================

/--
info: 'AbsSatBingo.Model.GPathB.zombieFacts_of_readG_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.zombieFacts_of_readG_none

/--
info: 'AbsSatBingo.Model.GPathB.exists_minZombie_of_readG_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.exists_minZombie_of_readG_none

/--
info: 'AbsSatBingo.Model.GPathB.MinZombie.drop_invalid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.MinZombie.drop_invalid

/--
info: 'AbsSatBingo.Model.GPathB.MinZombie.pin_invalid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.MinZombie.pin_invalid

/--
info: 'AbsSatBingo.Model.GPathB.MinZombie.supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.MinZombie.supp

/--
info: 'AbsSatBingo.Model.GPathB.MinZombie.cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.MinZombie.cycle

/--
info: 'AbsSatBingo.Model.GPathB.carried_of_peel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.carried_of_peel

/--
info: 'AbsSatBingo.Model.GPathB.carried_of_acyclicOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.carried_of_acyclicOn

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_iff_of_famLeaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_iff_of_famLeaf

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_iff_of_famAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_iff_of_famAcyclic

/--
info: 'AbsSatBingo.Model.GPathB.famLeaf_of_classUP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.famLeaf_of_classUP

end AbsSatBingo.Model
