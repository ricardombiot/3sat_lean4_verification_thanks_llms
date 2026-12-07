-- lean/improves_bingo/AbsSatBingo/Model/ForbidOnRes.lean
import AbsSatBingo.Model.ResWidth
import AbsSatBingo.Model.ForbidOnUnitOff

/-!
# El review contiene la resolución de anchura 2 (camino 2, Lema 0w)

`ForbidOnUnit` demostró el lema 0: el review contiene la propagación unitaria (`fixedLit_of_derives`). Aquí, el paso
siguiente: el review contiene la **resolución de anchura 2** (`Res2`), y el lector original decide la clase
correspondiente (`ClassRes2`).

**La noción de «respetar».** Una pareja de vecinos vivos `y`, `z` (o un vivo solo) **falsea** una cláusula `C` si cada
literal de `C` lo pone falso toda rama que pasa por `y` o toda rama que pasa por `z` (`PairFals`, lo que leen sus dos
ventanas juntas). `Resp2 g C`: ninguna pareja de vecinos vivos falsea `C`. Un literal fijado (`FixedLit`) es el caso
de un solo vivo.

**Por qué anchura 2.** La prueba solo usa lo que el estado ya da para toda fórmula: `ClosedState` (toda pareja de
vecinos tiene un vecino común en cada paso), `Coh` y `NoProhib`. En el paso de resolución aparece un tercer vivo (el
vecino común en el paso de la variable resuelta, o en el tercer paso de la cláusula); con cláusulas de **dos
variables** los tres se reducen a una pareja (`collapse`: dos vecinos que leen la misma variable no la pueden falsear
con valores contrarios). Con tres variables haría falta un vecino común a **tres** vivos, que el estado no da (la sonda
`probe_res_width.jl` lo mide: `ext3_fail > 0`).

`Res2` es la resolución de anchura 2 (`ResW φ 2`) **menos** un caso: resolver entre sí dos axiomas de tres variables
(`(x ∨ a ∨ b)` con `(¬x ∨ a ∨ b)`). Contiene la propagación unitaria.

* **`resp2_of_res2`** (lema 0w): en un estado cerrado con `Coh` y `NoProhib`, con los unitarios fijados, toda
  cláusula de `Res2` se respeta. **`not_res2Ref`**: un estado válido no deriva la vacía.
* **`classRes2_of_classUP`**: `ClassUP ⊆ ClassRes2 ⊆ ClassRes φ 2`.
* **`noZombie_classRes2`**, **`readerVerdict_iff_classRes2`**: el lector original decide `ClassRes2`, sin hipótesis.

**Con los dos axiomas resueltos entre sí** (`Res2A`: `Res2` más el paso axioma–axioma y debilitar). El caso nuevo no
pasa por un vecino común a tres vivos: si un axioma no cabe en dos variables, el vecino común `w` de la pareja en su
tercer paso lee el axioma entero y falsea toda la resolvente y el contrario de la variable resuelta; un vecino de
`w` en el tercer paso del otro axioma no puede poner cierto ninguno de sus literales (`axAx_step`).

* **`resp2_of_res2A`**, **`not_res2ARef`**, **`noZombie_classRes2A`**, **`readerVerdict_iff_classRes2A`**.
* **`classRes2A_of_tdec`**: la prueba por bolsas de `ResWidth.lean` solo guarda resolventes de dos variables, así que
  anchura de árbol ≤ 2 está en `ClassRes2A` (y en `ClassRes φ 2`, `classRes_two_of_tdec`).
* **`readerVerdict_iff_of_tdec`**: **el lector original es exacto en toda fórmula con descomposición de bolsas de 3
  variables, sin acolchado (`tdCnf`)**.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Utils.Alias
open AbsSatBin.Cnf
open AbsSatBin.GraphMap.CnfMapBin
open AbsSatBin.GraphMap.CnfSelBin

variable {φ : Cnf}

-- ============================================================
-- La resolución de anchura 2 que contiene el review
-- ============================================================

/-- **Resolución de anchura 2** desde `φ ∧ L`, sin resolver entre sí dos axiomas: toda cláusula derivada tiene a lo
sumo dos variables; un axioma de tres variables solo se resuelve con una derivada. -/
inductive Res2 (φ : Cnf) (L : Lit → Prop) : WCl → Prop
  | unit {l : Lit} : L l → Res2 φ L [l]
  | ax {c : Clause} : c ∈ φ.clauses → WidthLe 2 (lits c) → Res2 φ L (lits c)
  | res {l : Lit} {C₁ C₂ : WCl} : Res2 φ L C₁ → Res2 φ L C₂ → WidthLe 2 (resolvent l C₁ C₂) →
      Res2 φ L (resolvent l C₁ C₂)
  | resAx {l : Lit} {c : Clause} {C₂ : WCl} : c ∈ φ.clauses → Res2 φ L C₂ →
      WidthLe 2 (resolvent l (lits c) C₂) → Res2 φ L (resolvent l (lits c) C₂)

/-- **La clase de `Res2`**: con cualquier conjunto de unitarios, si `Res2` no deriva la vacía hay solución que los
cumple. -/
def ClassRes2 (φ : Cnf) : Prop :=
  ∀ L : Lit → Prop, ¬ Res2 φ L [] → ∃ a, Sat a φ ∧ ∀ l, L l → litVal a l = true

theorem res2_width {L : Lit → Prop} {C : WCl} (h : Res2 φ L C) : WidthLe 2 C := by
  cases h with
  | unit _ => exact widthLe_of_length (by simp)
  | ax _ hw => exact hw
  | res _ _ hw => exact hw
  | resAx _ _ hw => exact hw

theorem res2_bounded (hb : Bounded φ) {L : Lit → Prop} (hL : ∀ l, L l → l.v < φ.nVars) {C : WCl}
    (h : Res2 φ L C) : ∀ m ∈ C, m.v < φ.nVars := by
  induction h with
  | unit hl =>
    intro m hm
    rw [List.mem_singleton] at hm
    rw [hm]; exact hL _ hl
  | ax hc _ => exact lits_bounded (hb _ hc)
  | res _ _ _ ih₁ ih₂ =>
    intro m hm
    rcases mem_resolvent.mp hm with ⟨h, _⟩ | ⟨h, _⟩
    · exact ih₁ m h
    · exact ih₂ m h
  | resAx hc _ _ ih =>
    intro m hm
    rcases mem_resolvent.mp hm with ⟨h, _⟩ | ⟨h, _⟩
    · exact lits_bounded (hb _ hc) m h
    · exact ih m h

/-- `Res2` es resolución de anchura 2. -/
theorem res2_resW {L : Lit → Prop} {C : WCl} (h : Res2 φ L C) : ResW φ 2 L C := by
  induction h with
  | unit hl => exact ResW.unit hl
  | ax hc _ => exact ResW.ax hc
  | res _ _ hw ih₁ ih₂ => exact ResW.res ih₁ ih₂ hw
  | resAx hc _ hw ih => exact ResW.res (ResW.ax hc) ih hw

theorem classRes_of_classRes2 (h : ClassRes2 φ) : ClassRes φ 2 :=
  fun L hn => h L (fun hr => hn (res2_resW hr))

/-- Resolver con una cláusula que solo repite `¬m` quita `m`. -/
theorem resolvent_unit {m : Lit} {K C' : WCl} (h : ∀ x ∈ C', x = litNeg m) :
    resolvent m K C' = K.filter (· != m) := by
  unfold resolvent
  have : C'.filter (· != litNeg m) = [] := List.filter_eq_nil_iff.mpr (fun x hx => by simp [h x hx])
  rw [this, List.append_nil]

/-- Quitar de `K` (de a lo sumo dos literales) los distintos de `l`. -/
theorem strip2 {L : Lit → Prop} {l : Lit} : ∀ (n : Nat) (K : WCl), K.length ≤ n → n ≤ 2 → Res2 φ L K →
    (∀ m ∈ K, m ≠ l → ∃ C', Res2 φ L C' ∧ ∀ x ∈ C', x = litNeg m) → ∃ C, Res2 φ L C ∧ ∀ x ∈ C, x = l
  | 0, K, hn, _, hK, _ => ⟨K, hK, fun x hx => by
      have : K = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; cases hx⟩
  | n + 1, K, hn, hn2, hK, hneg => by
    by_cases hall : ∀ x ∈ K, x = l
    · exact ⟨K, hK, hall⟩
    · obtain ⟨m, hm, hne⟩ : ∃ m ∈ K, m ≠ l :=
        Classical.byContradiction fun h => hall fun m hm => Classical.byContradiction fun e => h ⟨m, hm, e⟩
      obtain ⟨C', hC', hC'e⟩ := hneg m hm hne
      have hlt : (K.filter (· != m)).length < K.length := filter_len_lt hm (by simp)
      have hK' : Res2 φ L (K.filter (· != m)) := by
        rw [← resolvent_unit hC'e]
        exact Res2.res hK hC' (by rw [resolvent_unit hC'e]; exact widthLe_of_length (by omega))
      exact strip2 n _ (by omega) (by omega) hK' (fun x hx hxl => hneg x (List.mem_filter.mp hx).1 hxl)

/-- Lo que la propagación unitaria deriva lo deriva `Res2` (como cláusula que solo repite el literal). -/
theorem derives_res2 {L : Lit → Prop} {l : Lit} (h : Derives φ L l) : ∃ C, Res2 φ L C ∧ ∀ x ∈ C, x = l := by
  induction h with
  | @base l h => exact ⟨[l], Res2.unit h, by simp⟩
  | @unit c l hc _ _ ih =>
    by_cases hall : ∀ x ∈ lits c, x = l
    · exact ⟨lits c, Res2.ax hc ⟨[l.v], by simp, fun x hx => by simp [hall x hx]⟩, hall⟩
    · obtain ⟨m, hm, hne⟩ : ∃ m ∈ lits c, m ≠ l :=
        Classical.byContradiction fun h => hall fun m hm => Classical.byContradiction fun e => h ⟨m, hm, e⟩
      obtain ⟨C', hC', hC'e⟩ := ih m hm hne
      have hlt : ((lits c).filter (· != m)).length < 3 := by
        have := filter_len_lt (p := (· != m)) hm (by simp)
        simpa [lits] using this
      have hK : Res2 φ L ((lits c).filter (· != m)) := by
        rw [← resolvent_unit hC'e]
        exact Res2.resAx hc hC' (by rw [resolvent_unit hC'e]; exact widthLe_of_length (by omega))
      exact strip2 2 _ (by omega) (Nat.le_refl _) hK (fun x hx hxl => ih x (List.mem_filter.mp hx).1 hxl)

/-- Un conflicto de la propagación es una refutación de `Res2`. -/
theorem res2Ref_of_upConflict {L : Lit → Prop} (h : UPConflict φ L) : Res2 φ L [] := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨C₁, r₁, e₁⟩ := derives_res2 h1
  obtain ⟨C₂, r₂, e₂⟩ := derives_res2 h2
  have e : resolvent l C₁ C₂ = [] := by
    unfold resolvent
    rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [e₁ x hx]),
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [e₂ x hx])]
    rfl
  rw [← e]
  exact Res2.res r₁ r₂ (by rw [e]; exact widthLe_of_length (by simp))

/-- **`ClassUP` está dentro de `ClassRes2`.** -/
theorem classRes2_of_classUP (hC : ClassUP φ) : ClassRes2 φ :=
  fun L hn => hC L (fun hc => hn (res2Ref_of_upConflict hc))

-- ============================================================
-- Anchura 2 resolviendo también dos axiomas entre sí
-- ============================================================

theorem widthLe_sub {w : Nat} {C C' : WCl} (hs : ∀ m ∈ C, m ∈ C') (h : WidthLe w C') : WidthLe w C := by
  obtain ⟨V, hV, hC⟩ := h
  exact ⟨V, hV, fun m hm => hC m (hs m hm)⟩

/-- **Resolución de anchura 2 con axiomas**: `Res2` más resolver entre sí dos axiomas (de tres variables o no) cuando
la resolvente tiene dos variables, y debilitar a una cláusula de dos variables de `φ`. Es la resolución que usa la
prueba por bolsas (`bagDer_res2A`): eliminar la variable de una bolsa resuelve dos cláusulas de la bolsa y deja una
de sus otras dos variables. -/
inductive Res2A (φ : Cnf) (L : Lit → Prop) : WCl → Prop
  | unit {l : Lit} : L l → Res2A φ L [l]
  | ax {c : Clause} : c ∈ φ.clauses → WidthLe 2 (lits c) → Res2A φ L (lits c)
  | res {l : Lit} {C₁ C₂ : WCl} : Res2A φ L C₁ → Res2A φ L C₂ → WidthLe 2 (resolvent l C₁ C₂) →
      Res2A φ L (resolvent l C₁ C₂)
  | resAx {l : Lit} {c : Clause} {C₂ : WCl} : c ∈ φ.clauses → Res2A φ L C₂ →
      WidthLe 2 (resolvent l (lits c) C₂) → Res2A φ L (resolvent l (lits c) C₂)
  | axAx {l : Lit} {c c' : Clause} : c ∈ φ.clauses → c' ∈ φ.clauses →
      WidthLe 2 (resolvent l (lits c) (lits c')) → Res2A φ L (resolvent l (lits c) (lits c'))
  | weak {C C' : WCl} : Res2A φ L C → (∀ m ∈ C, m ∈ C') → WidthLe 2 C' → (∀ m ∈ C', m.v < φ.nVars) →
      Res2A φ L C'

/-- **La clase de `Res2A`**. -/
def ClassRes2A (φ : Cnf) : Prop :=
  ∀ L : Lit → Prop, ¬ Res2A φ L [] → ∃ a, Sat a φ ∧ ∀ l, L l → litVal a l = true

theorem res2A_width {L : Lit → Prop} {C : WCl} (h : Res2A φ L C) : WidthLe 2 C := by
  cases h with
  | unit _ => exact widthLe_of_length (by simp)
  | ax _ hw => exact hw
  | res _ _ hw => exact hw
  | resAx _ _ hw => exact hw
  | axAx _ _ hw => exact hw
  | weak _ _ hw _ => exact hw

theorem res2A_bounded (hb : Bounded φ) {L : Lit → Prop} (hL : ∀ l, L l → l.v < φ.nVars) {C : WCl}
    (h : Res2A φ L C) : ∀ m ∈ C, m.v < φ.nVars := by
  induction h with
  | unit hl =>
    intro m hm
    rw [List.mem_singleton] at hm
    rw [hm]; exact hL _ hl
  | ax hc _ => exact lits_bounded (hb _ hc)
  | res _ _ _ ih₁ ih₂ =>
    intro m hm
    rcases mem_resolvent.mp hm with ⟨h, _⟩ | ⟨h, _⟩
    · exact ih₁ m h
    · exact ih₂ m h
  | resAx hc _ _ ih =>
    intro m hm
    rcases mem_resolvent.mp hm with ⟨h, _⟩ | ⟨h, _⟩
    · exact lits_bounded (hb _ hc) m h
    · exact ih m h
  | axAx hc hc' _ =>
    intro m hm
    rcases mem_resolvent.mp hm with ⟨h, _⟩ | ⟨h, _⟩
    · exact lits_bounded (hb _ hc) m h
    · exact lits_bounded (hb _ hc') m h
  | weak _ _ _ hB _ => exact hB

/-- `Res2A` es resolución de anchura 2. -/
theorem res2A_resW {L : Lit → Prop} {C : WCl} (h : Res2A φ L C) : ResW φ 2 L C := by
  induction h with
  | unit hl => exact ResW.unit hl
  | ax hc _ => exact ResW.ax hc
  | res _ _ hw ih₁ ih₂ => exact ResW.res ih₁ ih₂ hw
  | resAx hc _ hw ih => exact ResW.res (ResW.ax hc) ih hw
  | axAx hc hc' hw => exact ResW.res (ResW.ax hc) (ResW.ax hc') hw
  | weak _ hs hw _ ih => exact ResW.weak ih hs hw

theorem res2A_of_res2 {L : Lit → Prop} {C : WCl} (h : Res2 φ L C) : Res2A φ L C := by
  induction h with
  | unit hl => exact Res2A.unit hl
  | ax hc hw => exact Res2A.ax hc hw
  | res _ _ hw ih₁ ih₂ => exact Res2A.res ih₁ ih₂ hw
  | resAx hc _ hw ih => exact Res2A.resAx hc ih hw

theorem classRes_of_classRes2A (h : ClassRes2A φ) : ClassRes φ 2 :=
  fun L hn => h L (fun hr => hn (res2A_resW hr))

theorem classRes2A_of_classRes2 (h : ClassRes2 φ) : ClassRes2A φ :=
  fun L hn => h L (fun hr => hn (res2A_of_res2 hr))

/-- **`ClassUP ⊆ ClassRes2 ⊆ ClassRes2A`.** -/
theorem classRes2A_of_classUP (hC : ClassUP φ) : ClassRes2A φ :=
  classRes2A_of_classRes2 (classRes2_of_classUP hC)

/-- Resolver al revés da los mismos literales. -/
theorem mem_resolvent_swap {l m : Lit} {C₁ C₂ : WCl} (h : m ∈ resolvent (litNeg l) C₂ C₁) :
    m ∈ resolvent l C₁ C₂ := by
  rcases mem_resolvent.mp h with ⟨h, e⟩ | ⟨h, e⟩
  · exact mem_resolvent.mpr (Or.inr ⟨h, e⟩)
  · rw [litNeg_litNeg] at e; exact mem_resolvent.mpr (Or.inl ⟨h, e⟩)

theorem bounded_of_inBag {bags : List (Nat × Nat × Nat)}
    (hbags : ∀ t ∈ bags, t.1 < φ.nVars ∧ t.2.1 < φ.nVars ∧ t.2.2 < φ.nVars) {C : WCl} (h : InBag bags C) :
    ∀ m ∈ C, m.v < φ.nVars := by
  rcases h with rfl | ⟨t, ht, h⟩
  · intro m hm; cases hm
  · intro m hm
    obtain ⟨b1, b2, b3⟩ := hbags t ht
    rcases h m hm with e | e | e <;> rw [e] <;> assumption

/-- **`Res2A` cumple lo que pide la prueba por bolsas**: toda resolvente que se guarda allí tiene dos variables. -/
theorem bagDer_res2A (bags : List (Nat × Nat × Nat))
    (hbags : ∀ t ∈ bags, t.1 < φ.nVars ∧ t.2.1 < φ.nVars ∧ t.2.2 < φ.nVars) (L : Lit → Prop) :
    BagDer φ bags L (Res2A φ L) where
  step {C₀ C₁ C' x} h₀ h₁ hs hw hb := by
    have hB := bounded_of_inBag hbags hb
    have hwR : WidthLe 2 (resolvent x C₀ C₁) := widthLe_sub hs hw
    rcases h₀ with d₀ | ⟨c, hc, rfl⟩ <;> rcases h₁ with d₁ | ⟨c', hc', rfl⟩
    · exact Res2A.weak (Res2A.res d₀ d₁ hwR) hs hw hB
    · exact Res2A.weak (Res2A.resAx (l := litNeg x) hc' d₀ (widthLe_sub (fun m hm => mem_resolvent_swap hm) hwR))
        (fun m hm => hs m (mem_resolvent_swap hm)) hw hB
    · exact Res2A.weak (Res2A.resAx hc d₁ hwR) hs hw hB
    · exact Res2A.weak (Res2A.axAx hc hc' hwR) hs hw hB
  unit {l} hl hb := Res2A.weak (Res2A.unit hl) (fun m hm => by simp at hm; simp [hm])
      ⟨[l.v], by simp, fun m hm => by simp at hm; simp [hm]⟩ (bounded_of_inBag hbags hb)
  clash {l} h₁ h₂ := by
    have e : resolvent l [l] [litNeg l] = [] := by simp [resolvent]
    rw [← e]
    exact Res2A.res (Res2A.unit h₁) (Res2A.unit h₂) (by rw [e]; exact widthLe_of_length (by simp))

/-- **Anchura de árbol ≤ 2 está en `ClassRes2A`**, sin acolchado. -/
theorem classRes2A_of_tdec (hb : Bounded φ) (D : TDec φ) : ClassRes2A φ :=
  fun L hR => classDer_of_tdec hb D (bagDer_res2A D.bags D.bnd L) hR

/-- **Anchura de árbol ≤ 2 está en `ClassRes φ 2`**, sin acolchado. -/
theorem classRes_two_of_tdec (hb : Bounded φ) (D : TDec φ) : ClassRes φ 2 :=
  classRes_of_classRes2A (classRes2A_of_tdec hb D)

namespace GPathB

open Driver Machine

-- ============================================================
-- Lo que falsea una pareja de vecinos
-- ============================================================

/-- `x` falsea `m`: toda rama que pasa por `x` pone `m` falso. -/
def FalsBy (φ : Cnf) (x : PathNodeId) (m : Lit) : Prop :=
  ∀ a, pidOfAssign φ a x.id.step = x → litVal a m = false

/-- La pareja `y`, `z` falsea `C`: cada literal lo falsea uno de los dos. -/
def PairFals (φ : Cnf) (y z : PathNodeId) (C : WCl) : Prop := ∀ m ∈ C, FalsBy φ y m ∨ FalsBy φ z m

/-- **`g` respeta `C`**: ninguna pareja de vecinos vivos (ni un vivo solo) falsea `C`. -/
def Resp2 (φ : Cnf) (g : GPathB) (C : WCl) : Prop :=
  ∀ y z, y ∈ g.alive → z ∈ g.alive → g.Adj y z → ¬ PairFals φ y z C

variable {g : GPathB}

/-- Dos vecinos del mismo paso son el mismo vivo (los dos están en una rama). -/
theorem eq_of_adj_step (hcoh : Snd φ (fun _ => True) g) {x w : PathNodeId} (h : g.Adj x w)
    (hs : x.id.step = w.id.step) : x = w := by
  obtain ⟨a, -, h1, h2⟩ := hcoh x w h
  rw [hs] at h1
  exact h1.symm.trans h2

/-- Dos vecinos no falsean un literal y su contrario. -/
theorem not_falsBy_both (hcoh : Snd φ (fun _ => True) g) {p q : PathNodeId} (h : g.Adj p q) {m : Lit}
    (hp : FalsBy φ p m) (hq : FalsBy φ q (litNeg m)) : False := by
  obtain ⟨a, -, h1, h2⟩ := hcoh p q h
  have e1 := hp a h1
  have e2 := hq a h2
  rw [litVal_litNeg, e1] at e2
  cases e2

theorem lit_eq_or_neg {m m' : Lit} (h : m'.v = m.v) : m' = m ∨ m' = litNeg m := by
  obtain ⟨v, p⟩ := m
  obtain ⟨v', p'⟩ := m'
  simp only at h
  subst h
  cases p <;> cases p' <;> simp [litNeg]

theorem two_of_widthLe {C : WCl} (hw : WidthLe 2 C) : ∃ v₁ v₂ : Nat, ∀ m ∈ C, m.v = v₁ ∨ m.v = v₂ := by
  obtain ⟨V, hV, hCV⟩ := hw
  match V, hV with
  | [], _ => exact ⟨0, 0, fun m hm => by have := hCV m hm; simp at this⟩
  | [a], _ => exact ⟨a, a, fun m hm => by have := hCV m hm; simp at this; exact Or.inl this⟩
  | [a, b], _ => exact ⟨a, b, fun m hm => by have := hCV m hm; simpa using this⟩
  | _ :: _ :: _ :: _, h => simp at h

/-- **El colapso**: si varios vivos vecinos dos a dos falsean entre todos una cláusula de dos variables, una pareja
de ellos ya la falsea (por cada variable basta un vivo: dos que la leen no la ponen a valores contrarios). -/
theorem collapse (hcoh : Snd φ (fun _ => True) g) {P : List PathNodeId} (hP : ∀ p ∈ P, ∀ q ∈ P, g.Adj p q)
    {p₀ : PathNodeId} (hp₀ : p₀ ∈ P) {C : WCl} (hw : WidthLe 2 C) (hf : ∀ m ∈ C, ∃ p ∈ P, FalsBy φ p m) :
    ∃ y ∈ P, ∃ z ∈ P, PairFals φ y z C := by
  classical
  let pick : Nat → PathNodeId := fun v =>
    if h : ∃ p ∈ P, ∃ m ∈ C, m.v = v ∧ FalsBy φ p m then h.choose else p₀
  have hmem : ∀ v, pick v ∈ P := fun v => by
    simp only [pick]
    split
    · rename_i h; exact h.choose_spec.1
    · exact hp₀
  have hpick : ∀ m ∈ C, FalsBy φ (pick m.v) m := by
    intro m hm
    obtain ⟨q, hq, hfq⟩ := hf m hm
    have hex : ∃ p ∈ P, ∃ m' ∈ C, m'.v = m.v ∧ FalsBy φ p m' := ⟨q, hq, m, hm, rfl, hfq⟩
    simp only [pick, dif_pos hex]
    obtain ⟨hp, m', -, hv, hfm'⟩ := hex.choose_spec
    rcases lit_eq_or_neg hv with e | e
    · exact e ▸ hfm'
    · rw [e] at hfm'
      exact (not_falsBy_both hcoh (hP q hq _ hp) hfq hfm').elim
  obtain ⟨v₁, v₂, hv⟩ := two_of_widthLe hw
  refine ⟨pick v₁, hmem v₁, pick v₂, hmem v₂, fun m hm => ?_⟩
  rcases hv m hm with e | e
  · left; rw [← e]; exact hpick m hm
  · right; rw [← e]; exact hpick m hm

/-- Un vivo del paso de una variable falsea uno de sus dos literales. -/
theorem falsBy_var {s : PathNodeId} {m : Lit} (hm : m.v < φ.nVars) (hs : s.id.step = varStep m.v) :
    FalsBy φ s m ∨ FalsBy φ s (litNeg m) := by
  by_cases e : s.id.index = bit m.pos
  · right
    intro a ha
    have hi := index_of_pid_var hm (hs ▸ ha)
    rw [e] at hi
    have hv := bit_inj hi
    obtain ⟨v, p⟩ := m
    simp only at hv
    cases p <;> simp [litVal, litNeg, ← hv]
  · left
    intro a ha
    have hi := index_of_pid_var hm (hs ▸ ha)
    exact litVal_false_of_bit_ne (by rw [← hi]; exact e)

/-- Un literal fijado no lo falsea ningún vivo. -/
theorem not_falsBy_fixed (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g)
    (hcl : ClosedState g) {l : Lit} (hfix : FixedLit g l) (hlv : l.v < φ.nVars) {x : PathNodeId}
    (hx : x ∈ g.alive) (hf : FalsBy φ x l) : False := by
  obtain ⟨s, hs, hss, hxs⟩ := nbr_at hcl hx (k := varStep l.v) (by simp only [varStep]; omega)
    (by rw [hcs]; simp only [varStep, stepCount]; omega)
  obtain ⟨a, -, hax, has⟩ := hcoh x s hxs
  have e1 := hf a hax
  have hi := index_of_pid_var hlv (hss ▸ has)
  rw [hfix s hs hss] at hi
  have hv := bit_inj hi
  obtain ⟨v, p⟩ := l
  simp only at hv e1
  cases p <;> simp [litVal, ← hv] at e1

/-- **El caso axioma**: una pareja de vecinos tiene un vecino común en el tercer paso de la cláusula, cuya ventana
pone cierto un literal que ninguno de los dos falsea. -/
theorem ax_true (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g)
    (hnp : NoProhib φ g) {c : Clause} (hc : c ∈ φ.clauses) {y z : PathNodeId} (hy : y ∈ g.alive)
    (hz : z ∈ g.alive) (hyz : g.Adj y z) :
    ∃ w ∈ g.alive, g.Adj y w ∧ g.Adj z w ∧
      ∃ m ∈ lits c, ¬ FalsBy φ y m ∧ ¬ FalsBy φ z m ∧ FalsBy φ w (litNeg m) := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
  have hjlt := getElem?_lt hj
  obtain ⟨w, hws, ⟨-, hw, hyw⟩, ⟨-, -, hzw⟩⟩ := hcl.pair (y := y) (w := z) ⟨hy, hz, hyz⟩ (clauseStep φ j 2)
    (by simp only [clauseStep]; omega) (by rw [hcs]; simp only [clauseStep, stepCount]; omega)
  obtain ⟨ay, -, hay, hayw⟩ := hcoh y w hyw
  obtain ⟨az, -, haz, hazw⟩ := hcoh z w hzw
  rw [hws] at hayw hazw
  obtain ⟨p, hp, hpt⟩ := exists_true_of_not_prohibited hj (by rw [hayw]; exact hnp w hw)
  refine ⟨w, hw, hyw, hzw, litAt c p, mem_lits_of_litAt c hp, fun hf => ?_, fun hf => ?_, fun a ha => ?_⟩
  · rw [hf ay hay] at hpt; cases hpt
  · have e := litVal_eq_of_pid hj hp (hazw.trans hayw.symm)
    rw [hf az haz, hpt] at e; cases e
  · rw [hws] at ha
    have e := litVal_eq_of_pid hj hp (ha.trans hayw.symm)
    rw [litVal_litNeg, e, hpt]; rfl

/-- Tres vivos vecinos dos a dos. -/
theorem tri_adj {y z s : PathNodeId} (hy : y ∈ g.alive) (hz : z ∈ g.alive) (hs : s ∈ g.alive)
    (hyz : g.Adj y z) (hys : g.Adj y s) (hzs : g.Adj z s) : ∀ p ∈ [y, z, s], ∀ q ∈ [y, z, s], g.Adj p q := by
  have zy := (adj_symm g _ _).mp hyz
  have sy := (adj_symm g _ _).mp hys
  have sz := (adj_symm g _ _).mp hzs
  have yy := adj_refl g _ hy
  have zz := adj_refl g _ hz
  have ss := adj_refl g _ hs
  intro p hp q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> assumption

theorem tri_alive {y z s : PathNodeId} (hy : y ∈ g.alive) (hz : z ∈ g.alive) (hs : s ∈ g.alive) :
    ∀ p ∈ [y, z, s], p ∈ g.alive := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

-- ============================================================
-- El lema 0w
-- ============================================================

/-- **El lema 0w: el review contiene la resolución de anchura 2.** En un estado cerrado, con `Coh`, sin vivos
prohibidos y con los unitarios fijados, ninguna pareja de vecinos vivos falsea una cláusula de `Res2`. -/
theorem resp2_of_res2 (hb : Bounded φ) (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g)
    (hcl : ClosedState g) (hnp : NoProhib φ g) {L : Lit → Prop} (hL : ∀ l, L l → FixedLit g l)
    (hLb : ∀ l, L l → l.v < φ.nVars) {C : WCl} (hC : Res2 φ L C) : Resp2 φ g C := by
  induction hC with
  | unit hl =>
    intro y z hy hz _ hf
    rcases hf _ (List.mem_singleton_self _) with h | h
    · exact not_falsBy_fixed hcs hcoh hcl (hL _ hl) (hLb _ hl) hy h
    · exact not_falsBy_fixed hcs hcoh hcl (hL _ hl) (hLb _ hl) hz h
  | ax hc _ =>
    intro y z hy hz hyz hf
    obtain ⟨w, -, -, -, m, hm, ny, nz, -⟩ := ax_true hcs hcoh hcl hnp hc hy hz hyz
    rcases hf m hm with h | h
    · exact ny h
    · exact nz h
  | @res l C₁ C₂ h₁ h₂ _ ih₁ ih₂ =>
    intro y z hy hz hyz hf
    by_cases hl1 : l ∈ C₁
    · have hlv := res2_bounded hb hLb h₁ l hl1
      obtain ⟨s, hss, ⟨-, hs, hys⟩, ⟨-, -, hzs⟩⟩ := hcl.pair (y := y) (w := z) ⟨hy, hz, hyz⟩ (varStep l.v)
        (by simp only [varStep]; omega) (by rw [hcs]; simp only [varStep, stepCount]; omega)
      have hP := tri_adj hy hz hs hyz hys hzs
      have hPa := tri_alive hy hz hs
      rcases falsBy_var hlv hss with hsl | hsl
      · obtain ⟨p, hp, q, hq, hpq⟩ := collapse hcoh hP (p₀ := y) (by simp) (res2_width h₁) (fun m hm => by
          by_cases e : m = l
          · exact ⟨s, by simp, e ▸ hsl⟩
          · rcases hf m (mem_resolvent.mpr (Or.inl ⟨hm, e⟩)) with h | h
            · exact ⟨y, by simp, h⟩
            · exact ⟨z, by simp, h⟩)
        exact ih₁ p q (hPa p hp) (hPa q hq) (hP p hp q hq) hpq
      · obtain ⟨p, hp, q, hq, hpq⟩ := collapse hcoh hP (p₀ := y) (by simp) (res2_width h₂) (fun m hm => by
          by_cases e : m = litNeg l
          · exact ⟨s, by simp, e ▸ hsl⟩
          · rcases hf m (mem_resolvent.mpr (Or.inr ⟨hm, e⟩)) with h | h
            · exact ⟨y, by simp, h⟩
            · exact ⟨z, by simp, h⟩)
        exact ih₂ p q (hPa p hp) (hPa q hq) (hP p hp q hq) hpq
    · exact ih₁ y z hy hz hyz (fun m hm => hf m (mem_resolvent.mpr (Or.inl ⟨hm, fun e => hl1 (e ▸ hm)⟩)))
  | @resAx l c C₂ hc h₂ _ ih =>
    intro y z hy hz hyz hf
    obtain ⟨w, hw, hyw, hzw, m, hm, ny, nz, hwm⟩ := ax_true hcs hcoh hcl hnp hc hy hz hyz
    by_cases e : m = l
    · subst e
      have hP := tri_adj hy hz hw hyz hyw hzw
      have hPa := tri_alive hy hz hw
      obtain ⟨p, hp, q, hq, hpq⟩ := collapse hcoh hP (p₀ := y) (by simp) (res2_width h₂) (fun x hx => by
        by_cases e : x = litNeg m
        · exact ⟨w, by simp, e ▸ hwm⟩
        · rcases hf x (mem_resolvent.mpr (Or.inr ⟨hx, e⟩)) with h | h
          · exact ⟨y, by simp, h⟩
          · exact ⟨z, by simp, h⟩)
      exact ih p q (hPa p hp) (hPa q hq) (hP p hp q hq) hpq
    · rcases hf m (mem_resolvent.mpr (Or.inl ⟨hm, e⟩)) with h | h
      · exact ny h
      · exact nz h

/-- **Lema 0w, la cláusula vacía**: un estado válido (cerrado, con `Coh` y sin prohibidos) no deriva la vacía en
`Res2` desde sus literales fijados. -/
theorem not_res2Ref (hb : Bounded φ) (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g)
    (hcl : ClosedState g) (hnp : NoProhib φ g) (hv : g.isValid = true) {L : Lit → Prop}
    (hL : ∀ l, L l → FixedLit g l) (hLb : ∀ l, L l → l.v < φ.nVars) : ¬ Res2 φ L [] := by
  intro h
  obtain ⟨x, hx, -⟩ := exists_alive_at hv (k := 0) (Int.le_refl _)
    (by rw [hcs]; simp only [stepCount]; omega)
  exact resp2_of_res2 hb hcs hcoh hcl hnp hL hLb h x x hx hx (adj_refl _ _ hx) (fun m hm => by cases hm)

-- ============================================================
-- El lector original decide ClassRes2
-- ============================================================

/-- **En `ClassRes2`, ningún estado que visita el lector original es un zombi.** -/
theorem noZombie_classRes2 (hb : Bounded φ) (hC : ClassRes2 φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ)
    {h : GPathB} (hvis : Visited kv.2 h) : NoZombie h := by
  intro hv
  obtain ⟨hE, hi, hcs, hcomp⟩ := final_off hb hkv
  have hcs2 : 2 ≤ kv.2.current_step := by rw [hcs]; simp only [stepCount]; omega
  obtain ⟨_, hsub, hcl, R, hpin, hcar⟩ := visInv hi hcs2 hcomp hvis
  have hcl := hcl hv
  have hcsh : h.current_step = stepCount φ := hsub.step.trans hcs
  have hcoh : Snd φ (fun _ => True) h := fun x w hxw => by
    obtain ⟨a, _, h1, h2⟩ := hE.snd x w (hsub.adj _ _ hxw); exact ⟨a, trivial, h1, h2⟩
  have hnp : NoProhib φ h := fun x hx => hE.np x (hsub.alive x hx)
  obtain ⟨a, hsat, hL⟩ := hC (fun l => FixedLit h l ∧ l.v < φ.nVars)
    (not_res2Ref hb hcsh hcoh hcl hnp hv (fun _ h => h.1) (fun _ h => h.2))
  refine ⟨_, hcar a hsat (fun r hr h0 hlt => ?_)⟩
  rw [pid_id]
  exact sel_of_pinned hb hcoh hcl hv h0 (by rw [hsub.step]; exact hlt) (hpin hv r hr) (fun l h1 h2 => hL l ⟨h1, h2⟩)

/-- **El lector original decide toda clase `ClassRes2`**, sin hipótesis. -/
theorem readerVerdict_iff_classRes2 (hb : Bounded φ) (hC : ClassRes2 φ) :
    readerVerdict φ = true ↔ Satisfiable φ :=
  ⟨readerVerdict_sound hb, fun hs => readerVerdict_of_sat_noZombie φ hb hs
    (fun _ hkv _ hvis => noZombie_classRes2 hb hC hkv hvis)⟩

-- ============================================================
-- El lema 0 con dos axiomas resueltos entre sí
-- ============================================================

theorem exists_litAt {c : Clause} {q : Lit} (h : q ∈ lits c) : ∃ p, p < 3 ∧ litAt c p = q := by
  simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩

/-- Una pareja de vecinos no falsea a la vez un literal y su contrario. -/
theorem pairFals_comp (hcoh : Snd φ (fun _ => True) g) {y z : PathNodeId} (hyz : g.Adj y z) {C : WCl}
    (hf : PairFals φ y z C) {m : Lit} (h1 : m ∈ C) (h2 : litNeg m ∈ C) : False := by
  obtain ⟨a, -, hy, hz⟩ := hcoh y z hyz
  have v1 : litVal a m = false := by
    rcases hf m h1 with h | h
    · exact h a hy
    · exact h a hz
  have v2 : litVal a (litNeg m) = false := by
    rcases hf _ h2 with h | h
    · exact h a hy
    · exact h a hz
  rw [litVal_litNeg, v1] at v2
  cases v2

theorem resp2_sup {C C' : WCl} (hs : ∀ m ∈ C, m ∈ C') (h : Resp2 φ g C) : Resp2 φ g C' :=
  fun y z hy hz hyz hf => h y z hy hz hyz (fun m hm => hf m (hs m hm))

/-- Todo axioma se respeta. -/
theorem resp2_ax (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g)
    (hnp : NoProhib φ g) {c : Clause} (hc : c ∈ φ.clauses) : Resp2 φ g (lits c) := by
  intro y z hy hz hyz hf
  obtain ⟨w, -, -, -, m, hm, ny, nz, -⟩ := ax_true hcs hcoh hcl hnp hc hy hz hyz
  rcases hf m hm with h | h
  · exact ny h
  · exact nz h

/-- **El paso axioma–derivada** (el caso `resAx` de `resp2_of_res2`, aparte). -/
theorem resAx_step (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g)
    (hnp : NoProhib φ g) {c : Clause} (hc : c ∈ φ.clauses) {C₂ : WCl} (ih : Resp2 φ g C₂) (hw2 : WidthLe 2 C₂)
    {l : Lit} : Resp2 φ g (resolvent l (lits c) C₂) := by
  intro y z hy hz hyz hf
  obtain ⟨w, hw, hyw, hzw, m, hm, ny, nz, hwm⟩ := ax_true hcs hcoh hcl hnp hc hy hz hyz
  by_cases e : m = l
  · subst e
    have hP := tri_adj hy hz hw hyz hyw hzw
    have hPa := tri_alive hy hz hw
    obtain ⟨p, hp, q, hq, hpq⟩ := collapse hcoh hP (p₀ := y) (by simp) hw2 (fun x hx => by
      by_cases e : x = litNeg m
      · exact ⟨w, by simp, e ▸ hwm⟩
      · rcases hf x (mem_resolvent.mpr (Or.inr ⟨hx, e⟩)) with h | h
        · exact ⟨y, by simp, h⟩
        · exact ⟨z, by simp, h⟩)
    exact ih p q (hPa p hp) (hPa q hq) (hP p hp q hq) hpq
  · rcases hf m (mem_resolvent.mpr (Or.inl ⟨hm, e⟩)) with h | h
    · exact ny h
    · exact nz h

/-- **El nodo del axioma.** Si una pareja de vecinos falsea todos los literales de un axioma salvo `l`, su vecino
común en el tercer paso del axioma lee el axioma entero: los falsea también y pone `l` cierto (no es prohibido). -/
theorem ax_side (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g)
    (hnp : NoProhib φ g) {j : Nat} {c : Clause} (hj : φ.clauses[j]? = some c) {l : Lit} {y z : PathNodeId}
    (hy : y ∈ g.alive) (hz : z ∈ g.alive) (hyz : g.Adj y z)
    (hfc : ∀ q ∈ lits c, q ≠ l → FalsBy φ y q ∨ FalsBy φ z q) :
    ∃ w ∈ g.alive, FalsBy φ w (litNeg l) ∧ ∀ q ∈ lits c, q ≠ l → FalsBy φ w q := by
  have hjlt := getElem?_lt hj
  obtain ⟨w, hws, ⟨-, hw, hyw⟩, ⟨-, -, hzw⟩⟩ := hcl.pair (y := y) (w := z) ⟨hy, hz, hyz⟩ (clauseStep φ j 2)
    (by simp only [clauseStep]; omega) (by rw [hcs]; simp only [clauseStep, stepCount]; omega)
  have F1 : ∀ q ∈ lits c, q ≠ l → FalsBy φ w q := by
    intro q hq hne a ha
    obtain ⟨p, hp, rfl⟩ := exists_litAt hq
    rw [hws] at ha
    rcases hfc _ hq hne with h | h
    · obtain ⟨ay, -, hay, hayw⟩ := hcoh y w hyw
      rw [hws] at hayw
      rw [litVal_eq_of_pid hj hp (ha.trans hayw.symm)]; exact h ay hay
    · obtain ⟨az, -, haz, hazw⟩ := hcoh z w hzw
      rw [hws] at hazw
      rw [litVal_eq_of_pid hj hp (ha.trans hazw.symm)]; exact h az haz
  refine ⟨w, hw, fun a ha => ?_, F1⟩
  have ha' := ha
  rw [hws] at ha'
  obtain ⟨p, hp, hpt⟩ := exists_true_of_not_prohibited hj (by rw [ha']; exact hnp w hw)
  by_cases e : litAt c p = l
  · rw [litVal_litNeg, ← e, hpt]; rfl
  · rw [F1 _ (mem_lits_of_litAt c hp) e a ha] at hpt; cases hpt

/-- Si un axioma no cabe en dos variables, lo que queda de él al quitar `l` nombra todas las variables de una
resolvente de dos variables que lo contiene. -/
theorem cover_of_not_width {c : Clause} {l : Lit} {R : WCl} (hwR : WidthLe 2 R)
    (hsub : ∀ q ∈ lits c, q ≠ l → q ∈ R) (hnw : ¬ WidthLe 2 (lits c)) :
    ∀ m ∈ R, ∃ q ∈ lits c, q ≠ l ∧ q.v = m.v := by
  intro m hm
  refine Classical.byContradiction fun hno => hnw ?_
  obtain ⟨V, hV, hRV⟩ := hwR
  have hlt : (V.filter (· != m.v)).length < V.length := filter_len_lt (hRV m hm) (by simp)
  refine ⟨l.v :: V.filter (· != m.v), by simp only [List.length_cons]; omega, fun q hq => ?_⟩
  by_cases e : q = l
  · subst e; simp
  · have hqv : q.v ≠ m.v := fun h => hno ⟨q, hq, e, h⟩
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hRV q (hsub q hq e), by simp [hqv]⟩)

/-- **El paso axioma–axioma.** Si un axioma cabe en dos variables, es el paso axioma–derivada. Si no, el vecino común
`w` de la pareja en el tercer paso del primer axioma falsea toda la resolvente y el contrario de `l`; un vecino de
`w` en el tercer paso del segundo axioma pone cierto uno de sus literales, que `w` falsea o cuyo contrario está en la
resolvente (y una pareja de vecinos no falsea los dos). -/
theorem axAx_step (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g)
    (hnp : NoProhib φ g) {l : Lit} {c c' : Clause} (hc : c ∈ φ.clauses) (hc' : c' ∈ φ.clauses)
    (hw : WidthLe 2 (resolvent l (lits c) (lits c'))) : Resp2 φ g (resolvent l (lits c) (lits c')) := by
  by_cases hwc' : WidthLe 2 (lits c')
  · exact resAx_step hcs hcoh hcl hnp hc (resp2_ax hcs hcoh hcl hnp hc') hwc'
  by_cases hwc : WidthLe 2 (lits c)
  · exact resp2_sup (fun m hm => mem_resolvent_swap hm)
      (resAx_step (l := litNeg l) hcs hcoh hcl hnp hc' (resp2_ax hcs hcoh hcl hnp hc) hwc)
  intro y z hy hz hyz hf
  have hsub : ∀ q ∈ lits c, q ≠ l → q ∈ resolvent l (lits c) (lits c') :=
    fun q hq hne => mem_resolvent.mpr (Or.inl ⟨hq, hne⟩)
  have hcov := cover_of_not_width hw hsub hwc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp hc'
  have hj'lt := getElem?_lt hj'
  obtain ⟨w, hw, hwl, hwq⟩ := ax_side hcs hcoh hcl hnp hj hy hz hyz (fun q hq hne => hf q (hsub q hq hne))
  obtain ⟨u, hu, hus, hwu⟩ := nbr_at hcl hw (k := clauseStep φ j' 2) (by simp only [clauseStep]; omega)
    (by rw [hcs]; simp only [clauseStep, stepCount]; omega)
  obtain ⟨b, -, hbw, hbu⟩ := hcoh w u hwu
  rw [hus] at hbu
  obtain ⟨p, hp, hpt⟩ := exists_true_of_not_prohibited hj' (by rw [hbu]; exact hnp u hu)
  have hm' := mem_lits_of_litAt c' hp
  by_cases e : litAt c' p = litNeg l
  · rw [e, hwl b hbw] at hpt; cases hpt
  · have hmR : litAt c' p ∈ resolvent l (lits c) (lits c') := mem_resolvent.mpr (Or.inr ⟨hm', e⟩)
    obtain ⟨q, hq, hne, hqv⟩ := hcov _ hmR
    rcases lit_eq_or_neg hqv with e' | e'
    · rw [← e', hwq q hq hne b hbw] at hpt; cases hpt
    · exact pairFals_comp hcoh hyz hf hmR (by rw [← e']; exact hsub q hq hne)

/-- **El lema 0 en `Res2A`**: el review contiene la resolución de anchura 2 con axiomas resueltos entre sí. -/
theorem resp2_of_res2A (hb : Bounded φ) (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g)
    (hcl : ClosedState g) (hnp : NoProhib φ g) {L : Lit → Prop} (hL : ∀ l, L l → FixedLit g l)
    (hLb : ∀ l, L l → l.v < φ.nVars) {C : WCl} (hC : Res2A φ L C) : Resp2 φ g C := by
  induction hC with
  | unit hl =>
    intro y z hy hz _ hf
    rcases hf _ (List.mem_singleton_self _) with h | h
    · exact not_falsBy_fixed hcs hcoh hcl (hL _ hl) (hLb _ hl) hy h
    · exact not_falsBy_fixed hcs hcoh hcl (hL _ hl) (hLb _ hl) hz h
  | ax hc _ => exact resp2_ax hcs hcoh hcl hnp hc
  | @res l C₁ C₂ h₁ h₂ _ ih₁ ih₂ =>
    intro y z hy hz hyz hf
    by_cases hl1 : l ∈ C₁
    · have hlv := res2A_bounded hb hLb h₁ l hl1
      obtain ⟨s, hss, ⟨-, hs, hys⟩, ⟨-, -, hzs⟩⟩ := hcl.pair (y := y) (w := z) ⟨hy, hz, hyz⟩ (varStep l.v)
        (by simp only [varStep]; omega) (by rw [hcs]; simp only [varStep, stepCount]; omega)
      have hP := tri_adj hy hz hs hyz hys hzs
      have hPa := tri_alive hy hz hs
      rcases falsBy_var hlv hss with hsl | hsl
      · obtain ⟨p, hp, q, hq, hpq⟩ := collapse hcoh hP (p₀ := y) (by simp) (res2A_width h₁) (fun m hm => by
          by_cases e : m = l
          · exact ⟨s, by simp, e ▸ hsl⟩
          · rcases hf m (mem_resolvent.mpr (Or.inl ⟨hm, e⟩)) with h | h
            · exact ⟨y, by simp, h⟩
            · exact ⟨z, by simp, h⟩)
        exact ih₁ p q (hPa p hp) (hPa q hq) (hP p hp q hq) hpq
      · obtain ⟨p, hp, q, hq, hpq⟩ := collapse hcoh hP (p₀ := y) (by simp) (res2A_width h₂) (fun m hm => by
          by_cases e : m = litNeg l
          · exact ⟨s, by simp, e ▸ hsl⟩
          · rcases hf m (mem_resolvent.mpr (Or.inr ⟨hm, e⟩)) with h | h
            · exact ⟨y, by simp, h⟩
            · exact ⟨z, by simp, h⟩)
        exact ih₂ p q (hPa p hp) (hPa q hq) (hP p hp q hq) hpq
    · exact ih₁ y z hy hz hyz (fun m hm => hf m (mem_resolvent.mpr (Or.inl ⟨hm, fun e => hl1 (e ▸ hm)⟩)))
  | resAx hc h₂ _ ih => exact resAx_step hcs hcoh hcl hnp hc ih (res2A_width h₂)
  | axAx hc hc' hw => exact axAx_step hcs hcoh hcl hnp hc hc' hw
  | weak _ hs _ _ ih => exact resp2_sup hs ih

/-- Un estado válido no deriva la vacía en `Res2A` desde sus literales fijados. -/
theorem not_res2ARef (hb : Bounded φ) (hcs : g.current_step = stepCount φ) (hcoh : Snd φ (fun _ => True) g)
    (hcl : ClosedState g) (hnp : NoProhib φ g) (hv : g.isValid = true) {L : Lit → Prop}
    (hL : ∀ l, L l → FixedLit g l) (hLb : ∀ l, L l → l.v < φ.nVars) : ¬ Res2A φ L [] := by
  intro h
  obtain ⟨x, hx, -⟩ := exists_alive_at hv (k := 0) (Int.le_refl _)
    (by rw [hcs]; simp only [stepCount]; omega)
  exact resp2_of_res2A hb hcs hcoh hcl hnp hL hLb h x x hx hx (adj_refl _ _ hx) (fun m hm => by cases hm)

/-- **En `ClassRes2A`, ningún estado que visita el lector original es un zombi.** -/
theorem noZombie_classRes2A (hb : Bounded φ) (hC : ClassRes2A φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ)
    {h : GPathB} (hvis : Visited kv.2 h) : NoZombie h := by
  intro hv
  obtain ⟨hE, hi, hcs, hcomp⟩ := final_off hb hkv
  have hcs2 : 2 ≤ kv.2.current_step := by rw [hcs]; simp only [stepCount]; omega
  obtain ⟨_, hsub, hcl, R, hpin, hcar⟩ := visInv hi hcs2 hcomp hvis
  have hcl := hcl hv
  have hcsh : h.current_step = stepCount φ := hsub.step.trans hcs
  have hcoh : Snd φ (fun _ => True) h := fun x w hxw => by
    obtain ⟨a, _, h1, h2⟩ := hE.snd x w (hsub.adj _ _ hxw); exact ⟨a, trivial, h1, h2⟩
  have hnp : NoProhib φ h := fun x hx => hE.np x (hsub.alive x hx)
  obtain ⟨a, hsat, hL⟩ := hC (fun l => FixedLit h l ∧ l.v < φ.nVars)
    (not_res2ARef hb hcsh hcoh hcl hnp hv (fun _ h => h.1) (fun _ h => h.2))
  refine ⟨_, hcar a hsat (fun r hr h0 hlt => ?_)⟩
  rw [pid_id]
  exact sel_of_pinned hb hcoh hcl hv h0 (by rw [hsub.step]; exact hlt) (hpin hv r hr) (fun l h1 h2 => hL l ⟨h1, h2⟩)

/-- **El lector original decide toda clase `ClassRes2A`**, sin hipótesis. -/
theorem readerVerdict_iff_classRes2A (hb : Bounded φ) (hC : ClassRes2A φ) :
    readerVerdict φ = true ↔ Satisfiable φ :=
  ⟨readerVerdict_sound hb, fun hs => readerVerdict_of_sat_noZombie φ hb hs
    (fun _ hkv _ hvis => noZombie_classRes2A hb hC hkv hvis)⟩

/-- **El lector original es exacto en toda fórmula con descomposición de bolsas de 3 variables** (anchura de árbol
≤ 2), **sin acolchado**. -/
theorem readerVerdict_iff_of_tdec (hb : Bounded φ) (D : TDec φ) : readerVerdict φ = true ↔ Satisfiable φ :=
  readerVerdict_iff_classRes2A hb (classRes2A_of_tdec hb D)

end GPathB


-- ============================================================
-- Guardas de axiomas
-- ============================================================

/--
info: 'AbsSatBingo.Model.classRes2_of_classUP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms classRes2_of_classUP

/--
info: 'AbsSatBingo.Model.GPathB.resp2_of_res2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.resp2_of_res2

/--
info: 'AbsSatBingo.Model.GPathB.not_res2Ref' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.not_res2Ref

/--
info: 'AbsSatBingo.Model.GPathB.noZombie_classRes2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.noZombie_classRes2

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_iff_classRes2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_iff_classRes2

/--
info: 'AbsSatBingo.Model.classRes2A_of_classUP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms classRes2A_of_classUP

/--
info: 'AbsSatBingo.Model.classRes2A_of_tdec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms classRes2A_of_tdec

/--
info: 'AbsSatBingo.Model.classRes_two_of_tdec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms classRes_two_of_tdec

/--
info: 'AbsSatBingo.Model.GPathB.resp2_of_res2A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.resp2_of_res2A

/--
info: 'AbsSatBingo.Model.GPathB.not_res2ARef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.not_res2ARef

/--
info: 'AbsSatBingo.Model.GPathB.noZombie_classRes2A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.noZombie_classRes2A

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_iff_classRes2A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_iff_classRes2A

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_iff_of_tdec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_iff_of_tdec

end AbsSatBingo.Model
