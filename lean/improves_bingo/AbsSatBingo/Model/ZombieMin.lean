-- lean/improves_bingo/AbsSatBingo/Model/ZombieMin.lean
import AbsSatBingo.Model.ForbidOnUnitOff
import AbsSatBingo.Model.PinKeeps
import AbsSatBingo.Model.ChainPin

/-!
# El zombi mínimo (camino 5 de `docs/plans/pending_explore_path.md`)

Con `readerVerdict_sound`, el hueco del lector es la completitud: `NoZombie` en los estados que visita. Aquí se
estudia la forma de un zombi sin construir ninguno.

**Paso 1, `ZombieFacts`.** Lo que ya se sabe de un zombi visitado, en un solo enunciado: paso final, válido, sin
camarilla, `SInvB`, cerrado, `Coh`, `NoProhib`, sin conflicto de propagación (lema 0), fija los pines del lector,
`φ ∧ pines` insatisfacible y `φ ∧ (literales fijados)` insatisfacible. Solo se reúnen teoremas hechos
(`final_off`, `visInv`, `not_upConflict`, `sel_of_pinned`).

**Paso 2, el mínimo.** La operación para «quitar un vivo» es la del filtro de la máquina: `filterRequire` mata a sus
víctimas con `killVertex`, marca el estado y el review corre. `dropRev g ys` es eso con las víctimas dadas.
`DropFam g₀` son los zombis visitados y todo lo que sale de ellos por `dropRev` o por un pin (`filterAll`). El orden es
la medida de la máquina (`measure`, la misma que acota al lector). `MinZombie` es un zombi de la familia de medida
mínima; existe cuando el lector se atasca (`exists_minZombie_of_readG_none`).

La propiedad local, con las dos operaciones:

* `MinZombie.drop_invalid`: quitar cualquier vivo (o cualquier lista que contenga uno) y revisar deja el estado
  **inválido** (no puede quedar con solución: sería una solución del zombi, `carried_of_sub`);
* `MinZombie.pin_invalid`: todo pin en un paso con elección deja el estado inválido. El zombi mínimo está atascado
  en **todos** sus pasos con elección, no solo en el primero.

Por qué la familia y no solo los visitados: quitar un vivo no es un paso del lector, así que el mínimo entre los
visitados no dice nada de `dropRev`. La familia es la cerradura de los visitados bajo las dos operaciones, y en ella
el mínimo da las dos propiedades.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Utils.Alias
open AbsSatBin.Cnf
open AbsSatBin.GraphMap.CnfMapBin
open AbsSatBin.GraphMap.CnfSelBin
open AbsSatBin.GraphPath.Model.GPathM (intRange)

namespace GPathB

open Driver Machine

variable {φ : Cnf}

-- ============================================================
-- Paso 1: lo que se sabe de un zombi
-- ============================================================

/-- **Zombi**: válido y sin camarilla. -/
def Zombie (z : GPathB) : Prop := z.isValid = true ∧ ¬ ∃ S, Carried z S

/-- **Lo que se sabe de un zombi** que visita el lector (o que sale de uno por `dropRev` o un pin). -/
structure ZombieFacts (φ : Cnf) (z : GPathB) : Prop where
  cs         : z.current_step = stepCount φ
  valid      : z.isValid = true
  noClique   : ¬ ∃ S, Carried z S
  inv        : SInvB z
  closed     : ClosedState z
  coh        : Snd φ (fun _ => True) z
  np         : NoProhib φ z
  /-- Lema 0: la propagación unitaria de `φ ∧ (literales fijados)` no llega a conflicto. -/
  noConflict : ¬ UPConflict φ (fun l => FixedLit z l ∧ l.v < φ.nVars)
  /-- Fija los pines del lector, y ninguna solución cumple esos pines. -/
  pins       : ∃ R : List NodeId, (∀ r ∈ R, ∀ s ∈ z.alive, s.id.step = r.step → s.id = r) ∧
                 ¬ ∃ a, Sat a φ ∧ ∀ r ∈ R, Agrees (stepCount φ) (pidOfAssign φ a) r
  /-- `φ ∧ (literales fijados)` es insatisfacible. -/
  unsat      : ¬ ∃ a, Sat a φ ∧ ∀ l, FixedLit z l → l.v < φ.nVars → litVal a l = true

-- ============================================================
-- Paso 2: quitar vivos, la familia y su invariante
-- ============================================================

/-- **Quitar vivos y revisar**: lo que hace `filterRequire` con sus víctimas (`killVertex`, marca), con las víctimas
dadas, seguido del review, como `filterAll`. -/
def dropRev (g : GPathB) (ys : List PathNodeId) : GPathB := review { ys.foldl killVertex g with dirty := true }

theorem sub_dropRev_pre (g : GPathB) (ys : List PathNodeId) :
    Sub ({ ys.foldl killVertex g with dirty := true } : GPathB) g :=
  (shrinks_dirty _ true).1.trans (shrinks_foldl _ shrinks_killVertex ys g).1

theorem sub_dropRev (g : GPathB) (ys : List PathNodeId) : Sub (dropRev g ys) g :=
  (shrinks_review _).1.trans (sub_dropRev_pre g ys)

theorem sInvB_dropRev_pre {g : GPathB} (hg : SInvB g) (ys : List PathNodeId) :
    SInvB ({ ys.foldl killVertex g with dirty := true } : GPathB) :=
  sInvB_dirty (sInvB_prims hg (shrinks_foldl _ shrinks_killVertex ys g).1
    (fun hp h => inv_foldl _ killVertex ys (fun g' y _ hc => hp.kill g' y hc) g h)) true

/-- Quitar un vivo baja la medida. -/
theorem measure_dropRev_lt {g : GPathB} {ys : List PathNodeId} {y : PathNodeId} (hy : y ∈ g.alive)
    (hys : y ∈ ys) : (dropRev g ys).measure < g.measure := by
  have hal := alive_foldl_killVertex ys g
  have hlt : (ys.foldl killVertex g).alive.length < g.alive.length := by
    rw [hal]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨y, hy, by simp [hys]⟩
  have hed := edges_foldl_killVertex_le ys g
  have hnd := nodes_foldl_killVertex ys g
  have hrev := (shrinks_review ({ ys.foldl killVertex g with dirty := true } : GPathB)).2
  have hpre : ({ ys.foldl killVertex g with dirty := true } : GPathB).measure < g.measure := by
    show (ys.foldl killVertex g).measure < g.measure
    unfold measure
    rw [hnd]
    omega
  unfold dropRev
  omega

/-- **La familia de un estado final `g₀`**: los zombis que visita el lector, y lo que sale de ellos quitando vivos
(`dropRev`) o fijando (`filterAll`). -/
inductive DropFam (g₀ : GPathB) : GPathB → Prop
  | root {h : GPathB} : Visited g₀ h → Zombie h → DropFam g₀ h
  | drop {h : GPathB} (ys : List PathNodeId) : DropFam g₀ h → DropFam g₀ (dropRev h ys)
  | pin {h : GPathB} (q : PathNodeId) : DropFam g₀ h → DropFam g₀ (h.filterAll [q.id])

/-- Lo que cumple todo estado de la familia. -/
structure FamInv (g₀ z : GPathB) : Prop where
  inv    : SInvB z
  step   : z.current_step = g₀.current_step
  closed : z.isValid = true → ClosedState z
  anc    : ∃ h, Visited g₀ h ∧ Zombie h ∧ Sub z h

theorem famInv {g₀ : GPathB} (hi : SInvB g₀) (hcs2 : 2 ≤ g₀.current_step)
    (hcomp : ∀ a, Sat a φ → Carried g₀ (pidOfAssign φ a)) {z : GPathB} (hd : DropFam g₀ z) : FamInv g₀ z := by
  induction hd with
  | @root h hvis hz =>
    obtain ⟨hih, hsub, hcl, _⟩ := visInv hi hcs2 hcomp hvis
    exact ⟨hih, hsub.step, hcl, h, hvis, hz, Sub.refl h⟩
  | @drop h ys _ ih =>
    obtain ⟨ihi, ihs, _, h', hv', hz', hsub'⟩ := ih
    have hiP := sInvB_dropRev_pre ihi ys
    have hsP := sub_dropRev_pre h ys
    refine ⟨sInvB_review hiP, (sub_dropRev h ys).step.trans ihs, fun hvv => ?_,
      h', hv', hz', (sub_dropRev h ys).trans hsub'⟩
    exact closedState_review rfl hvv hiP.docs hiP.nodup hiP.below hiP.zero (by rw [hsP.step, ihs]; exact hcs2)
  | @pin h q _ ih =>
    obtain ⟨ihi, ihs, ihc, h', hv', hz', hsub'⟩ := ih
    have hsh := (shrinks_filterAll h [q.id]).1
    refine ⟨sInvB_filterAll ihi [q.id], hsh.step.trans ihs, fun hvv => ?_, h', hv', hz', hsh.trans hsub'⟩
    cases hd : ([q.id].foldl filterRequire h).dirty
    · obtain ⟨e, _⟩ := foldl_clean [q.id] hd
      have hdh : h.dirty = false := by rw [e] at hd; exact hd
      have hY : h.filterAll [q.id] = h := by
        unfold filterAll review; rw [e]; exact reviewFuel_skip (by simp [hdh])
      rw [hY] at hvv ⊢; exact ihc hvv
    · have hiF : SInvB ([q.id].foldl filterRequire h) := sInvB_foldl ihi [q.id]
      have hcsF : ([q.id].foldl filterRequire h).current_step = g₀.current_step := by
        rw [(shrinks_foldl filterRequire shrinks_filterRequire [q.id] h).1.step, ihs]
      exact closedState_review hd hvv hiF.docs hiF.nodup hiF.below hiF.zero (by rw [hcsF]; exact hcs2)

/-- Los datos de un estado final de la máquina `:off`, en la forma que pide la familia. -/
theorem final_data (hb : Bounded φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ) :
    SInvB kv.2 ∧ 2 ≤ kv.2.current_step ∧ ∀ a, Sat a φ → Carried kv.2 (pidOfAssign φ a) := by
  obtain ⟨_, hi, hcs, hcomp⟩ := final_off hb hkv
  exact ⟨hi, by rw [hcs]; simp only [stepCount]; omega, hcomp⟩

/-- **Paso 1.** Todo zombi de la familia (en particular, todo zombi visitado) cumple `ZombieFacts`. -/
theorem zombieFacts_of_fam (hb : Bounded φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ) {z : GPathB}
    (hd : DropFam kv.2 z) (hz : Zombie z) : ZombieFacts φ z := by
  obtain ⟨hE, hi, hcs, hcomp⟩ := final_off hb hkv
  have hcs2 : 2 ≤ kv.2.current_step := by rw [hcs]; simp only [stepCount]; omega
  obtain ⟨hiz, hstz, hclz, h, hvis, ⟨hvh, hnch⟩, hzh⟩ := famInv hi hcs2 hcomp hd
  obtain ⟨_, hsubh, hclh, R, hpin, hcar⟩ := visInv hi hcs2 hcomp hvis
  have hclz := hclz hz.1
  have hclh := hclh hvh
  have hsz : Sub z kv.2 := hzh.trans hsubh
  have hcsz : z.current_step = stepCount φ := hstz.trans hcs
  have hcoh : ∀ {g : GPathB}, Sub g kv.2 → Snd φ (fun _ => True) g := fun hs x w hxw => by
    obtain ⟨a, _, h1, h2⟩ := hE.snd x w (hs.adj _ _ hxw); exact ⟨a, trivial, h1, h2⟩
  have hnp : NoProhib φ z := fun x hx => hE.np x (hsz.alive x hx)
  -- una solución que cumple los literales fijados de `h` concuerda con los pines y es camarilla de `h`
  have hagr : ∀ a, (∀ l, FixedLit h l → l.v < φ.nVars → litVal a l = true) →
      ∀ r ∈ R, Agrees kv.2.current_step (pidOfAssign φ a) r := by
    intro a hL r hr h0 hlt
    rw [pid_id]
    exact sel_of_pinned hb (hcoh hsubh) hclh hvh h0 (by rw [hsubh.step]; exact hlt) (hpin hvh r hr) hL
  refine ⟨hcsz, hz.1, hz.2, hiz, hclz, hcoh hsz, hnp,
    not_upConflict hb hcsz (hcoh hsz) hclz hnp hz.1 (fun _ h => h.1) (fun _ h => h.2),
    ⟨R, fun r hr s hs hss => hpin hvh r hr s (hzh.alive s hs) hss, ?_⟩, ?_⟩
  · rintro ⟨a, ha, hag⟩
    exact hnch ⟨_, hcar a ha (by rw [hcs]; exact hag)⟩
  · rintro ⟨a, ha, hL⟩
    have hLh : ∀ l, FixedLit h l → l.v < φ.nVars → litVal a l = true :=
      fun l hl hlv => hL l (fun x hx => hl x (hzh.alive x hx)) hlv
    exact hnch ⟨_, hcar a ha (hagr a hLh)⟩

/-- **Paso 1, para los visitados.** -/
theorem zombieFacts_of_visited (hb : Bounded φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ) {h : GPathB}
    (hvis : Visited kv.2 h) (hz : Zombie h) : ZombieFacts φ h :=
  zombieFacts_of_fam hb hkv (DropFam.root hvis hz) hz

/-- **Paso 1, desde el atasco.** Si el lector se atasca en un estado final, visita un zombi con todos esos datos. -/
theorem zombieFacts_of_readG_none (hb : Bounded φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ)
    (hv : (reviewAll kv.2).isValid = true) (hnone : readG kv.2 = none) :
    ∃ h, Visited kv.2 h ∧ ZombieFacts φ h := by
  obtain ⟨hi, _, _⟩ := final_data hb hkv
  obtain ⟨h, hvis, hvh, hnc⟩ := exists_zombie_of_readG_none kv.2 hv hi.docs hnone
  exact ⟨h, hvis, zombieFacts_of_visited hb hkv hvis ⟨hvh, hnc⟩⟩

-- ============================================================
-- Paso 2: el zombi mínimo
-- ============================================================

/-- **Zombi mínimo**: un zombi de la familia de `g₀` con la menor medida. -/
def MinZombie (g₀ z : GPathB) : Prop :=
  DropFam g₀ z ∧ Zombie z ∧ ∀ z', DropFam g₀ z' → Zombie z' → z.measure ≤ z'.measure

theorem exists_minZombie {g₀ : GPathB} (h : ∃ z, DropFam g₀ z ∧ Zombie z) : ∃ z, MinZombie g₀ z := by
  obtain ⟨z, h1, h2⟩ := h
  suffices H : ∀ n, ∀ z, DropFam g₀ z → Zombie z → z.measure ≤ n → ∃ z, MinZombie g₀ z from
    H _ z h1 h2 (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro z h1 h2 hn; exact ⟨z, h1, h2, fun _ _ _ => by omega⟩
  | succ n ih =>
    intro z h1 h2 hn
    exact Classical.byContradiction fun hno => hno ⟨z, h1, h2, fun z' h1' h2' =>
      Classical.byContradiction fun hlt => hno (ih z' h1' h2' (by omega))⟩

/-- **Existe un zombi mínimo cuando el lector se atasca.** -/
theorem exists_minZombie_of_readG_none (g₀ : GPathB) (hv : (reviewAll g₀).isValid = true) (hdocs : AliveDocs g₀)
    (hnone : readG g₀ = none) : ∃ z, MinZombie g₀ z := by
  obtain ⟨h, hvis, hvh, hnc⟩ := exists_zombie_of_readG_none g₀ hv hdocs hnone
  exact exists_minZombie ⟨h, DropFam.root hvis ⟨hvh, hnc⟩, hvh, hnc⟩

/-- Lo que sale de un zombi por una operación que solo borra, si es válido, es un zombi. -/
theorem zombie_of_sub {z z' : GPathB} (hz : Zombie z) (hnd : NodupIds z) (hs : Sub z' z)
    (hv : z'.isValid = true) : Zombie z' :=
  ⟨hv, fun ⟨S, hS⟩ => hz.2 ⟨S, carried_of_sub hs hnd hS⟩⟩

/-- **La propiedad local del mínimo, quitando.** Quitar cualquier vivo (con otros, si se quiere) y revisar deja el
zombi mínimo inválido. -/
theorem MinZombie.drop_invalid {g₀ z : GPathB} (hm : MinZombie g₀ z) (hnd : NodupIds z) {ys : List PathNodeId}
    {y : PathNodeId} (hy : y ∈ z.alive) (hys : y ∈ ys) : (dropRev z ys).isValid = false := by
  cases hv : (dropRev z ys).isValid
  · rfl
  · have hz' := zombie_of_sub hm.2.1 hnd (sub_dropRev z ys) hv
    have := hm.2.2 _ (DropFam.drop ys hm.1) hz'
    have := measure_dropRev_lt hy hys
    omega

/-- **La propiedad local del mínimo, fijando.** Todo pin en un paso con elección deja el zombi mínimo inválido: está
atascado en todos sus pasos con elección. -/
theorem MinZombie.pin_invalid {g₀ z : GPathB} (hm : MinZombie g₀ z) (hnd : NodupIds z) (hdocs : AliveDocs z)
    {q : PathNodeId} (hck : choiceAt z q.id.step = true) : (z.filterAll [q.id]).isValid = false := by
  cases hv : (z.filterAll [q.id]).isValid
  · rfl
  · have hz' := zombie_of_sub hm.2.1 hnd (shrinks_filterAll z [q.id]).1 hv
    have := hm.2.2 _ (DropFam.pin q hm.1) hz'
    have := measure_pin_lt hm.2.1.1 hdocs hck rfl
    omega

end GPathB

end AbsSatBingo.Model
