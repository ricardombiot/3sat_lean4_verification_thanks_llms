-- lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitFree.lean
import AbsSatBingo.Model.ForbidOnUnit
import AbsSatBingo.Model.ForbidOnWinPin
import AbsSatBingo.Model.ForbidOnTop

/-!
# Las hipótesis de máquina del camino 1, sin hipótesis

`ForbidOnUnit` cerró los pines en toda clase `ClassUP` con dos hipótesis sobre el estado final de `runM .on`: sus
parejas de vecinos caben en una misma asignación (`Snd φ (fun _ => True)`) y ningún vivo tiene la ventana prohibida
(`NoProhib`). Aquí salen las dos para **toda** fórmula, como invariante de línea.

**El invariante de entrada** (`EntC φ T key g`):

* `Snd φ (SelE φ T key) g`: toda pareja de vecinos está en la rama de una asignación que elige la clave en `T - 1`.
  No pide que la asignación sea solución: por eso es cerrado por **mayoría para toda fórmula** (la mayoría de tres
  asignaciones con la misma clave tiene la clave), y no hace falta el semirretículo de Horn.
* `PairCl g`: toda pareja de vecinos tiene un vecino común en cada paso.
* `NoProhib φ g`.

**El caso que usaba la completitud.** En `snd_filter`, cuando el filtro del requisito `r` no mata a nadie, el testigo
de la pareja venía de la completitud (pide `ValidUpTo`). Aquí lo da `PairCl`: la pareja tiene un vecino común `s` en
el paso de `r`, `s` es `r` (no hubo víctimas), y la mayoría de las tres ramas pasa por los tres. En el UP sin ventana
saltada pasa lo mismo con un padre común en `T - 1`.

* `entC_filter`, `entC_upOn`, `entC_joinOn`: las tres operaciones de la máquina.
* `cInv_steps`: el invariante en todas las líneas.
* **`pinKeepsOn_classUP`**: en toda clase `ClassUP`, todo conjunto de pines que `pinOn` deja válido conserva una
  solución que los cumple, y el estado fijado la lleva. **Sin hipótesis de máquina.**
* `pinKeepsOn_horn_free`, `pinKeepsOn_dualHorn` (`classUP_dualHorn`, el modelo máximo).
-/

namespace AbsSatBingo.Model

open AbsSatBin.Utils.Alias
open AbsSatBin.Cnf
open AbsSatBin.GraphMap.CnfMapBin
open AbsSatBin.GraphMap.CnfSelBin
open AbsSatBin.GraphPath.Model.GPathM (intRange shiftPid dedupPids mem_dedupPids)

-- ============================================================
-- Dual-Horn: el modelo máximo
-- ============================================================

/-- **Dual-Horn**: cada cláusula tiene a lo sumo un literal negativo (contando las repeticiones como el mismo). -/
def DualHorn (φ : Cnf) : Prop :=
  ∀ c ∈ φ.clauses, ∀ l ∈ lits c, ∀ l' ∈ lits c, l.pos = false → l'.pos = false → l = l'

/-- **Dual-Horn está en la clase.** La asignación «falso lo derivado negativo, cierto lo demás». -/
theorem classUP_dualHorn {φ : Cnf} (hh : DualHorn φ) : ClassUP φ := by
  intro L hn
  classical
  let a : Assign := fun v => !decide (Derives φ L ⟨v, false⟩)
  have ha : ∀ v, a v = false ↔ Derives φ L ⟨v, false⟩ := fun v => by simp [a]
  have tr : ∀ l, Derives φ L l → litVal a l = true := by
    intro l hl
    obtain ⟨v, p⟩ := l
    cases p
    · simp [litVal, (ha v).mpr hl]
    · have : a v = true := by
        cases hav : a v
        · exact absurd ⟨_, hl, by simpa [litNeg] using (ha v).mp hav⟩ hn
        · rfl
      simp [litVal, this]
  have posF : ∀ l, l.pos = true → litVal a l = false → Derives φ L (litNeg l) := by
    intro l hp hf
    obtain ⟨v, p⟩ := l
    simp only at hp; subst hp
    have : a v = false := by simpa [litVal] using hf
    simpa [litNeg] using (ha v).mp this
  refine ⟨a, fun c hc => Classical.byContradiction fun hsat => ?_, fun l hl => tr l (Derives.base hl)⟩
  simp only [SatClause, not_or, Bool.not_eq_true] at hsat
  obtain ⟨f1, f2, f3⟩ := hsat
  have hf : ∀ l ∈ lits c, litVal a l = false := by
    intro l hl
    simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  by_cases hp : ∃ p ∈ lits c, p.pos = false
  · obtain ⟨p, hpm, hpp⟩ := hp
    have hd : Derives φ L p := Derives.unit hc hpm (fun l' hl' hne => by
      have hpos : l'.pos = true := by
        cases hq : l'.pos
        · exact absurd (hh c hc l' hl' p hpm hq hpp) hne
        · rfl
      exact posF l' hpos (hf l' hl'))
    have := hf p hpm
    rw [tr p hd] at this
    cases this
  · have hp : ∀ l' ∈ lits c, l'.pos = true := fun l' hl' => by
      cases hq : l'.pos
      · exact absurd ⟨l', hl', hq⟩ hp
      · rfl
    have hall : ∀ l' ∈ lits c, Derives φ L (litNeg l') := fun l' hl' => posF l' (hp l' hl') (hf l' hl')
    have h1 : c.l1 ∈ lits c := by simp [lits]
    exact hn ⟨c.l1, Derives.unit hc h1 (fun l' hl' _ => hall l' hl'), hall c.l1 h1⟩

namespace GPathB

open Driver Machine MachineOn

variable {φ : Cnf}

-- ============================================================
-- El invariante de entrada
-- ============================================================

/-- **Cierre por parejas**: toda pareja de vecinos tiene un vecino común en cada paso. -/
def PairCl (g : GPathB) : Prop :=
  ∀ x w, g.Adj x w → ∀ l, 0 ≤ l → l < g.current_step → ∃ s : PathNodeId, s.id.step = l ∧ g.Adj x s ∧ g.Adj w s

/-- Las asignaciones que eligen la clave `k` de una entrada de la línea `T` (sin pedir que sean soluciones). -/
def SelE (φ : Cnf) (T : Int) (k : NodeId) (a : Assign) : Prop := selOfAssign φ a (T - 1) = k

/-- **El invariante de una entrada.** -/
structure EntC (φ : Cnf) (T : Int) (k : NodeId) (g : GPathB) : Prop where
  snd  : Snd φ (SelE φ T k) g
  pair : PairCl g
  np   : NoProhib φ g

theorem pairCl_of_closed {g : GPathB} (h : ClosedState g) (hea : EdgesAlive g) : PairCl g := by
  intro x w hxw l h0 hl
  obtain ⟨hx, hw⟩ := hea x w hxw
  obtain ⟨r, hrs, hxr, hwr⟩ := h.pair (y := x) (w := w) ⟨hx, hw, hxw⟩ l h0 hl
  exact ⟨r, hrs, hxr.2.2, hwr.2.2⟩

/-- **La mayoría de tres ramas** de las tres aristas de un triángulo pasa por sus tres nodos, y conserva lo que las
tres asignaciones eligen en común. -/
theorem merge3 {P : Assign → Prop} (hP : ∀ a b c, P a → P b → P c → P (maj3 a b c)) {g : GPathB}
    (hs : Snd φ P g) {x w s : PathNodeId} (hxw : g.Adj x w) (hxs : g.Adj x s) (hws : g.Adj w s) :
    ∃ a, P a ∧ pidOfAssign φ a x.id.step = x ∧ pidOfAssign φ a w.id.step = w ∧ pidOfAssign φ a s.id.step = s := by
  obtain ⟨a0, h0, hx0, hw0⟩ := hs x w hxw
  obtain ⟨a1, h1, hx1, hs1⟩ := hs x s hxs
  obtain ⟨a2, h2, hw2, hs2⟩ := hs w s hws
  exact ⟨maj3 a0 a1 a2, hP _ _ _ h0 h1 h2, (pid_maj_ab (hx0.trans hx1.symm)).trans hx0,
    (pid_maj_ac (hw0.trans hw2.symm)).trans hw0, (pid_maj_bc (hs1.trans hs2.symm)).trans hs1⟩

/-- Lo que se elige en un conjunto de pasos es cerrado por mayoría. -/
theorem maj_sel {k : Int} {r : NodeId} {a b c : Assign} (ha : selOfAssign φ a k = r) (hb : selOfAssign φ b k = r) :
    selOfAssign φ (maj3 a b c) k = r := by
  rw [sel_maj_ab (ha.trans hb.symm)]; exact ha

theorem selE_maj {T : Int} {k : NodeId} (reqs : List NodeId) :
    ∀ a b c, (SelE φ T k a ∧ ∀ r ∈ reqs, selOfAssign φ a r.step = r) →
      (SelE φ T k b ∧ ∀ r ∈ reqs, selOfAssign φ b r.step = r) →
      (SelE φ T k c ∧ ∀ r ∈ reqs, selOfAssign φ c r.step = r) →
      (SelE φ T k (maj3 a b c) ∧ ∀ r ∈ reqs, selOfAssign φ (maj3 a b c) r.step = r) :=
  fun _ _ _ ha hb _ => ⟨maj_sel ha.1 hb.1, fun r hr => maj_sel (ha.2 r hr) (hb.2 r hr)⟩

-- ============================================================
-- El filtro
-- ============================================================

/-- **El filtro de un requisito conserva el invariante**, sin completitud: el caso sin víctimas lo cierra
`PairCl`. -/
theorem entC_filter {E : GPathB} {T : Int} {k : NodeId} {reqs : List NodeId} (hE : SInvB E)
    (hcs : E.current_step = T) (hvE : E.isValid = true) (hlen : reqs.length ≤ 1)
    (hrange : ∀ r ∈ reqs, 1 ≤ r.step ∧ r.step < T) (hT2 : 2 ≤ T ∨ E.dirty = false) (hC : EntC φ T k E)
    (hvY : (E.filterAllOn reqs).isValid = true) :
    Snd φ (fun a => SelE φ T k a ∧ ∀ r ∈ reqs, selOfAssign φ a r.step = r) (E.filterAllOn reqs) ∧
      PairCl (E.filterAllOn reqs) ∧ NoProhib φ (E.filterAllOn reqs) := by
  have hshape : reqs = [] ∨ ∃ r, reqs = [r] := by
    match reqs, hlen with
    | [], _ => exact Or.inl rfl
    | [r], _ => exact Or.inr ⟨r, rfl⟩
    | _ :: _ :: _, h => simp at h
  have hsh := (shrinks_filterAllOn E reqs).1
  have hnp : NoProhib φ (E.filterAllOn reqs) := fun x hx => hC.np x (hsh.alive x hx)
  have hmaj := selE_maj (φ := φ) (T := T) (k := k) reqs
  have hmajE : ∀ a b c, SelE φ T k a → SelE φ T k b → SelE φ T k c → SelE φ T k (maj3 a b c) :=
    fun _ _ _ ha hb _ => maj_sel ha hb
  cases hd : (reqs.foldl filterRequire E).dirty
  · -- sin víctimas: el estado no cambia y la línea del requisito ya es el requisito
    obtain ⟨e, hnv⟩ := foldl_clean reqs hd
    have hdE : E.dirty = false := by rw [e] at hd; exact hd
    have hY : E.filterAllOn reqs = E := by
      unfold filterAllOn reviewOn
      rw [e]
      exact reviewFuelOn_skip (by simp [hdE])
    rw [hY]
    refine ⟨fun x w hxw => ?_, hC.pair, hC.np⟩
    rcases hshape with rfl | ⟨r, rfl⟩
    · obtain ⟨a, ha, hx, hw⟩ := hC.snd x w hxw
      exact ⟨a, ⟨ha, fun r hr => absurd hr List.not_mem_nil⟩, hx, hw⟩
    · obtain ⟨hr1, hr2⟩ := hrange r (List.mem_singleton_self _)
      obtain ⟨s, hss, hxs, hws⟩ := hC.pair x w hxw r.step (by omega) (by rw [hcs]; exact hr2)
      have hsa : s ∈ E.alive := (hE.edges x s hxs).2
      obtain ⟨n, hn, hnid⟩ := hE.docs s hsa
      have hsid : s.id = r := by
        have := hnv hvE r (List.mem_singleton_self _) n
          (by unfold line; exact List.mem_filter.mpr ⟨hn, by rw [hnid, hss]; simp⟩)
        rw [hnid] at this; exact this
      obtain ⟨a, ha, hx, hw, hs⟩ := merge3 hmajE hC.snd hxw hxs hws
      refine ⟨a, ⟨ha, fun r' hr' => ?_⟩, hx, hw⟩
      rw [List.mem_singleton] at hr'; subst hr'
      have := congrArg PathNodeId.id hs
      rw [pid_id, hss] at this
      rw [this, hsid]
  · -- con víctimas: el review corre y deja el estado cerrado
    have h2 : 2 ≤ T := by
      rcases hT2 with h | h
      · exact h
      · match reqs, hrange, hd with
        | [], _, hd => simp only [List.foldl_nil] at hd; rw [h] at hd; cases hd
        | r :: _, hrange, _ => have := hrange r (List.mem_cons_self ..); omega
    have e : E.filterAllOn reqs = E.pinOn reqs := by
      unfold filterAllOn pinOn
      congr 1
      generalize reqs.foldl filterRequire E = F at hd
      cases F
      simp_all
    rw [e] at hvY hnp ⊢
    have hiY : SInvB (E.pinOn reqs) := sInvB_pinOn hE reqs
    have hcl : ClosedState (E.pinOn reqs) := closedState_pinOn hE hvY (by rw [hcs]; exact h2)
    have hsub := sub_pinOn E reqs
    refine ⟨fun x w hxw => ?_, pairCl_of_closed hcl hiY.edges, hnp⟩
    rcases hshape with rfl | ⟨r, rfl⟩
    · obtain ⟨a, ha, hx, hw⟩ := hC.snd x w (hsub.adj _ _ hxw)
      exact ⟨a, ⟨ha, fun r hr => absurd hr List.not_mem_nil⟩, hx, hw⟩
    · obtain ⟨hr1, hr2⟩ := hrange r (List.mem_singleton_self _)
      obtain ⟨hxa, hwa⟩ := hiY.edges x w hxw
      obtain ⟨s, hss, hxs, hws⟩ := hcl.pair (y := x) (w := w) ⟨hxa, hwa, hxw⟩ r.step (by omega)
        (by rw [step_pinOn, hcs]; exact hr2)
      have hsid : s.id = r := pinned_pinOn hE.docs hvY r (List.mem_singleton_self _) s hxs.2.1 hss
      obtain ⟨a, ha, hx, hw, hs⟩ := merge3 hmajE hC.snd (hsub.adj _ _ hxw) (hsub.adj _ _ hxs.2.2)
        (hsub.adj _ _ hws.2.2)
      refine ⟨a, ⟨ha, fun r' hr' => ?_⟩, hx, hw⟩
      rw [List.mem_singleton] at hr'; subst hr'
      have := congrArg PathNodeId.id hs
      rw [pid_id, hss] at this
      rw [this, hsid]

-- ============================================================
-- El UP
-- ============================================================

/-- **Subir una rama** del remitente filtrado a un nodo de la fila: sin pedir que sea solución. -/
theorem liftSel (hb : Bounded φ) {T : Int} (hT : 1 ≤ T) {k d : NodeId} (hdk : d ∈ sonsOfMap φ k)
    (hdm : d ∈ mapNodes φ T) {Y : GPathB} {a : Assign}
    (ha : SelE φ T k a ∧ ∀ r ∈ reqOf φ d, selOfAssign φ a r.step = r) {q n : PathNodeId}
    (hq : pidOfAssign φ a (T - 1) = q) (hqn : q ∈ Y.rowParents d n) :
    ∃ a', SelE φ (T + 1) d a' ∧ pidOfAssign φ a' T = n ∧ ∀ j, j < T → pidOfAssign φ a' j = pidOfAssign φ a j := by
  obtain ⟨a', hlow, htop⟩ := adjust hb a hT (by rw [ha.1]; exact hdk) hdm ha.2
  have hpl : ∀ j, j < T → pidOfAssign φ a' j = pidOfAssign φ a j := fun j hj =>
    pid_eq_of_sels (hlow j hj) (fun _ => hlow _ (by omega)) (fun _ => hlow _ (by omega))
  have hpT : pidOfAssign φ a' T = n := by
    have h1 := shift_pid φ a' T (by omega)
    rw [hpl (T - 1) (by omega), hq, htop] at h1
    have h2 := (List.mem_filter.mp hqn).2
    rw [← h1]; exact beq_iff_eq.mp h2
  exact ⟨a', by unfold SelE; rw [show T + 1 - 1 = T by omega]; exact htop, hpT, hpl⟩

section Up

variable {Y : GPathB} {T : Int} {d : NodeId}

/-- Un vivo de la última fila es padre de su desplazado, que es de la fila si no se saltó ninguna ventana. -/
theorem shift_newRow (hiY : SInvB Y) (hcs : Y.current_step = T) (hT : 1 ≤ T) {p : PathNodeId} (hpa : p ∈ Y.alive)
    (hps : p.id.step = T - 1) (hsk : Y.skipsWindow d (isProhibited φ) = false) :
    shiftPid p d ∈ Y.newRowIds d (isProhibited φ) ∧ p ∈ Y.rowParents d (shiftPid p d) := by
  obtain ⟨n, hn, hnid⟩ := hiY.docs p hpa
  have hnpar : p ∈ Y.newParents := by
    unfold newParents
    rw [if_pos (by rw [hcs]; omega)]
    refine List.mem_map.mpr ⟨n, List.mem_filter.mpr ⟨hn, ?_⟩, hnid⟩
    rw [hnid, hcs, hps]; simp
  have hrow : shiftPid p d ∈ Y.shiftRowIds d := by
    unfold shiftRowIds
    rw [if_pos (by rw [hcs]; omega)]
    exact (mem_dedupPids _ _).mpr (List.mem_map.mpr ⟨_, hnpar, rfl⟩)
  refine ⟨List.mem_filter.mpr ⟨hrow, ?_⟩, List.mem_filter.mpr ⟨hnpar, by simp⟩⟩
  unfold skipsWindow at hsk
  have := List.any_eq_false.mp hsk _ hrow
  simpa using this

theorem pairCl_congr {A B : GPathB} (ha : A.alive = B.alive) (he : A.edges = B.edges)
    (hc : A.current_step = B.current_step) (h : PairCl B) : PairCl A := by
  have hadj : ∀ x w, A.Adj x w ↔ B.Adj x w := by
    intro x w; unfold Adj adjb isAlive hasEdge; rw [ha, he]
  intro x w hxw l h0 hl
  obtain ⟨s, hss, h1, h2⟩ := h x w ((hadj x w).mp hxw) l h0 (by rw [← hc]; exact hl)
  exact ⟨s, hss, (hadj x s).mpr h1, (hadj w s).mpr h2⟩

/-- **La llegada conserva el invariante**, para cualquier estado `A` que salga de la fila nueva borrando y que, o
esté cerrado (el review corrió), o sea la fila tal cual sin ventanas saltadas. Sirve para `upOn` y para `up`. -/
theorem entC_arrival (hb : Bounded φ) {k : NodeId} (hiY : SInvB Y) (hcs : Y.current_step = T) (hT : 1 ≤ T)
    (hda : DocsAlive Y) (hdk : d ∈ sonsOfMap φ k) (hdm : d ∈ mapNodes φ T)
    (hs : Snd φ (fun a => SelE φ T k a ∧ ∀ r ∈ reqOf φ d, selOfAssign φ a r.step = r) Y)
    (hp : PairCl Y) (hnp : NoProhib φ Y) {A : GPathB} (hsub : Sub A (Y.addNode d "" (isProhibited φ)))
    (hiAe : EdgesAlive A)
    (hcase : ClosedState A ∨ (Y.skipsWindow d (isProhibited φ) = false ∧
      A.alive = (Y.addNode d "" (isProhibited φ)).alive ∧ A.edges = (Y.addNode d "" (isProhibited φ)).edges)) :
    EntC φ (T + 1) d A := by
  have hd : d.step = Y.current_step := by rw [hcs]; exact mapNodes_step φ T d hdm
  have hiN : SInvB (Y.addNode d "" (isProhibited φ)) := sInvB_addNode hiY hd (by rw [hd, hcs]; omega)
  have cls : ∀ {q : PathNodeId}, q ∈ (Y.addNode d "" (isProhibited φ)).alive →
      (q ∈ Y.alive ∧ q.id.step < T) ∨ (q ∈ Y.newRowIds d (isProhibited φ) ∧ q.id.step = T) := by
    intro q hq
    have := alive_addNode_cases (title := "") (forb := isProhibited φ) hiY.docs hiY.below hd hq
    rw [hcs] at this; exact this
  have hmajY := selE_maj (φ := φ) (T := T) (k := k) (reqOf φ d)
  -- un nodo de la fila y un vecino viejo
  have newOld : ∀ {n w : PathNodeId}, n ∈ Y.newRowIds d (isProhibited φ) → w.id.step < T →
      (Y.addNode d "" (isProhibited φ)).Adj n w →
      ∃ a, SelE φ (T + 1) d a ∧ pidOfAssign φ a T = n ∧ pidOfAssign φ a w.id.step = w := by
    intro n w hn hw hnw
    obtain ⟨q, hq, hqw⟩ := rowParent_of_newAdj (title := "") hiY.docs hiY.below hiY.edges hd hn
      (by rw [hcs]; exact hw) hnw
    obtain ⟨_, _, _, hqs⟩ := step_of_newParents (rowParents_sub hq)
    obtain ⟨a, ha, hq', hw'⟩ := hs q w hqw
    rw [hqs, hcs] at hq'
    obtain ⟨a', hS, hpT, hpl⟩ := liftSel hb hT hdk hdm ha hq' hq
    exact ⟨a', hS, hpT, by rw [hpl _ hw]; exact hw'⟩
  -- NoProhib
  have hnpA : NoProhib φ A := by
    intro x hx
    rcases cls (hsub.alive x hx) with ⟨h, _⟩ | ⟨h, _⟩
    · exact hnp x h
    · have := (List.mem_filter.mp h).2; simpa using this
  have hcsA : A.current_step = T + 1 := by
    rw [hsub.step]; show Y.current_step + 1 = _; rw [hcs]
  -- Snd
  have hsndA : Snd φ (SelE φ (T + 1) d) A := by
    intro x w hxw
    obtain ⟨hxa, hwa⟩ := hiAe x w hxw
    have hxw' := hsub.adj _ _ hxw
    rcases cls (hsub.alive x hxa) with ⟨hxY, hxs⟩ | ⟨hxn, hxs⟩ <;>
      rcases cls (hsub.alive w hwa) with ⟨hwY, hws⟩ | ⟨hwn, hws⟩
    · -- dos nodos viejos
      have hxwY : Y.Adj x w := adj_addNode_old (title := "") (forb := isProhibited φ) hd (by rw [hcs]; exact hxs)
        (by rw [hcs]; exact hws) hxw'
      cases hsk : Y.skipsWindow d (isProhibited φ)
      · -- sin ventana saltada: un padre común en `T - 1` y su desplazado
        obtain ⟨p, hps, hxp, hwp⟩ := hp x w hxwY (T - 1) (by omega) (by rw [hcs]; omega)
        have hpa : p ∈ Y.alive := (hiY.edges x p hxp).2
        obtain ⟨m, hm, hmx, hmw, hmp⟩ := merge3 hmajY hs hxwY hxp hwp
        obtain ⟨_, hpar⟩ := shift_newRow hiY hcs hT hpa hps hsk
        rw [hps] at hmp
        obtain ⟨a', hS, _, hpl⟩ := liftSel hb hT hdk hdm hm hmp hpar
        exact ⟨a', hS, by rw [hpl _ hxs]; exact hmx, by rw [hpl _ hws]; exact hmw⟩
      · -- ventana saltada: la llegada revisada está cerrada y hay una cima común
        have hcl : ClosedState A := by
          rcases hcase with h | ⟨h, _⟩
          · exact h
          · rw [hsk] at h; cases h
        obtain ⟨n, hns, hxn, hwn⟩ := hcl.pair (y := x) (w := w) ⟨hxa, hwa, hxw⟩ T (by omega) (by rw [hcsA]; omega)
        have hnnew : n ∈ Y.newRowIds d (isProhibited φ) := by
          rcases cls (hsub.alive n hxn.2.1) with ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact h
        obtain ⟨a1, hS1, hn1, hx1⟩ := newOld hnnew hxs ((adj_symm _ _ _).mp (hsub.adj _ _ hxn.2.2))
        obtain ⟨a2, hS2, hn2, hw2⟩ := newOld hnnew hws ((adj_symm _ _ _).mp (hsub.adj _ _ hwn.2.2))
        obtain ⟨a0, -, hx0, hw0⟩ := hs x w hxwY
        refine ⟨maj3 a0 a1 a2, ?_, (pid_maj_ab (hx0.trans hx1.symm)).trans hx0,
          (pid_maj_ac (hw0.trans hw2.symm)).trans hw0⟩
        unfold SelE at hS1 hS2 ⊢
        rw [sel_maj_bc (hS1.trans hS2.symm)]; exact hS1
    · -- x viejo, w de la fila
      obtain ⟨a, hS, hpT, hpx⟩ := newOld hwn hxs ((adj_symm _ _ _).mp hxw')
      exact ⟨a, hS, hpx, by rw [hws]; exact hpT⟩
    · -- x de la fila, w viejo
      obtain ⟨a, hS, hpT, hpw⟩ := newOld hxn hws hxw'
      exact ⟨a, hS, by rw [hxs]; exact hpT, hpw⟩
    · -- los dos de la fila: son el mismo
      have e : x = w := adj_addNode_new (title := "") (forb := isProhibited φ) hiY.docs hiY.below hiY.edges
        (by rw [hcs]; exact hxs) (by rw [hcs]; exact hws) hxw'
      subst e
      obtain ⟨q, hq, hqa, hqs⟩ := exists_rowParent (d := d) (forb := isProhibited φ) hda (by rw [hcs]; omega) hxn
      obtain ⟨a, ha, hq', _⟩ := hs q q (adj_refl _ _ hqa)
      rw [hqs, hcs] at hq'
      obtain ⟨a', hS, hpT, _⟩ := liftSel hb hT hdk hdm ha hq' hq
      exact ⟨a', hS, by rw [hxs]; exact hpT, by rw [hxs]; exact hpT⟩
  -- PairCl
  have hpairA : PairCl A := by
    rcases hcase with hcl | ⟨hsk, hal, hed⟩
    · exact pairCl_of_closed hcl hiAe
    · refine pairCl_congr hal hed (by rw [hcsA]; show T + 1 = Y.current_step + 1; rw [hcs]) ?_
      have hcsN : (Y.addNode d "" (isProhibited φ)).current_step = T + 1 := by
        show Y.current_step + 1 = _; rw [hcs]
      -- un nodo de la fila y un vecino viejo tienen vecino común en cada paso
      have pcNew : ∀ {n w : PathNodeId}, n ∈ Y.newRowIds d (isProhibited φ) → w ∈ Y.alive → w.id.step < T →
          (Y.addNode d "" (isProhibited φ)).Adj n w → ∀ l, 0 ≤ l → l < T + 1 →
          ∃ s : PathNodeId, s.id.step = l ∧ (Y.addNode d "" (isProhibited φ)).Adj n s ∧
            (Y.addNode d "" (isProhibited φ)).Adj w s := by
        intro n w hn hwa hw hnw l h0 hl
        have hns : n.id.step = T := by rw [newRow_id' hn, mapNodes_step φ T d hdm]
        by_cases hlT : l < T
        · obtain ⟨q, hq, hqw⟩ := rowParent_of_newAdj (title := "") hiY.docs hiY.below hiY.edges hd hn
            (by rw [hcs]; exact hw) hnw
          obtain ⟨s, hss, hqs, hws⟩ := hp q w hqw l h0 (by rw [hcs]; exact hlT)
          have hsa : s ∈ Y.alive := (hiY.edges q s hqs).2
          exact ⟨s, hss, adj_addNode_row hn hsa (by rw [hss, hns]; exact hlT) hq hqs, adj_addNode_mono hws⟩
        · refine ⟨n, by rw [hns]; omega, adj_refl _ _ (List.mem_append_right _ hn), (adj_symm _ _ _).mp hnw⟩
      intro x w hxw l h0 hl
      rw [hcsN] at hl
      obtain ⟨hxa, hwa⟩ := hiN.edges x w hxw
      rcases cls hxa with ⟨hxY, hxs⟩ | ⟨hxn, hxs⟩ <;> rcases cls hwa with ⟨hwY, hws⟩ | ⟨hwn, hws⟩
      · have hxwY : Y.Adj x w := adj_addNode_old (title := "") (forb := isProhibited φ) hd (by rw [hcs]; exact hxs)
          (by rw [hcs]; exact hws) hxw
        by_cases hlT : l < T
        · obtain ⟨s, hss, hxs', hws'⟩ := hp x w hxwY l h0 (by rw [hcs]; exact hlT)
          exact ⟨s, hss, adj_addNode_mono hxs', adj_addNode_mono hws'⟩
        · obtain ⟨p, hps, hxp, hwp⟩ := hp x w hxwY (T - 1) (by omega) (by rw [hcs]; omega)
          have hpa : p ∈ Y.alive := (hiY.edges x p hxp).2
          obtain ⟨hnew, hpar⟩ := shift_newRow hiY hcs hT hpa hps hsk
          have hns : (shiftPid p d).id.step = T := by rw [newRow_id' hnew, mapNodes_step φ T d hdm]
          refine ⟨shiftPid p d, by rw [hns]; omega, ?_, ?_⟩
          · exact (adj_symm _ _ _).mp (adj_addNode_row hnew hxY (by rw [hns]; exact hxs) hpar ((adj_symm _ _ _).mp hxp))
          · exact (adj_symm _ _ _).mp (adj_addNode_row hnew hwY (by rw [hns]; exact hws) hpar ((adj_symm _ _ _).mp hwp))
      · obtain ⟨s, hss, h1, h2⟩ := pcNew hwn hxY hxs ((adj_symm _ _ _).mp hxw) l h0 hl
        exact ⟨s, hss, h2, h1⟩
      · exact pcNew hxn hwY hws hxw l h0 hl
      · have e : x = w := adj_addNode_new (title := "") (forb := isProhibited φ) hiY.docs hiY.below hiY.edges
          (by rw [hcs]; exact hxs) (by rw [hcs]; exact hws) hxw
        subst e
        obtain ⟨q, hq, hqa, hqs⟩ := exists_rowParent (d := d) (forb := isProhibited φ) hda (by rw [hcs]; omega) hxn
        have hqx : (Y.addNode d "" (isProhibited φ)).Adj x q :=
          adj_addNode_row hxn hqa (by rw [hqs, hcs, hxs]; omega) hq (adj_refl _ _ hqa)
        obtain ⟨s, hss, h1, _⟩ := pcNew hxn hqa (by rw [hqs, hcs]; omega) hqx l h0 hl
        exact ⟨s, hss, h1, h1⟩
  exact ⟨hsndA, hpairA, hnpA⟩

/-- **El UP `:on` conserva el invariante.** -/
theorem entC_upOn (hb : Bounded φ) {k : NodeId} (hiY : SInvB Y) (hcs : Y.current_step = T) (hT : 1 ≤ T)
    (hvY : Y.isValid = true) (hda : DocsAlive Y) (hdk : d ∈ sonsOfMap φ k) (hdm : d ∈ mapNodes φ T)
    (hs : Snd φ (fun a => SelE φ T k a ∧ ∀ r ∈ reqOf φ d, selOfAssign φ a r.step = r) Y)
    (hp : PairCl Y) (hnp : NoProhib φ Y)
    (hvA : (Y.upOn d "" (isProhibited φ)).isValid = true) :
    EntC φ (T + 1) d (Y.upOn d "" (isProhibited φ)) := by
  have hd : d.step = Y.current_step := by rw [hcs]; exact mapNodes_step φ T d hdm
  have hsub := sub_upOn_addNode (d := d) (title := "") (forb := isProhibited φ) hvY
  have hiA : SInvB (Y.upOn d "" (isProhibited φ)) := sInvB_upOn hiY hd (by rw [hd, hcs]; omega)
  have hiN : SInvB (Y.addNode d "" (isProhibited φ)) := sInvB_addNode hiY hd (by rw [hd, hcs]; omega)
  obtain ⟨T', hT'⟩ := upOn_eq (d := d) (title := "") (forb := isProhibited φ) hvY
  have hdirty : ((Y.addNode d "" (isProhibited φ)).setT T').dirty =
      (Y.dirty || Y.skipsWindow d (isProhibited φ)) := rfl
  refine entC_arrival hb hiY hcs hT hda hdk hdm hs hp hnp hsub hiA.edges ?_
  cases hdS : ((Y.addNode d "" (isProhibited φ)).setT T').dirty
  · right
    have hA : Y.upOn d "" (isProhibited φ) = (Y.addNode d "" (isProhibited φ)).setT T' := by
      rw [hT']; unfold reviewOn; exact reviewFuelOn_skip (by rw [hdS, Bool.and_false]; simp)
    rw [hdirty] at hdS; simp only [Bool.or_eq_false_iff] at hdS
    rw [hA]
    exact ⟨hdS.2, rfl, rfl⟩
  · left
    have hiS : SInvB ((Y.addNode d "" (isProhibited φ)).setT T') := sInvB_setT hiN T'
    rw [hT'] at hvA ⊢
    exact closedState_reviewOn hdS hvA hiS.docs hiS.nodup hiS.below hiS.zero
      (by show 2 ≤ Y.current_step + 1; rw [hcs]; omega)

theorem docsAlive_up {g : GPathB} {d : NodeId} {title : String} {forb : PathNodeId → Bool} (hda : DocsAlive g)
    (hv : (g.up d title forb).isValid = true) : DocsAlive (g.up d title forb) := by
  unfold up at hv ⊢
  split at hv
  · rename_i hvg
    rw [if_pos hvg]
    exact docsAlive_review hv (Or.inl (docsAlive_addNode hda))
  · rename_i hvg
    rw [if_neg hvg]; exact hda

/-- **El UP `:off` conserva el invariante.** -/
theorem entC_up (hb : Bounded φ) {k : NodeId} (hiY : SInvB Y) (hcs : Y.current_step = T) (hT : 1 ≤ T)
    (hvY : Y.isValid = true) (hda : DocsAlive Y) (hdk : d ∈ sonsOfMap φ k) (hdm : d ∈ mapNodes φ T)
    (hs : Snd φ (fun a => SelE φ T k a ∧ ∀ r ∈ reqOf φ d, selOfAssign φ a r.step = r) Y)
    (hp : PairCl Y) (hnp : NoProhib φ Y)
    (hvA : (Y.up d "" (isProhibited φ)).isValid = true) :
    EntC φ (T + 1) d (Y.up d "" (isProhibited φ)) := by
  have hd : d.step = Y.current_step := by rw [hcs]; exact mapNodes_step φ T d hdm
  have hsub := sub_up_addNode (d := d) (title := "") (forb := isProhibited φ) hvY
  have hiA : SInvB (Y.up d "" (isProhibited φ)) := sInvB_up hiY hd (by rw [hd, hcs]; omega)
  have hiN : SInvB (Y.addNode d "" (isProhibited φ)) := sInvB_addNode hiY hd (by rw [hd, hcs]; omega)
  have hupe : Y.up d "" (isProhibited φ) = (Y.addNode d "" (isProhibited φ)).review := by
    unfold up; rw [if_pos hvY]
  have hdirty : (Y.addNode d "" (isProhibited φ)).dirty = (Y.dirty || Y.skipsWindow d (isProhibited φ)) := rfl
  refine entC_arrival hb hiY hcs hT hda hdk hdm hs hp hnp hsub hiA.edges ?_
  cases hdS : (Y.addNode d "" (isProhibited φ)).dirty
  · right
    have hA : Y.up d "" (isProhibited φ) = Y.addNode d "" (isProhibited φ) := by
      rw [hupe]; unfold review; exact reviewFuel_skip (by rw [hdS, Bool.and_false]; simp)
    rw [hdirty] at hdS; simp only [Bool.or_eq_false_iff] at hdS
    rw [hA]
    exact ⟨hdS.2, rfl, rfl⟩
  · left
    rw [hupe] at hvA ⊢
    exact closedState_review hdS hvA hiN.docs hiN.nodup hiN.below hiN.zero
      (by show 2 ≤ Y.current_step + 1; rw [hcs]; omega)


end Up

-- ============================================================
-- El join
-- ============================================================

theorem entC_joinOn {T : Int} {k : NodeId} {A B : GPathB} (hA : EntC φ T k A) (hB : EntC φ T k B)
    (hcs : A.current_step = B.current_step) : EntC φ T k (joinOn A B) := by
  refine ⟨snd_joinOn hA.snd hB.snd, ?_, ?_⟩
  · obtain ⟨T', hT⟩ := joinOn_eq A B
    rw [hT]
    show PairCl (join A B)
    intro x w hxw l h0 hl
    have hl' : l < A.current_step := hl
    rcases adj_join_cases hxw with h | h
    · obtain ⟨s, hss, h1, h2⟩ := hA.pair x w h l h0 hl'
      exact ⟨s, hss, adj_join_left h1, adj_join_left h2⟩
    · obtain ⟨s, hss, h1, h2⟩ := hB.pair x w h l h0 (by rw [← hcs]; exact hl')
      exact ⟨s, hss, adj_join_right h1, adj_join_right h2⟩
  · obtain ⟨T', hT⟩ := joinOn_eq A B
    intro x hx
    rw [hT] at hx
    rcases (alive_join A B x).mp hx with h | h
    · exact hA.np x h
    · exact hB.np x h

-- ============================================================
-- Todas las líneas
-- ============================================================

/-- **El invariante de una línea**: cada entrada lo cumple con su clave. -/
def CInv (φ : Cnf) (T : Int) (line : Line) : Prop := ∀ kv ∈ line, EntC φ T kv.1 kv.2

theorem seed_dirty : (initSeedOn ⟨0, 0⟩ "").dirty = false := by rfl

theorem cInv_init (φ : Cnf) : CInv φ 1 (initM .on φ) := by
  have h0 := lInvX_init φ
  have hS := lInvS_init φ
  let d : NodeId := ⟨0, 0⟩
  have hmem : (d, initSeedOn d "") ∈ initM .on φ := by rw [initM_eq]; exact List.mem_singleton_self _
  have hstep : (initSeedOn d "").current_step = 1 := (h0.on _ hmem).1.step
  have hsub : Sub (initSeedOn d "") (GPathB.empty.addNode d "" (fun _ => false)) :=
    sub_upOn_addNode (g := GPathB.empty) (by rfl)
  have huniq : ∀ q ∈ (initSeedOn d "").alive, q = { id := ⟨0, 0⟩, parent_id := none, gparent_id := none } := by
    intro q hq
    have := hsub.alive q hq
    rw [seedRow_alive] at this
    exact List.mem_singleton.mp this
  have hea : EdgesAlive (initSeedOn d "") := (h0.inv _ hmem).edges
  intro kv hkv
  have hsnd := hS.snd kv hkv
  rw [initM_eq] at hkv
  rw [List.mem_singleton] at hkv
  subst hkv
  refine ⟨snd_mono hsnd (fun _ h => h.2), fun x w hxw l h0' hl => ?_, fun x hx => ?_⟩
  · obtain ⟨hx, hw⟩ := hea x w hxw
    have ex := huniq x hx
    have ew := huniq w hw
    rw [hstep] at hl
    refine ⟨x, by rw [ex]; show (0 : Int) = l; omega, adj_refl _ _ hx, ?_⟩
    rw [ew, ← ex]; exact adj_refl _ _ hx
  · rw [huniq x hx]
    have : ¬ midFusion φ < 0 := by unfold midFusion; omega
    simp [isProhibited, isL3, this]

/-- **El invariante en todas las líneas de la máquina `:on`**, sin hipótesis. -/
theorem cInv_steps (hb : Bounded φ) : ∀ n : Nat, CInv φ ((n : Int) + 1) (stepsM .on φ n (initM .on φ)) := by
  intro n
  induction n with
  | zero => exact cInv_init φ
  | succ n ih =>
    have h := lInvBase_steps φ n
    have hT : 1 ≤ (n : Int) + 1 := by omega
    have hlen := line_cases h.nodup h.keys
    have arr : ∀ kv ∈ stepsM .on φ n (initM .on φ), ∀ d, SendsOn φ kv d →
        EntC φ ((n : Int) + 1 + 1) d (arrOn φ kv d) := by
      intro kv hkv d hs
      have hent := h.on kv hkv
      have hok := hent.1
      have hd : d.step = kv.2.current_step := by rw [sonsOfMap_step φ kv.1 d hs.1, hok.key, hok.step]; omega
      have hi := h.inv kv hkv
      have hcsY : (kv.2.filterAllOn (reqOf φ d)).current_step = (n : Int) + 1 := by
        rw [step_filterAllOn]; exact hok.step
      have hvY : (kv.2.filterAllOn (reqOf φ d)).isValid = true :=
        valid_of_upOn (d := d) (title := "") (forb := isProhibited φ) hs.2
      have hiY := sInvB_filterAllOn hi (reqOf φ d)
      have hdaY := docsAlive_filterAllOn (h.docs kv hkv) (reqOf φ d) hvY
      have hdm : d ∈ mapNodes φ ((n : Int) + 1) := by
        have hk' : kv.1 ∈ mapNodes φ kv.1.step := by rw [hok.key]; exact h.keys kv hkv
        have := sonsOfMap_subset φ kv.1 hk' d hs.1
        rw [hok.key, show (n : Int) + 1 - 1 + 1 = (n : Int) + 1 by omega] at this
        exact this
      have hT2 : 2 ≤ (n : Int) + 1 ∨ kv.2.dirty = false := by
        cases n with
        | zero =>
          right
          have : kv ∈ initM .on φ := hkv
          rw [initM_eq, List.mem_singleton] at this
          rw [this]; exact seed_dirty
        | succ m => left; omega
      obtain ⟨sY, pY, npY⟩ := entC_filter hi hok.step hok.valid (reqOf_length_le_one φ d)
        (fun r hr => by have := reqOf_range hb r hr; rw [hd, hok.step] at this; exact this) hT2 (ih kv hkv) hvY
      exact entC_upOn hb hiY hcsY hT hvY hdaY hs.1 hdm sY pY npY hs.2
    rw [stepsM_succ, show ((n + 1 : Nat) : Int) + 1 = (n : Int) + 1 + 1 by push_cast; omega]
    intro E hE
    rcases entry_shapeOn hlen h.nodup hE with ⟨kv, hkv, hs, he⟩ | ⟨a, ha, b, hb', _, hsa, hsb, he⟩
    · rw [he]; exact arr kv hkv E.1 hs
    · have ea := (h.on a ha).1
      have eb := (h.on b hb').1
      have hcsa : (arrOn φ a E.1).current_step = (arrOn φ b E.1).current_step := by
        have h1 : EntOn ((n : Int) + 1 + 1) E.1 (arrOn φ a E.1) := entOn_upFilteringOn (h.on a ha) hsa.1 hsa.2
        have h2 : EntOn ((n : Int) + 1 + 1) E.1 (arrOn φ b E.1) := entOn_upFilteringOn (h.on b hb') hsb.1 hsb.2
        exact h1.1.step.trans h2.1.step.symm
      have hjoin : doJoinOn (arrOn φ a E.1) (arrOn φ b E.1) = joinOn (arrOn φ a E.1) (arrOn φ b E.1) := by
        have ea' : EntOn ((n : Int) + 1 + 1) E.1 (arrOn φ a E.1) := entOn_upFilteringOn (h.on a ha) hsa.1 hsa.2
        have eb' : EntOn ((n : Int) + 1 + 1) E.1 (arrOn φ b E.1) := entOn_upFilteringOn (h.on b hb') hsb.1 hsb.2
        unfold doJoinOn okJoin
        rw [if_pos (by simp [ea'.1.step, eb'.1.step, ea'.1.mp, eb'.1.mp, ea'.1.valid, eb'.1.valid])]
      rw [he, hjoin]
      exact entC_joinOn (arr a ha E.1 hsa) (arr b hb' E.1 hsb) hcsa

/-- **Las dos hipótesis de máquina de `ForbidOnUnit`, sin hipótesis**: en todo estado final de `runM .on`, las
parejas de vecinos caben en una misma asignación y ningún vivo está prohibido. -/
theorem coh_final (hb : Bounded φ) {kv : NodeId × GPathB} (hkv : kv ∈ runM .on φ) :
    Snd φ (fun _ => True) kv.2 ∧ NoProhib φ kv.2 := by
  have hkv' : kv ∈ stepsM .on φ (stepCount φ - 1).toNat (initM .on φ) := hkv
  have hC := cInv_steps hb (stepCount φ - 1).toNat kv hkv'
  exact ⟨snd_mono hC.snd (fun _ _ => trivial), hC.np⟩

-- ============================================================
-- El cierre sin hipótesis de máquina
-- ============================================================

/-- **El cierre del camino 1, sin hipótesis de máquina.** En toda clase `ClassUP`, sobre todo estado final de la
máquina `:on`: todo conjunto de pines que el review deja válido conserva una solución que los cumple, y el estado
fijado lleva su rama. -/
theorem pinKeepsOn_classUP (hb : Bounded φ) (hC : ClassUP φ) {kv : NodeId × GPathB} (hkv : kv ∈ runM .on φ)
    {R : List NodeId} (hR : ∀ r ∈ R, 1 ≤ r.step ∧ r.step < stepCount φ) (hv : (kv.2.pinOn R).isValid = true) :
    ∃ a, Sat a φ ∧ (∀ r ∈ R, selOfAssign φ a r.step = r) ∧ CT (kv.2.pinOn R) (pidOfAssign φ a) :=
  pinKeepsOn_of_class hb hC hkv (coh_final hb hkv).1 (coh_final hb hkv).2 hR hv

/-- **Horn, sin hipótesis.** -/
theorem pinKeepsOn_horn_free (hb : Bounded φ) (hh : Horn φ) {kv : NodeId × GPathB} (hkv : kv ∈ runM .on φ)
    {R : List NodeId} (hR : ∀ r ∈ R, 1 ≤ r.step ∧ r.step < stepCount φ) (hv : (kv.2.pinOn R).isValid = true) :
    ∃ a, Sat a φ ∧ (∀ r ∈ R, selOfAssign φ a r.step = r) ∧ CT (kv.2.pinOn R) (pidOfAssign φ a) :=
  pinKeepsOn_classUP hb (classUP_horn hh) hkv hR hv

/-- **Dual-Horn, sin hipótesis.** -/
theorem pinKeepsOn_dualHorn (hb : Bounded φ) (hh : DualHorn φ) {kv : NodeId × GPathB} (hkv : kv ∈ runM .on φ)
    {R : List NodeId} (hR : ∀ r ∈ R, 1 ≤ r.step ∧ r.step < stepCount φ) (hv : (kv.2.pinOn R).isValid = true) :
    ∃ a, Sat a φ ∧ (∀ r ∈ R, selOfAssign φ a r.step = r) ∧ CT (kv.2.pinOn R) (pidOfAssign φ a) :=
  pinKeepsOn_classUP hb (classUP_dualHorn hh) hkv hR hv

end GPathB

-- ============================================================
-- Guardas de axiomas
-- ============================================================

/--
info: 'AbsSatBingo.Model.classUP_dualHorn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms classUP_dualHorn

/--
info: 'AbsSatBingo.Model.GPathB.coh_final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.coh_final

/--
info: 'AbsSatBingo.Model.GPathB.pinKeepsOn_classUP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.pinKeepsOn_classUP

/--
info: 'AbsSatBingo.Model.GPathB.pinKeepsOn_horn_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.pinKeepsOn_horn_free

/--
info: 'AbsSatBingo.Model.GPathB.pinKeepsOn_dualHorn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.pinKeepsOn_dualHorn

end AbsSatBingo.Model
