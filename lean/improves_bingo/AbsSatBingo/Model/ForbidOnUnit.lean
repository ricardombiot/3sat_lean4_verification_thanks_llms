-- lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean
import AbsSatBingo.Model.ForbidOnTight
import AbsSatBingo.Model.ForbidOnArr

/-!
# Clases por lenguaje: el review contiene la propagación unitaria (camino 1)

Camino 1 de `docs/plans/pending_explore_path.md`: cerrar `PinKeeps` por **autorreducción** en una clase de fórmulas
por el tipo de cláusula, sin cota de anchura. Aquí «propagación unitaria» es la de la fórmula (`Derives`), **no** el
paso de actualización de la máquina (`upOn`).

* **La lógica** (sin máquina). `Derives φ L l`: la propagación unitaria de `φ` desde los literales `L` deriva `l`.
  `ClassUP φ`: para cualquier conjunto de unitarios `L`, si la propagación no llega a un par contrario, `φ ∧ L` es
  satisfacible. Es (a) + (b) del plan en un solo enunciado. La cumplen **Horn** (`classUP_horn`, modelo mínimo) y
  **2-SAT** satisfacible (`classUP_twoLike`, con las 2-cláusulas como 3-cláusulas con el literal repetido).
* **El lema 0** (`fixedLit_of_derives`, `not_upConflict`). En un estado cerrado cuyas parejas de vecinos caben en una
  misma asignación (`Snd φ (fun _ => True)`) y sin vivos prohibidos, todo literal que la propagación deriva desde lo
  que el estado fija queda fijado (todo vivo del paso de su variable lo pone cierto), y si el estado es válido la
  propagación no llega a un par contrario. El argumento es la ventana: un vivo `x` con `l` falso tiene un vecino `w`
  en el tercer paso de la cláusula; `w` no está prohibido, así que su ventana pone cierto otro literal `l'`; `w` tiene
  un vecino `y` en el paso de la variable de `l'`, y la asignación de la pareja `w–y` lee `l'` en la ventana de `w`
  (cierto) y en `y` (falso, por hipótesis de inducción).
* **Los pines** (`sel_of_pinned`): lo que fija un pin (cualquier paso) es un literal que el estado fija.
* **El cierre** (`pinsSat_of_class`, `pinKeepsOn_of_class`): en una clase `ClassUP`, todo conjunto de pines que el
  review `:on` deja válido conserva una solución que los cumple, y el estado la lleva (`CT`). Hipótesis de máquina:
  `Snd φ (fun _ => True)` y ningún vivo prohibido en el estado final.
* **2-SAT sin hipótesis** (`pinKeepsOn_twoLike`): bajo mayoría las dos hipótesis salen de `LInvS`.

Para Horn queda abierta la hipótesis de máquina (`Snd φ (fun _ => True)` y ningún vivo prohibido en los estados
finales): medida en `julia/improves_bingo/test_3sat/probe_lang_up.jl`.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Utils.Alias
open AbsSatBin.Cnf
open AbsSatBin.GraphMap.CnfMapBin
open AbsSatBin.GraphMap.CnfSelBin

-- ============================================================
-- La propagación unitaria de la fórmula
-- ============================================================

/-- El literal contrario. -/
def litNeg (l : Lit) : Lit := ⟨l.v, !l.pos⟩

/-- Los tres literales de una cláusula (con repeticiones). -/
def lits (c : Clause) : List Lit := [c.l1, c.l2, c.l3]

/-- **La propagación unitaria** de `φ` desde los literales `L`: los de `L`, y el literal `l` de una cláusula cuyos
demás literales (los distintos de `l`) tienen ya derivado su contrario. Una cláusula `(l ∨ l ∨ l)` deriva `l`. -/
inductive Derives (φ : Cnf) (L : Lit → Prop) : Lit → Prop
  | base {l : Lit} : L l → Derives φ L l
  | unit {c : Clause} {l : Lit} : c ∈ φ.clauses → l ∈ lits c →
      (∀ l' ∈ lits c, l' ≠ l → Derives φ L (litNeg l')) → Derives φ L l

/-- La propagación llega a un par contrario (equivale a llegar a la cláusula vacía). -/
def UPConflict (φ : Cnf) (L : Lit → Prop) : Prop := ∃ l, Derives φ L l ∧ Derives φ L (litNeg l)

/-- **La clase por autorreducción**: con cualquier conjunto de unitarios, sin conflicto de la propagación hay
solución que los cumple. Junta (a) «consistencia local ⟹ satisfacible» y (b) «cerrada bajo unitarios». -/
def ClassUP (φ : Cnf) : Prop :=
  ∀ L : Lit → Prop, ¬ UPConflict φ L → ∃ a, Sat a φ ∧ ∀ l, L l → litVal a l = true

/-- **Horn**: cada cláusula tiene a lo sumo un literal positivo (contando las repeticiones como el mismo). -/
def Horn (φ : Cnf) : Prop :=
  ∀ c ∈ φ.clauses, ∀ l ∈ lits c, ∀ l' ∈ lits c, l.pos = true → l'.pos = true → l = l'

theorem litNeg_v (l : Lit) : (litNeg l).v = l.v := rfl

theorem litNeg_litNeg (l : Lit) : litNeg (litNeg l) = l := by
  cases l; simp [litNeg]

theorem litVal_litNeg (a : Assign) (l : Lit) : litVal a (litNeg l) = !litVal a l := by
  cases l with
  | mk v p => cases p <;> simp [litNeg, litVal]

theorem litVal_mk (a : Assign) (v : Nat) (b : Bool) : litVal a ⟨v, b⟩ = true ↔ a v = b := by
  cases b <;> simp [litVal]

theorem mem_lits_of_litAt (c : Clause) {p : Nat} (hp : p < 3) : litAt c p ∈ lits c := by
  match p, hp with
  | 0, _ => simp [lits, litAt]
  | 1, _ => simp [lits, litAt]
  | 2, _ => simp [lits, litAt]

theorem lits_bounded {n : Nat} {c : Clause} (h : Clause.Bounded n c) : ∀ l ∈ lits c, l.v < n := by
  intro l hl
  simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Lo que se deriva nombra una variable de la fórmula, si los unitarios la nombran. -/
theorem derives_bounded {φ : Cnf} (hb : Bounded φ) {L : Lit → Prop} (hL : ∀ l, L l → l.v < φ.nVars) {l : Lit}
    (h : Derives φ L l) : l.v < φ.nVars := by
  induction h with
  | base h => exact hL _ h
  | unit hc hl _ _ => exact lits_bounded (hb _ hc) _ hl

/-- Una variable que la propagación no decide: ni `l` ni su contrario. -/
theorem not_derives_mk {φ : Cnf} {L : Lit → Prop} {l : Lit} (h1 : ¬ Derives φ L l) (h2 : ¬ Derives φ L (litNeg l))
    (b : Bool) : ¬ Derives φ L ⟨l.v, b⟩ := by
  obtain ⟨v, p⟩ := l
  cases p <;> cases b <;> simpa [litNeg] using (by assumption)

-- ============================================================
-- Horn: el modelo mínimo
-- ============================================================

/-- **Horn está en la clase.** La asignación «cierto lo derivado positivo, falso lo demás» satisface `φ ∧ L` si la
propagación no llega a un par contrario. -/
theorem classUP_horn {φ : Cnf} (hh : Horn φ) : ClassUP φ := by
  intro L hn
  classical
  let a : Assign := fun v => decide (Derives φ L ⟨v, true⟩)
  have ha : ∀ v, a v = true ↔ Derives φ L ⟨v, true⟩ := fun v => by simp [a]
  -- lo derivado es cierto
  have tr : ∀ l, Derives φ L l → litVal a l = true := by
    intro l hl
    obtain ⟨v, p⟩ := l
    cases p
    · have : a v = false := by
        cases hav : a v
        · rfl
        · exact absurd ⟨_, hl, by simpa [litNeg] using (ha v).mp hav⟩ hn
      simp [litVal, this]
    · simp [litVal, (ha v).mpr hl]
  -- un literal negativo falso tiene su contrario derivado
  have negF : ∀ l, l.pos = false → litVal a l = false → Derives φ L (litNeg l) := by
    intro l hp hf
    obtain ⟨v, p⟩ := l
    simp only at hp; subst hp
    have : a v = true := by simpa [litVal] using hf
    simpa [litNeg] using (ha v).mp this
  refine ⟨a, fun c hc => Classical.byContradiction fun hsat => ?_, fun l hl => tr l (Derives.base hl)⟩
  simp only [SatClause, not_or, Bool.not_eq_true] at hsat
  obtain ⟨f1, f2, f3⟩ := hsat
  have hf : ∀ l ∈ lits c, litVal a l = false := by
    intro l hl
    simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  by_cases hp : ∃ p ∈ lits c, p.pos = true
  · obtain ⟨p, hpm, hpp⟩ := hp
    have hd : Derives φ L p := Derives.unit hc hpm (fun l' hl' hne => by
      have hneg : l'.pos = false := by
        cases hq : l'.pos
        · rfl
        · exact absurd (hh c hc l' hl' p hpm hq hpp) hne
      exact negF l' hneg (hf l' hl'))
    have := hf p hpm
    rw [tr p hd] at this
    cases this
  · have hp : ∀ l' ∈ lits c, l'.pos = false := fun l' hl' => by
      cases hq : l'.pos
      · rfl
      · exact absurd ⟨l', hl', hq⟩ hp
    have hall : ∀ l' ∈ lits c, Derives φ L (litNeg l') := fun l' hl' =>
      negF l' (hp l' hl') (hf l' hl')
    have h1 : c.l1 ∈ lits c := by simp [lits]
    exact hn ⟨c.l1, Derives.unit hc h1 (fun l' hl' _ => hall l' hl'), hall c.l1 h1⟩

-- ============================================================
-- 2-SAT: la solución corregida por lo derivado
-- ============================================================

/-- **2-SAT satisfacible está en la clase.** Con una solución `b`, la asignación «lo derivado, y `b` donde no se
deriva nada» satisface `φ ∧ L`: una 2-cláusula con un literal falso derivado tiene el otro derivado. -/
theorem classUP_twoLike {φ : Cnf} (h2 : TwoLike φ) (hs : Satisfiable φ) : ClassUP φ := by
  intro L hn
  classical
  obtain ⟨b, hb⟩ := hs
  let a : Assign := fun v =>
    if Derives φ L ⟨v, true⟩ then true else if Derives φ L ⟨v, false⟩ then false else b v
  have tr : ∀ l, Derives φ L l → litVal a l = true := by
    intro l hl
    obtain ⟨v, p⟩ := l
    cases p
    · have hnt : ¬ Derives φ L ⟨v, true⟩ := fun ht => hn ⟨_, hl, by simpa [litNeg] using ht⟩
      simp [litVal, a, hnt, hl]
    · simp [litVal, a, hl]
  have und : ∀ l, ¬ Derives φ L l → ¬ Derives φ L (litNeg l) → a l.v = b l.v := by
    intro l h1 h2'
    simp [a, not_derives_mk h1 h2' true, not_derives_mk h1 h2' false]
  refine ⟨a, fun c hc => ?_, fun l hl => tr l (Derives.base hl)⟩
  have e23 := h2 c hc
  have m1 : c.l1 ∈ lits c := by simp [lits]
  have m2 : c.l2 ∈ lits c := by simp [lits]
  by_cases d1 : Derives φ L c.l1
  · exact Or.inl (tr _ d1)
  by_cases d2 : Derives φ L c.l2
  · exact Or.inr (Or.inl (tr _ d2))
  by_cases n1 : Derives φ L (litNeg c.l1)
  · exact absurd (Derives.unit hc m2 (fun l' hl' hne => by
      simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl
      · exact n1
      · exact absurd rfl hne
      · exact absurd e23.symm hne)) d2
  by_cases n2 : Derives φ L (litNeg c.l2)
  · exact absurd (Derives.unit hc m1 (fun l' hl' hne => by
      simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact n2
      · rw [← e23]; exact n2)) d1
  have u1 := und _ d1 n1
  have u2 := und _ d2 n2
  rcases hb c hc with h | h | h
  · exact Or.inl (by rw [litVal_congr u1]; exact h)
  · exact Or.inr (Or.inl (by rw [litVal_congr u2]; exact h))
  · rw [← e23] at h
    exact Or.inr (Or.inl (by rw [litVal_congr u2]; exact h))

namespace GPathB

open Driver Machine MachineOn

variable {φ : Cnf}

-- ============================================================
-- Lo que un estado fija
-- ============================================================

/-- **`l` fijado en `g`**: todo vivo del paso de la variable de `l` la pone al valor que hace `l` cierto. -/
def FixedLit (g : GPathB) (l : Lit) : Prop :=
  ∀ x ∈ g.alive, x.id.step = varStep l.v → x.id.index = bit l.pos

/-- Ningún vivo con la ventana prohibida. -/
def NoProhib (φ : Cnf) (g : GPathB) : Prop := ∀ x ∈ g.alive, isProhibited φ x = false

/-- En un estado cerrado, todo vivo tiene un vecino vivo en cada paso. -/
theorem nbr_at {g : GPathB} (hcl : ClosedState g) {x : PathNodeId} (hx : x ∈ g.alive) {k : Int} (h0 : 0 ≤ k)
    (hk : k < g.current_step) : ∃ s ∈ g.alive, s.id.step = k ∧ g.Adj x s := by
  obtain ⟨r, hrs, hxr, _⟩ := hcl.pair (y := x) (w := x) ⟨hx, hx, adj_refl _ _ hx⟩ k h0 hk
  exact ⟨r, hxr.2.1, hrs, hxr.2.2⟩

theorem index_of_pid_var {a : Assign} {v : Nat} (hv : v < φ.nVars) {x : PathNodeId}
    (h : pidOfAssign φ a (varStep v) = x) : x.id.index = bit (a v) := by
  have := congrArg PathNodeId.id h
  rw [pid_id, selOfAssign_var φ a v hv] at this
  rw [← this]

theorem getElem?_lt {j : Nat} {c : Clause} (hj : φ.clauses[j]? = some c) : j < φ.clauses.length := by
  by_cases h : j < φ.clauses.length
  · exact h
  · rw [List.getElem?_eq_none (by omega)] at hj; cases hj

/-- Dos ramas con la misma ventana en el tercer paso de una cláusula leen igual sus tres literales. -/
theorem litVal_eq_of_pid {a b : Assign} {j p : Nat} {c : Clause} (hj : φ.clauses[j]? = some c) (hp : p < 3)
    (h : pidOfAssign φ a (clauseStep φ j 2) = pidOfAssign φ b (clauseStep φ j 2)) :
    litVal a (litAt c p) = litVal b (litAt c p) := by
  have hjlt := getElem?_lt hj
  obtain ⟨e0, e1, e2⟩ := sels_of_pid_eq h
  have k1 : clauseStep φ j 2 - 1 = clauseStep φ j 1 := by simp only [clauseStep]; omega
  have k2 : clauseStep φ j 2 - 2 = clauseStep φ j 0 := by simp only [clauseStep]; omega
  have pos1 : 0 < clauseStep φ j 2 := by simp only [clauseStep]; omega
  have pos2 : 1 < clauseStep φ j 2 := by simp only [clauseStep]; omega
  have e1 := e1 pos1
  have e2 := e2 pos2
  rw [k1] at e1; rw [k2] at e2
  have fin : ∀ q, q < 3 → selOfAssign φ a (clauseStep φ j q) = selOfAssign φ b (clauseStep φ j q) →
      litVal a (litAt c q) = litVal b (litAt c q) := by
    intro q hq hs
    rw [selOfAssign_clause φ a j q c hq hjlt hj, selOfAssign_clause φ b j q c hq hjlt hj] at hs
    exact bit_inj (congrArg NodeId.index hs)
  match p, hp with
  | 0, _ => exact fin 0 (by omega) e2
  | 1, _ => exact fin 1 (by omega) e1
  | 2, _ => exact fin 2 (by omega) e0

/-- Una rama cuya ventana del tercer paso de una cláusula no está prohibida pone cierto algún literal. -/
theorem exists_true_of_not_prohibited {a : Assign} {j : Nat} {c : Clause} (hj : φ.clauses[j]? = some c)
    (h : isProhibited φ (pidOfAssign φ a (clauseStep φ j 2)) = false) :
    ∃ p, p < 3 ∧ litVal a (litAt c p) = true := by
  cases h0 : litVal a (litAt c 0)
  · cases h1 : litVal a (litAt c 1)
    · cases h2 : litVal a (litAt c 2)
      · rw [prohibited_of_false hj h0 h1 h2] at h
        cases h
      · exact ⟨2, by omega, h2⟩
    · exact ⟨1, by omega, h1⟩
  · exact ⟨0, by omega, h0⟩

-- ============================================================
-- El lema 0
-- ============================================================

/-- Un literal con la variable en el valor contrario es falso. -/
theorem litVal_false_of_bit_ne {a : Assign} {l : Lit} (h : ¬ bit (a l.v) = bit l.pos) : litVal a l = false := by
  obtain ⟨v, p⟩ := l
  cases p <;> cases hv : a v <;> simp_all [litVal, bit]

theorem litVal_false_of_eq_not {a : Assign} {l : Lit} (h : a l.v = !l.pos) : litVal a l = false := by
  obtain ⟨v, p⟩ := l
  cases p <;> simp_all [litVal]

/-- **El lema 0: el review contiene la propagación unitaria.** En un estado cerrado, con las parejas de vecinos en
ramas de asignaciones y sin vivos prohibidos, todo literal que la propagación deriva desde literales fijados queda
fijado. -/
theorem fixedLit_of_derives (hb : Bounded φ) {g : GPathB} (hcs : g.current_step = stepCount φ)
    (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g) (hnp : NoProhib φ g)
    {L : Lit → Prop} (hL : ∀ l, L l → FixedLit g l) {l : Lit} (hd : Derives φ L l) : FixedLit g l := by
  induction hd with
  | base h => exact hL _ h
  | @unit c l hc hl _ ih =>
    intro x hx hxs
    have hlv : l.v < φ.nVars := lits_bounded (hb c hc) l hl
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    have hjlt := getElem?_lt hj
    -- el vecino de `x` en el tercer paso de la cláusula
    obtain ⟨w, hw, hws, hxw⟩ := nbr_at hcl hx (k := clauseStep φ j 2) (by simp only [clauseStep]; omega)
      (by rw [hcs]; simp only [clauseStep, stepCount]; omega)
    obtain ⟨a, -, hax, haw⟩ := hcoh x w hxw
    rw [hxs] at hax
    rw [hws] at haw
    have hlf : litVal a l = false := litVal_false_of_bit_ne (by rw [← index_of_pid_var hlv hax]; exact hne)
    -- la ventana de `w` no está prohibida: pone cierto otro literal `l'`
    obtain ⟨p, hp, hpt⟩ := exists_true_of_not_prohibited hj (by rw [haw]; exact hnp w hw)
    have hpm := mem_lits_of_litAt c hp
    have hne' : litAt c p ≠ l := fun e => by rw [e, hlf] at hpt; cases hpt
    have hfix := ih (litAt c p) hpm hne'
    have hv' : (litAt c p).v < φ.nVars := lits_bounded (hb c hc) _ hpm
    -- el vecino de `w` en el paso de la variable de `l'`, que la pone falsa
    obtain ⟨y, hy, hys, hwy⟩ := nbr_at hcl hw (k := varStep (litAt c p).v) (by simp only [varStep]; omega)
      (by rw [hcs]; simp only [varStep, stepCount]; omega)
    obtain ⟨a', -, ha'w, ha'y⟩ := hcoh w y hwy
    rw [hws] at ha'w
    rw [hys] at ha'y
    have e := litVal_eq_of_pid hj hp (ha'w.trans haw.symm)
    have hyf := hfix y hy (by rw [hys, litNeg_v])
    rw [index_of_pid_var hv' ha'y] at hyf
    have hf' : litVal a' (litAt c p) = false := litVal_false_of_eq_not (bit_inj hyf)
    rw [e, hpt] at hf'
    cases hf'

/-- **Lema 0, la cláusula vacía**: en un estado válido (con las mismas hipótesis), la propagación desde literales
fijados no llega a un par contrario. -/
theorem not_upConflict (hb : Bounded φ) {g : GPathB} (hcs : g.current_step = stepCount φ)
    (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g) (hnp : NoProhib φ g) (hv : g.isValid = true)
    {L : Lit → Prop} (hL : ∀ l, L l → FixedLit g l) (hLb : ∀ l, L l → l.v < φ.nVars) : ¬ UPConflict φ L := by
  rintro ⟨l, h1, h2⟩
  have f1 := fixedLit_of_derives hb hcs hcoh hcl hnp hL h1
  have f2 := fixedLit_of_derives hb hcs hcoh hcl hnp hL h2
  have hlv := derives_bounded hb hLb h1
  obtain ⟨x, hx, hxs⟩ := exists_alive_at hv (k := varStep l.v) (by simp only [varStep]; omega)
    (by rw [hcs]; simp only [varStep, stepCount]; omega)
  have e1 := f1 x hx hxs
  have e2 := f2 x hx (by rw [hxs, litNeg_v])
  rw [e1] at e2
  have := bit_inj e2
  cases hp : l.pos <;> simp [litNeg, hp] at this

-- ============================================================
-- Lo que fija un pin
-- ============================================================

/-- La variable de la que depende la selección del paso `k`. -/
def stepVar (φ : Cnf) (k : Int) : Nat :=
  if k < midFusion φ then varOfStep k
  else match clauseOf φ k with
    | some (c, p) => (litAt c p).v
    | none => 0

/-- En los pasos de fusión (y por debajo de la raíz) la selección no depende de la asignación. -/
theorem sel_fusion {k : Int} (h : k ≤ 0 ∨ k = midFusion φ ∨ fusionTop φ ≤ k) (a : Assign) :
    selOfAssign φ a k = ⟨k, 0⟩ := by
  have hmt : midFusion φ < fusionTop φ := by simp only [midFusion, fusionTop]; omega
  have hm0 : 0 < midFusion φ := by simp only [midFusion]; omega
  rcases h with h | h | h
  · simp only [selOfAssign, if_pos h]
  · simp only [selOfAssign, if_neg (show ¬ k ≤ 0 by omega), if_neg (show ¬ k < midFusion φ by omega), if_pos h]
  · simp only [selOfAssign, if_neg (show ¬ k ≤ 0 by omega), if_neg (show ¬ k < midFusion φ by omega),
      if_neg (show ¬ k = midFusion φ by omega), if_pos h]

theorem sel_const {k : Int} (h : k ≤ 0 ∨ k = midFusion φ ∨ fusionTop φ ≤ k) (a b : Assign) :
    selOfAssign φ a k = selOfAssign φ b k := by
  rw [sel_fusion h, sel_fusion h]

theorem sel_low {k : Int} (h0 : 0 < k) (hlt : k < midFusion φ) (a : Assign) :
    selOfAssign φ a k = if k % 2 = 1 then ⟨k, bit (a (varOfStep k))⟩ else ⟨k, bit (!(a (varOfStep k)))⟩ := by
  simp only [selOfAssign, if_neg (show ¬ k ≤ 0 by omega), if_pos hlt]

theorem sel_mid {k : Int} (h0 : 0 < k) (hlt : ¬ k < midFusion φ) (hm : k ≠ midFusion φ) (ht : k < fusionTop φ)
    {c : Clause} {p : Nat} (hc : clauseOf φ k = some (c, p)) (a : Assign) :
    selOfAssign φ a k = ⟨k, bit (litVal a (litAt c p))⟩ := by
  simp only [selOfAssign, if_neg (show ¬ k ≤ 0 by omega), if_neg hlt, if_neg hm,
    if_neg (show ¬ fusionTop φ ≤ k by omega), hc]

/-- En un paso con elección, dos asignaciones eligen igual si y solo si coinciden en la variable del paso. -/
theorem sel_eq_iff {k : Int} (h0 : 0 < k) (hm : k ≠ midFusion φ) (ht : k < fusionTop φ) (a b : Assign) :
    selOfAssign φ a k = selOfAssign φ b k ↔ a (stepVar φ k) = b (stepVar φ k) := by
  by_cases hlt : k < midFusion φ
  · have e : stepVar φ k = varOfStep k := by simp [stepVar, hlt]
    rw [e, sel_low h0 hlt, sel_low h0 hlt]
    split
    · exact ⟨fun h => bit_inj (congrArg NodeId.index h), fun h => by rw [h]⟩
    · refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have := bit_inj (congrArg NodeId.index h)
      simpa using this
  · obtain ⟨c, p, _, hc⟩ := clauseOf_isSome φ k (by omega) ht
    have e : stepVar φ k = (litAt c p).v := by simp [stepVar, hlt, hc]
    rw [e, sel_mid h0 hlt hm ht hc, sel_mid h0 hlt hm ht hc]
    refine ⟨fun h => ?_, fun h => by rw [litVal_congr h]⟩
    have := bit_inj (congrArg NodeId.index h)
    unfold litVal at this
    split at this <;> simpa using this

theorem stepVar_lt (hb : Bounded φ) {k : Int} (h0 : 0 < k) (hm : k ≠ midFusion φ) (ht : k < fusionTop φ) :
    stepVar φ k < φ.nVars := by
  by_cases hlt : k < midFusion φ
  · simp only [stepVar, hlt, if_true, varOfStep]
    simp only [midFusion] at hlt
    omega
  · obtain ⟨c, p, hp, hc⟩ := clauseOf_isSome φ k (by omega) ht
    simp only [stepVar, hlt, if_false, hc]
    exact lits_bounded (hb c (mem_of_clauseOf φ k c p hc)) _ (mem_lits_of_litAt c hp)

/-- **Lo que fija un pin es un literal fijado.** Si todo vivo del paso de `r` es `r`, una asignación que pone ciertos
todos los literales fijados del estado elige `r` en su paso. -/
theorem sel_of_pinned (hb : Bounded φ) {g : GPathB} (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g)
    (hv : g.isValid = true) {r : NodeId} (hr1 : 0 ≤ r.step) (hr2 : r.step < g.current_step)
    (hpin : ∀ s ∈ g.alive, s.id.step = r.step → s.id = r) {a : Assign}
    (ha : ∀ l, FixedLit g l → l.v < φ.nVars → litVal a l = true) : selOfAssign φ a r.step = r := by
  obtain ⟨s, hs, hss⟩ := exists_alive_at hv (k := r.step) (by omega) hr2
  obtain ⟨a0, -, h0, -⟩ := hcoh s s (adj_refl _ _ hs)
  rw [hss] at h0
  have hsel0 : selOfAssign φ a0 r.step = r := by rw [← pid_id, h0]; exact hpin s hs hss
  by_cases hk : r.step ≤ 0 ∨ r.step = midFusion φ ∨ fusionTop φ ≤ r.step
  · rw [sel_const hk a a0]; exact hsel0
  · simp only [not_or, Int.not_le] at hk
    obtain ⟨hk0, hkm, hkt⟩ := hk
    have hu := stepVar_lt hb hk0 hkm hkt
    have hfix : FixedLit g ⟨stepVar φ r.step, a0 (stepVar φ r.step)⟩ := by
      intro x hx hxs
      obtain ⟨s', hs', hs's, hxs'⟩ := nbr_at hcl hx (k := r.step) (by omega) hr2
      obtain ⟨a1, -, h1x, h1s⟩ := hcoh x s' hxs'
      rw [hs's] at h1s
      have hsel1 : selOfAssign φ a1 r.step = r := by rw [← pid_id, h1s]; exact hpin s' hs' hs's
      have hu1 := (sel_eq_iff hk0 hkm hkt a1 a0).mp (hsel1.trans hsel0.symm)
      rw [hxs] at h1x
      show x.id.index = bit (a0 (stepVar φ r.step))
      rw [index_of_pid_var hu h1x, hu1]
    have := (litVal_mk a _ _).mp (ha _ hfix hu)
    rw [(sel_eq_iff hk0 hkm hkt a a0).mpr this]
    exact hsel0

-- ============================================================
-- El cierre: en la clase, todo pin válido conserva una solución
-- ============================================================

/-- **En una clase `ClassUP`, un estado válido con pines conserva una solución que los cumple** (con las hipótesis
del lema 0). -/
theorem pinsSat_of_class (hb : Bounded φ) (hC : ClassUP φ) {g : GPathB} (hcs : g.current_step = stepCount φ)
    (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g) (hnp : NoProhib φ g) (hv : g.isValid = true)
    {R : List NodeId} (hR : ∀ r ∈ R, 1 ≤ r.step ∧ r.step < g.current_step)
    (hpin : ∀ r ∈ R, ∀ s ∈ g.alive, s.id.step = r.step → s.id = r) :
    ∃ a, Sat a φ ∧ ∀ r ∈ R, selOfAssign φ a r.step = r := by
  obtain ⟨a, hsat, hL⟩ := hC (fun l => FixedLit g l ∧ l.v < φ.nVars)
    (not_upConflict hb hcs hcoh hcl hnp hv (fun _ h => h.1) (fun _ h => h.2))
  exact ⟨a, hsat, fun r hr => sel_of_pinned hb hcoh hcl hv (by have := (hR r hr).1; omega) (hR r hr).2 (hpin r hr)
    (fun l h1 h2 => hL l ⟨h1, h2⟩)⟩


/-- Lo que se sabe sin hipótesis de un estado final de la máquina `:on`: la contabilidad, el paso, y que lleva la
rama de toda solución. -/
theorem final_facts (hb : Bounded φ) {kv : NodeId × GPathB} (hkv : kv ∈ runM .on φ) :
    SInvB kv.2 ∧ kv.2.current_step = stepCount φ ∧ (∀ a, Sat a φ → CT kv.2 (pidOfAssign φ a)) := by
  have hpos := stepCount_pos φ
  have hn : (((stepCount φ - 1).toNat : Nat) : Int) + 1 = stepCount φ := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  have hl := lInvBase_steps φ (stepCount φ - 1).toNat
  have hc := compLine_base hb (stepCount φ - 1).toNat
  have hkv' : kv ∈ stepsM .on φ (stepCount φ - 1).toNat (initM .on φ) := hkv
  have hst : kv.2.current_step = stepCount φ := by rw [← hn]; exact (hl.on kv hkv').1.step
  refine ⟨hl.inv kv hkv', hst, fun a ha => hc kv hkv' a ⟨validUpTo_of_sat ha _, ?_⟩⟩
  have hk := hl.keys kv hkv'
  have htop : (((stepCount φ - 1).toNat : Nat) : Int) + 1 - 1 = fusionTop φ := by
    rw [hn]; simp only [stepCount, fusionTop]; omega
  rw [htop] at hk ⊢
  rw [mapNodes_fusion φ _ (Or.inr (Or.inr ⟨Int.le_refl _, by simp only [fusionTop, stepCount]; omega⟩))] at hk
  rw [List.mem_singleton.mp hk, sel_fusion (Or.inr (Or.inr (Int.le_refl _)))]

/-- **El cierre del camino 1 (`PinKeeps` para el pin `:on`).** En una clase `ClassUP`, sobre un estado final de la
máquina `:on` cuyas parejas de vecinos están en ramas de asignaciones y sin vivos prohibidos: todo conjunto de pines
que el review deja válido conserva una solución que los cumple, y el estado fijado lleva su rama. -/
theorem pinKeepsOn_of_class (hb : Bounded φ) (hC : ClassUP φ) {kv : NodeId × GPathB} (hkv : kv ∈ runM .on φ)
    (hcoh : Snd φ (fun _ => True) kv.2) (hnp : NoProhib φ kv.2) {R : List NodeId}
    (hR : ∀ r ∈ R, 1 ≤ r.step ∧ r.step < stepCount φ) (hv : (kv.2.pinOn R).isValid = true) :
    ∃ a, Sat a φ ∧ (∀ r ∈ R, selOfAssign φ a r.step = r) ∧ CT (kv.2.pinOn R) (pidOfAssign φ a) := by
  obtain ⟨hi, hcs, hcomp⟩ := final_facts hb hkv
  have hsub := sub_pinOn kv.2 R
  have hcs' : (kv.2.pinOn R).current_step = stepCount φ := by rw [step_pinOn]; exact hcs
  have hcl := closedState_pinOn hi hv (by rw [hcs]; simp only [stepCount]; omega)
  obtain ⟨a, hsat, hsel⟩ := pinsSat_of_class hb hC hcs' (fun x w h => hcoh x w (hsub.adj _ _ h)) hcl
    (fun x hx => hnp x (hsub.alive x hx)) hv (fun r hr => by rw [hcs']; exact hR r hr) (pinned_pinOn hi.docs hv)
  exact ⟨a, hsat, hsel, ct_pinOn (hcomp a hsat) R (fun r hr _ _ => by rw [pid_id]; exact hsel r hr)⟩

/-- **Horn**: el cierre, con la hipótesis de máquina sobre los estados finales. -/
theorem pinKeepsOn_horn (hb : Bounded φ) (hh : Horn φ) {kv : NodeId × GPathB} (hkv : kv ∈ runM .on φ)
    (hcoh : Snd φ (fun _ => True) kv.2) (hnp : NoProhib φ kv.2) {R : List NodeId}
    (hR : ∀ r ∈ R, 1 ≤ r.step ∧ r.step < stepCount φ) (hv : (kv.2.pinOn R).isValid = true) :
    ∃ a, Sat a φ ∧ (∀ r ∈ R, selOfAssign φ a r.step = r) ∧ CT (kv.2.pinOn R) (pidOfAssign φ a) :=
  pinKeepsOn_of_class hb (classUP_horn hh) hkv hcoh hnp hR hv

/-- **2-SAT sin hipótesis**: bajo mayoría (`LInvS`), los estados finales tienen sus parejas en ramas de soluciones,
que da las dos hipótesis de máquina. Todo conjunto de pines que el review `:on` deja válido conserva una solución. -/
theorem pinKeepsOn_twoLike (hb : Bounded φ) (h2 : TwoLike φ) (hs : Satisfiable φ) {kv : NodeId × GPathB}
    (hkv : kv ∈ runM .on φ) {R : List NodeId} (hR : ∀ r ∈ R, 1 ≤ r.step ∧ r.step < stepCount φ)
    (hv : (kv.2.pinOn R).isValid = true) :
    ∃ a, Sat a φ ∧ (∀ r ∈ R, selOfAssign φ a r.step = r) ∧ CT (kv.2.pinOn R) (pidOfAssign φ a) := by
  have hl := lInvS_steps hb (stepCount φ - 1).toNat (fun T _ => majClosed_twoLike h2 T)
  have hkv' : kv ∈ stepsM .on φ (stepCount φ - 1).toNat (initM .on φ) := hkv
  have hsnd := hl.snd kv hkv'
  refine pinKeepsOn_of_class hb (classUP_twoLike h2 hs) hkv (snd_mono hsnd (fun _ _ => trivial)) ?_ hR hv
  intro x hx
  obtain ⟨a, ha, hax, -⟩ := hsnd x x (adj_refl _ _ hx)
  have hlt := alive_below (hl.inv kv hkv').docs (hl.inv kv hkv').below hx
  rw [(hl.on kv hkv').1.step] at hlt
  rw [← hax]
  exact ha.1 _ hlt

end GPathB

-- ============================================================
-- Guardas de axiomas
-- ============================================================

/-- info: 'AbsSatBingo.Model.classUP_horn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classUP_horn

/-- info: 'AbsSatBingo.Model.classUP_twoLike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classUP_twoLike

/-- info: 'AbsSatBingo.Model.GPathB.not_upConflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GPathB.not_upConflict

/--
info: 'AbsSatBingo.Model.GPathB.pinKeepsOn_of_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.pinKeepsOn_of_class

/--
info: 'AbsSatBingo.Model.GPathB.pinKeepsOn_twoLike' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.pinKeepsOn_twoLike

end AbsSatBingo.Model
