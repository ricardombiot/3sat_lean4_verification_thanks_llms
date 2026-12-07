-- lean/improves_bingo/AbsSatBingo/Model/ResWidth.lean
import AbsSatBingo.Model.ForbidOnUnit
import AbsSatBingo.Model.FreuderTD

/-!
# Resolución de anchura `w` (camino 2 de `docs/plans/pending_explore_path.md`)

La generalización de la propagación unitaria (`Derives`, `ClassUP`) a la resolución de anchura acotada
(Atserias–Dalmau). Solo la parte de la fórmula: sin máquina.

* **`ResW φ w L C`**: `C` se deriva de `φ ∧ L` por resolución, guardando solo cláusulas de `≤ w` variables. Los
  axiomas (cláusulas de `φ`, de hasta 3 variables) y los unitarios de `L` se usan siempre; hay debilitamiento.
* **`ClassRes φ w`**: con cualquier conjunto de unitarios, sin refutación de anchura `w` hay solución que los cumple.
* **`classRes_of_classUP`**: `ClassUP φ ⇒ ClassRes φ w` para `w ≥ 2` (con la convención de los axiomas, `w = 2` ya
  contiene la propagación unitaria: un paso unitario quita literales de una cláusula de tres).
* **`classRes_of_tdec`**: anchura de árbol ≤ 2 (`TDec`) ⇒ `ClassRes φ 3`, **sin acolchado**. La mitad fácil de
  Atserias–Dalmau por Freuder: se añaden a `φ` las cláusulas derivadas cuyas variables caben en una bolsa; la
  descomposición sigue valiendo, y sin refutación esa fórmula tiene la consistencia 3 **en cada bolsa**, que es lo
  único que pide el orden de anchura 2 (`tdRank`). La búsqueda sin retroceso da la solución.
* **`ResBag φ bags L`**, **`classResBag_of_tdec`**: esa prueba solo usa **resolución de bolsa** (toda cláusula que se
  guarda cabe en una bolsa de la descomposición): la clase vale ya con esa resolución, más débil que `ResW φ 3`
  (`resW_of_resBag`), y `classRes_of_tdec` es su corolario.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Cnf

variable {φ : Cnf}

/-- Una cláusula ancha: una lista de literales (con repeticiones). -/
abbrev WCl := List Lit

/-- `C` nombra a lo sumo `w` variables. -/
def WidthLe (w : Nat) (C : WCl) : Prop := ∃ V : List Nat, V.length ≤ w ∧ ∀ l ∈ C, l.v ∈ V

/-- La resolvente de `C₁` y `C₂` sobre `l`: `C₁` sin `l` y `C₂` sin su contrario. -/
def resolvent (l : Lit) (C₁ C₂ : WCl) : WCl := C₁.filter (· != l) ++ C₂.filter (· != litNeg l)

/-- **Resolución de anchura `w`** desde `φ ∧ L`. -/
inductive ResW (φ : Cnf) (w : Nat) (L : Lit → Prop) : WCl → Prop
  | ax {c : Clause} : c ∈ φ.clauses → ResW φ w L (lits c)
  | unit {l : Lit} : L l → ResW φ w L [l]
  | res {l : Lit} {C₁ C₂ : WCl} : ResW φ w L C₁ → ResW φ w L C₂ → WidthLe w (resolvent l C₁ C₂) →
      ResW φ w L (resolvent l C₁ C₂)
  | weak {C C' : WCl} : ResW φ w L C → (∀ m ∈ C, m ∈ C') → WidthLe w C' → ResW φ w L C'

/-- Refutación de anchura `w`: se deriva la cláusula vacía. -/
def ResRef (φ : Cnf) (w : Nat) (L : Lit → Prop) : Prop := ResW φ w L []

/-- **La clase por resolución de anchura `w`**: con cualquier conjunto de unitarios, sin refutación de anchura `w`
hay solución que los cumple. -/
def ClassRes (φ : Cnf) (w : Nat) : Prop :=
  ∀ L : Lit → Prop, ¬ ResRef φ w L → ∃ a, Sat a φ ∧ ∀ l, L l → litVal a l = true

theorem mem_resolvent {l m : Lit} {C₁ C₂ : WCl} :
    m ∈ resolvent l C₁ C₂ ↔ (m ∈ C₁ ∧ m ≠ l) ∨ (m ∈ C₂ ∧ m ≠ litNeg l) := by
  simp [resolvent]

theorem widthLe_of_length {w : Nat} {C : WCl} (h : C.length ≤ w) : WidthLe w C :=
  ⟨C.map Lit.v, by simpa using h, fun _ hl => List.mem_map_of_mem hl⟩

theorem widthLe_mono {w w' : Nat} (hw : w ≤ w') {C : WCl} (h : WidthLe w C) : WidthLe w' C := by
  obtain ⟨V, hV, hC⟩ := h
  exact ⟨V, by omega, hC⟩

-- ============================================================
-- Corrección y monotonía
-- ============================================================

/-- **Corrección**: toda cláusula derivada la cumple toda solución de `φ` que cumple `L`. -/
theorem resW_sound {w : Nat} {L : Lit → Prop} {a : Assign} (ha : Sat a φ) (hL : ∀ l, L l → litVal a l = true)
    {C : WCl} (h : ResW φ w L C) : ∃ m ∈ C, litVal a m = true := by
  induction h with
  | ax hc =>
    rcases ha _ hc with h | h | h
    · exact ⟨_, by simp [lits], h⟩
    · exact ⟨_, by simp [lits], h⟩
    · exact ⟨_, by simp [lits], h⟩
  | unit hl => exact ⟨_, List.mem_singleton_self _, hL _ hl⟩
  | @res l C₁ C₂ _ _ _ ih₁ ih₂ =>
    obtain ⟨m₁, h₁, t₁⟩ := ih₁
    by_cases e : m₁ = l
    · subst e
      obtain ⟨m₂, h₂, t₂⟩ := ih₂
      refine ⟨m₂, mem_resolvent.mpr (Or.inr ⟨h₂, fun e => ?_⟩), t₂⟩
      rw [e, litVal_litNeg, t₁] at t₂
      cases t₂
    · exact ⟨m₁, mem_resolvent.mpr (Or.inl ⟨h₁, e⟩), t₁⟩
  | weak _ hs _ ih =>
    obtain ⟨m, hm, t⟩ := ih
    exact ⟨m, hs m hm, t⟩

/-- Una fórmula con solución que cumple `L` no se refuta. -/
theorem not_resRef_of_sat {w : Nat} {L : Lit → Prop} {a : Assign} (ha : Sat a φ)
    (hL : ∀ l, L l → litVal a l = true) : ¬ ResRef φ w L := fun h => by
  obtain ⟨m, hm, _⟩ := resW_sound ha hL h
  cases hm

theorem resW_mono {w w' : Nat} (hw : w ≤ w') {L : Lit → Prop} {C : WCl} (h : ResW φ w L C) : ResW φ w' L C := by
  induction h with
  | ax hc => exact ResW.ax hc
  | unit hl => exact ResW.unit hl
  | res _ _ hW ih₁ ih₂ => exact ResW.res ih₁ ih₂ (widthLe_mono hw hW)
  | weak _ hs hW ih => exact ResW.weak ih hs (widthLe_mono hw hW)

/-- La clase crece con la anchura. -/
theorem classRes_mono {w w' : Nat} (hw : w ≤ w') (h : ClassRes φ w) : ClassRes φ w' :=
  fun L hn => h L (fun hr => hn (resW_mono hw hr))

-- ============================================================
-- La propagación unitaria es resolución de anchura 2
-- ============================================================

/-- Quitar de `C` (de a lo sumo `w + 1` literales) todos los literales distintos de `l`, resolviendo con sus
contrarios unitarios. Cada resolvente pierde un literal, así que cabe en anchura `w`. -/
theorem strip {w : Nat} {L : Lit → Prop} {l : Lit} (hw : 1 ≤ w) :
    ∀ (n : Nat) (C : WCl), C.length ≤ n → n ≤ w + 1 → ResW φ w L C → l ∈ C →
      (∀ m ∈ C, m ≠ l → ResW φ w L [litNeg m]) → ResW φ w L [l]
  | 0, C, hn, _, _, hl, _ => by
    have : C = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases hl
  | n + 1, C, hn, hnw, hC, hl, hneg => by
    by_cases hall : ∀ m ∈ C, m = l
    · exact ResW.weak hC (fun m hm => by rw [hall m hm]; exact List.mem_singleton_self _)
        (widthLe_of_length (by simp; omega))
    · obtain ⟨m, hm, hne⟩ : ∃ m ∈ C, m ≠ l :=
        Classical.byContradiction fun h => hall fun m hm => Classical.byContradiction fun e => h ⟨m, hm, e⟩
      have hres : resolvent m C [litNeg m] = C.filter (· != m) := by simp [resolvent]
      have hlt : (C.filter (· != m)).length < C.length := filter_len_lt hm (by simp)
      have hC' : ResW φ w L (C.filter (· != m)) := by
        rw [← hres]
        exact ResW.res hC (hneg m hm hne) (by rw [hres]; exact widthLe_of_length (by omega))
      exact strip hw n _ (by omega) (by omega) hC' (List.mem_filter.mpr ⟨hl, by simpa using hne.symm⟩)
        (fun m' hm' hne' => hneg m' (List.mem_filter.mp hm').1 hne')

/-- Todo literal que la propagación unitaria deriva es una cláusula unitaria de anchura `w ≥ 2`. -/
theorem derives_resW {w : Nat} (hw : 2 ≤ w) {L : Lit → Prop} {l : Lit} (h : Derives φ L l) :
    ResW φ w L [l] := by
  induction h with
  | base h => exact ResW.unit h
  | unit hc hl _ ih => exact strip (by omega) 3 _ (by simp [lits]) (by omega) (ResW.ax hc) hl ih

/-- Un conflicto de la propagación es una refutación de anchura `w ≥ 2`. -/
theorem resRef_of_upConflict {w : Nat} (hw : 2 ≤ w) {L : Lit → Prop} (h : UPConflict φ L) : ResRef φ w L := by
  obtain ⟨l, h1, h2⟩ := h
  have e : resolvent l [l] [litNeg l] = [] := by simp [resolvent]
  unfold ResRef
  rw [← e]
  exact ResW.res (derives_resW hw h1) (derives_resW hw h2) (by rw [e]; exact widthLe_of_length (by simp))

/-- **`ClassUP` está dentro de `ClassRes φ w`** para `w ≥ 2`. -/
theorem classRes_of_classUP {w : Nat} (hw : 2 ≤ w) (hC : ClassUP φ) : ClassRes φ w :=
  fun L hn => hC L (fun hc => hn (resRef_of_upConflict hw hc))


-- ============================================================
-- Anchura de árbol ≤ 2 ⟹ ClassRes φ 3
-- ============================================================

/-- Los seis literales de las variables de una bolsa. -/
def bagLits (t : Nat × Nat × Nat) : List Lit :=
  [⟨t.1, true⟩, ⟨t.1, false⟩, ⟨t.2.1, true⟩, ⟨t.2.1, false⟩, ⟨t.2.2, true⟩, ⟨t.2.2, false⟩]

theorem mem_bagLits {t : Nat × Nat × Nat} {l : Lit} : l ∈ bagLits t ↔ BIn l.v t := by
  obtain ⟨v, p⟩ := l
  constructor
  · intro h
    simp only [bagLits, List.mem_cons, Lit.mk.injEq, List.not_mem_nil, or_false] at h
    simp only [BIn]
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · intro h
    simp only [BIn] at h
    rcases h with rfl | rfl | rfl <;> cases p <;> simp [bagLits]

/-- Las cláusulas de tres literales sobre las variables de una bolsa. -/
def bagCls (t : Nat × Nat × Nat) : List Clause :=
  (bagLits t).flatMap fun a => (bagLits t).flatMap fun b => (bagLits t).map fun d => ⟨a, b, d⟩

theorem mem_bagCls {t : Nat × Nat × Nat} {c : Clause} : c ∈ bagCls t ↔ ∀ l ∈ lits c, BIn l.v t := by
  obtain ⟨a, b, d⟩ := c
  simp only [bagCls, List.mem_flatMap, List.mem_map, Clause.mk.injEq, lits, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨a', ha, b', hb, d', hd, rfl, rfl, rfl⟩
    exact ⟨mem_bagLits.mp ha, mem_bagLits.mp hb, mem_bagLits.mp hd⟩
  · rintro ⟨ha, hb, hd⟩
    exact ⟨a, mem_bagLits.mpr ha, b, mem_bagLits.mpr hb, d, mem_bagLits.mpr hd, rfl, rfl, rfl⟩

theorem clVar_iff {c : Clause} {z : Nat} : ClVar c z ↔ ∃ l ∈ lits c, l.v = z := by
  simp only [ClVar, lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (h | h | h) <;> simp [h]
  · rintro (h | h | h) <;> simp [h]

/-- `C` cabe en una bolsa (o es la vacía). -/
def InBag (bags : List (Nat × Nat × Nat)) (C : WCl) : Prop :=
  C = [] ∨ ∃ t ∈ bags, ∀ m ∈ C, BIn m.v t

/-- **Resolución de bolsa** desde `φ ∧ L`: toda cláusula que se guarda tiene sus variables en una bolsa de `bags`.
Es lo único que usa la prueba de `classRes_of_tdec` (Davis–Putnam en el orden de la descomposición). -/
inductive ResBag (φ : Cnf) (bags : List (Nat × Nat × Nat)) (L : Lit → Prop) : WCl → Prop
  | ax {c : Clause} : c ∈ φ.clauses → ResBag φ bags L (lits c)
  | unit {l : Lit} : L l → ResBag φ bags L [l]
  | res {l : Lit} {C₁ C₂ : WCl} : ResBag φ bags L C₁ → ResBag φ bags L C₂ → InBag bags (resolvent l C₁ C₂) →
      ResBag φ bags L (resolvent l C₁ C₂)
  | weak {C C' : WCl} : ResBag φ bags L C → (∀ m ∈ C, m ∈ C') → InBag bags C' → ResBag φ bags L C'

/-- **La clase de la resolución de bolsa.** -/
def ClassResBag (φ : Cnf) (bags : List (Nat × Nat × Nat)) : Prop :=
  ∀ L : Lit → Prop, ¬ ResBag φ bags L [] → ∃ a, Sat a φ ∧ ∀ l, L l → litVal a l = true

theorem widthLe_of_inBag {bags : List (Nat × Nat × Nat)} {C : WCl} (h : InBag bags C) : WidthLe 3 C := by
  rcases h with rfl | ⟨t, -, ht⟩
  · exact widthLe_of_length (by simp)
  · exact ⟨[t.1, t.2.1, t.2.2], by simp, fun m hm => by
      rcases ht m hm with e | e | e <;> simp [e]⟩

/-- La resolución de bolsa es resolución de anchura 3. -/
theorem resW_of_resBag {bags : List (Nat × Nat × Nat)} {L : Lit → Prop} {C : WCl} (h : ResBag φ bags L C) :
    ResW φ 3 L C := by
  induction h with
  | ax hc => exact ResW.ax hc
  | unit hl => exact ResW.unit hl
  | res _ _ hw ih₁ ih₂ => exact ResW.res ih₁ ih₂ (widthLe_of_inBag hw)
  | weak _ hs hw ih => exact ResW.weak ih hs (widthLe_of_inBag hw)

/-- **Lo que pide la prueba por bolsas a un sistema de derivación** `Der` (con unitarios `L`): resolver dos cláusulas
derivadas o axiomas y debilitar la resolvente a una cláusula de **≤ 2 variables** de una bolsa; los unitarios, como
cláusula de bolsa; y dos unitarios contrarios dan la vacía. La resolución de bolsa lo cumple (`bagDer_resBag`), y
también una resolución de anchura 2 que resuelve axiomas entre sí (`ForbidOnRes.lean`). -/
structure BagDer (φ : Cnf) (bags : List (Nat × Nat × Nat)) (L : Lit → Prop) (Der : WCl → Prop) : Prop where
  step : ∀ {C₀ C₁ C' : WCl} {x : Lit}, (Der C₀ ∨ ∃ c ∈ φ.clauses, C₀ = lits c) →
    (Der C₁ ∨ ∃ c ∈ φ.clauses, C₁ = lits c) → (∀ m ∈ resolvent x C₀ C₁, m ∈ C') → WidthLe 2 C' →
    InBag bags C' → Der C'
  unit : ∀ {l : Lit}, L l → InBag bags [l, l, l] → Der [l, l, l]
  clash : ∀ {l : Lit}, L l → L (litNeg l) → Der []

theorem inBag_sub {bags : List (Nat × Nat × Nat)} {C C' : WCl} (hs : ∀ m ∈ C, m ∈ C') (h : InBag bags C') :
    InBag bags C := by
  rcases h with rfl | ⟨t, ht, h⟩
  · exact Or.inl (List.eq_nil_iff_forall_not_mem.mpr fun m hm => by simpa using hs m hm)
  · exact Or.inr ⟨t, ht, fun m hm => h m (hs m hm)⟩

/-- La resolución de bolsa cumple lo que pide la prueba por bolsas. -/
theorem bagDer_resBag (bags : List (Nat × Nat × Nat)) (L : Lit → Prop) : BagDer φ bags L (ResBag φ bags L) where
  step h₀ h₁ hs _ hb := by
    have d : ∀ {C}, (ResBag φ bags L C ∨ ∃ c ∈ φ.clauses, C = lits c) → ResBag φ bags L C := fun {C} h => by
      rcases h with h | ⟨c, hc, rfl⟩
      · exact h
      · exact ResBag.ax hc
    exact ResBag.weak (ResBag.res (d h₀) (d h₁) (inBag_sub hs hb)) hs hb
  unit hl hb := ResBag.weak (ResBag.unit hl) (fun m hm => by simp at hm; simp [hm]) hb
  clash {l} h₁ h₂ := by
    have e : resolvent l [l] [litNeg l] = [] := by simp [resolvent]
    rw [← e]
    exact ResBag.res (ResBag.unit h₁) (ResBag.unit h₂) (Or.inl e)

open Classical in
/-- **El cierre por bolsas**: `φ` y las cláusulas de bolsa que deriva `Der`. -/
noncomputable def closeCnf (φ : Cnf) (bags : List (Nat × Nat × Nat)) (Der : WCl → Prop) : Cnf :=
  ⟨φ.nVars, φ.clauses ++ bags.flatMap fun t => (bagCls t).filter fun c => decide (Der (lits c))⟩

theorem mem_closeCnf {bags : List (Nat × Nat × Nat)} {Der : WCl → Prop} {c : Clause} :
    c ∈ (closeCnf φ bags Der).clauses ↔
      c ∈ φ.clauses ∨ ∃ t ∈ bags, (∀ l ∈ lits c, BIn l.v t) ∧ Der (lits c) := by
  simp only [closeCnf, List.mem_append, List.mem_flatMap, List.mem_filter, mem_bagCls, decide_eq_true_eq]

/-- Toda cláusula del cierre se deriva o es un axioma. -/
theorem der_of_closeCnf {bags : List (Nat × Nat × Nat)} {Der : WCl → Prop} {c : Clause}
    (h : c ∈ (closeCnf φ bags Der).clauses) : Der (lits c) ∨ ∃ c' ∈ φ.clauses, lits c = lits c' := by
  rcases mem_closeCnf.mp h with h | ⟨_, _, _, h⟩
  · exact Or.inr ⟨c, h, rfl⟩
  · exact Or.inl h

theorem tbag_of_mem {bags : List (Nat × Nat × Nat)} {t : Nat × Nat × Nat} (ht : t ∈ bags) :
    ∃ i, ∀ z, BIn z t → TBag bags (.var i) z := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
  exact ⟨i, fun z hz => ⟨t, hi, hz⟩⟩

namespace TDec

/-- La descomposición de `φ` lo es también del cierre por bolsas (mismas bolsas, mismo árbol). -/
def close (D : TDec φ) (Der : WCl → Prop) : TDec (closeCnf φ D.bags Der) where
  bags := D.bags
  T := D.T
  root := D.root
  hroot := D.hroot
  top := D.top
  conn := D.conn
  cover := fun c hc => by
    rcases mem_closeCnf.mp hc with h | ⟨t, ht, hl, _⟩
    · exact D.cover c h
    · obtain ⟨i, hi⟩ := tbag_of_mem ht
      exact ⟨.var i, fun z hz => by
        obtain ⟨l, hl', rfl⟩ := clVar_iff.mp hz
        exact hi _ (hl l hl')⟩
  allv := D.allv
  bnd := D.bnd

theorem bounded_close (hb : Bounded φ) (D : TDec φ) (Der : WCl → Prop) : Bounded (closeCnf φ D.bags Der) := by
  intro c hc
  rcases mem_closeCnf.mp hc with h | ⟨t, ht, hl, _⟩
  · exact hb c h
  · have hv : ∀ l ∈ lits c, l.v < φ.nVars := fun l hl' => by
      obtain ⟨b1, b2, b3⟩ := D.bnd t ht
      rcases hl l hl' with e | e | e <;> rw [e] <;> assumption
    exact ⟨hv _ (by simp [lits]), hv _ (by simp [lits]), hv _ (by simp [lits])⟩

end TDec

/-- El literal que `a` hace falso en la variable `v`. -/
def falseLit (a : Assign) (v : Nat) : Lit := ⟨v, !a v⟩

theorem litVal_falseLit (a : Assign) (v : Nat) : litVal a (falseLit a v) = false := by
  unfold falseLit litVal; cases a v <;> rfl

theorem eq_falseLit {a : Assign} {m : Lit} (h : litVal a m = false) : m = falseLit a m.v := by
  obtain ⟨v, p⟩ := m
  unfold falseLit
  cases p <;> cases hv : a v <;> simp_all [litVal]

theorem litVal_upd_ne {a : Assign} {x : Nat} {b : Bool} {m : Lit} (h : m.v ≠ x) :
    litVal (upd a x b) m = litVal a m := by
  simp [litVal, upd, h]

/-- **La consistencia 3 en una bolsa.** Sin refutación de anchura 3, toda asignación consistente con el cierre en
`S` (a lo sumo dos variables de una bolsa) se extiende a otra variable `x` de la misma bolsa. Si los dos valores de
`x` fallan, las dos cláusulas que fallan se resuelven sobre `x`: la resolvente vive en `S`, la falsea `a`, se deriva
en anchura 3 y cabe en la bolsa, así que está en el cierre y `a` no era consistente. -/
theorem ext_bag (D : TDec φ) {L : Lit → Prop} {Der : WCl → Prop} (hD : BagDer φ D.bags L Der) (hR : ¬ Der []) {t : Nat × Nat × Nat} (ht : t ∈ D.bags)
    {S : List Nat} (hS : S.length ≤ 2) (hSt : ∀ z ∈ S, BIn z t) {x : Nat} (hxt : BIn x t) {a : Assign}
    (ha : ConsOn (closeCnf φ D.bags Der) (· ∈ S) a) :
    ∃ b, Agree (· ∈ S) a b ∧ ConsOn (closeCnf φ D.bags Der) (fun z => z ∈ S ∨ z = x) b := by
  by_cases hxS : x ∈ S
  · exact ⟨a, fun _ _ => rfl, consOn_mono (fun z hz => by rcases hz with h | rfl; exact h; exact hxS) ha⟩
  have agr : ∀ v, Agree (· ∈ S) a (upd a x v) := fun v z hz => by
    have : z ≠ x := fun e => hxS (e ▸ hz)
    simp [upd, this]
  refine Classical.byContradiction fun hno => ?_
  have fail : ∀ v, ∃ c ∈ (closeCnf φ D.bags Der).clauses, (∀ z, ClVar c z → z ∈ S ∨ z = x) ∧
      ∀ m ∈ lits c, litVal (upd a x v) m = false := by
    intro v
    refine Classical.byContradiction fun hc => hno ⟨upd a x v, agr v, fun c hcl hcv => ?_⟩
    refine Classical.byContradiction fun hs => hc ⟨c, hcl, hcv, fun m hm => ?_⟩
    simp only [SatClause, not_or, Bool.not_eq_true] at hs
    simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2
  obtain ⟨c0, hc0, hv0, hf0⟩ := fail false
  obtain ⟨c1, hc1, hv1, hf1⟩ := fail true
  let R := resolvent ⟨x, true⟩ (lits c0) (lits c1)
  -- toda la resolvente vive en `S` y la falsea `a`
  have side : ∀ (v : Bool) (c : Clause), (∀ z, ClVar c z → z ∈ S ∨ z = x) →
      (∀ m ∈ lits c, litVal (upd a x v) m = false) → ∀ m ∈ lits c, m ≠ ⟨x, !v⟩ → m.v ∈ S ∧ litVal a m = false := by
    intro v c hv hf m hm hne
    have hmx : m.v ≠ x := by
      intro e
      obtain ⟨mv, mp⟩ := m
      simp only at e; subst e
      have h := hf _ hm
      cases v <;> cases mp
      · simp [litVal, upd] at h
      · exact hne rfl
      · exact hne rfl
      · simp [litVal, upd] at h
    refine ⟨(hv m.v (clVar_iff.mpr ⟨m, hm, rfl⟩)).resolve_right hmx, ?_⟩
    rw [← litVal_upd_ne (b := v) hmx]; exact hf m hm
  have hR' : ∀ m ∈ R, m.v ∈ S ∧ litVal a m = false := by
    intro m hm
    rcases mem_resolvent.mp hm with ⟨h, hne⟩ | ⟨h, hne⟩
    · exact side false c0 hv0 hf0 m h hne
    · exact side true c1 hv1 hf1 m h hne
  have hder : ∀ C' : WCl, (∀ m ∈ R, m ∈ C') → WidthLe 2 C' → InBag D.bags C' → Der C' :=
    fun _ h1 h2 h3 => hD.step (der_of_closeCnf hc0) (der_of_closeCnf hc1) h1 h2 h3
  -- la resolvente como cláusula de tres literales de la bolsa
  have pad : ∃ cR : Clause, (∀ m ∈ R, m ∈ lits cR) ∧ (∀ l ∈ lits cR, l.v ∈ S) ∧
      ∀ l ∈ lits cR, litVal a l = false := by
    match S, hS with
    | [], _ =>
      have hRe : R = [] := List.eq_nil_iff_forall_not_mem.mpr fun m hm => by simpa using (hR' m hm).1
      exact absurd (hder [] (fun m hm => by rw [hRe] at hm; cases hm) (widthLe_of_length (by simp)) (Or.inl rfl)) hR
    | [y], _ =>
      refine ⟨⟨falseLit a y, falseLit a y, falseLit a y⟩, fun m hm => ?_, ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hR' m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rw [eq_falseLit h2, h1]; simp [lits]
      · intro l hl; simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [falseLit]
      · intro l hl; simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> exact litVal_falseLit a y
    | [y, z], _ =>
      refine ⟨⟨falseLit a y, falseLit a z, falseLit a z⟩, fun m hm => ?_, ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hR' m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rw [eq_falseLit h2]
        rcases h1 with e | e <;> rw [e] <;> simp [lits]
      · intro l hl; simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [falseLit]
      · intro l hl; simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact litVal_falseLit a y
        · exact litVal_falseLit a z
        · exact litVal_falseLit a z
    | _ :: _ :: _ :: _, h => simp at h
  obtain ⟨cR, hsub, hvS, hfa⟩ := pad
  have hcR : cR ∈ (closeCnf φ D.bags Der).clauses :=
    mem_closeCnf.mpr (Or.inr ⟨t, ht, fun l hl => hSt _ (hvS l hl),
      hder _ hsub ⟨S, hS, hvS⟩ (Or.inr ⟨t, ht, fun l hl => hSt _ (hvS l hl)⟩)⟩)
  have hsat := ha cR hcR (fun z hz => by
    obtain ⟨l, hl, rfl⟩ := clVar_iff.mp hz; exact hvS l hl)
  rcases hsat with h | h | h
  · rw [hfa _ (by simp [lits])] at h; cases h
  · rw [hfa _ (by simp [lits])] at h; cases h
  · rw [hfa _ (by simp [lits])] at h; cases h


theorem closeCnf_nVars (bags : List (Nat × Nat × Nat)) (Der : WCl → Prop) : (closeCnf φ bags Der).nVars = φ.nVars :=
  rfl

/-- **Sin retroceso en el cierre**, en el orden `tdRank` (Freuder, con la consistencia 3 solo en la bolsa de la cima
de cada variable, que es donde están sus padres). -/
theorem dirExt_close (hb : Bounded φ) (D : TDec φ) {L : Lit → Prop} {Der : WCl → Prop} (hD : BagDer φ D.bags L Der)
    (hR : ¬ Der []) : DirExt (closeCnf φ D.bags Der) (D.close Der).tdRank := by
  have hb' := TDec.bounded_close hb D Der
  have hinj := (D.close Der).tdRank_inj
  intro n a ha
  by_cases hx : ∃ x, (D.close Der).tdRank x = n
  · obtain ⟨x, rfl⟩ := hx
    by_cases hxN : x < φ.nVars
    · obtain ⟨t0, ht0⟩ := (D.close Der).allv x hxN
      have hxtop := ((D.close Der).anc_top _ t0 (Nat.le_refl _) ht0).2
      cases htop : (D.close Der).top x with
      | cls j => rw [htop] at hxtop; exact hxtop.elim
      | var i =>
        rw [htop] at hxtop
        obtain ⟨tr, htr, hin⟩ := hxtop
        have htrm : tr ∈ D.bags := List.mem_of_getElem? htr
        let Lb : List Nat := [tr.1, tr.2.1, tr.2.2]
        let Par := Lb.filter fun z => decide ((D.close Der).tdRank z < (D.close Der).tdRank x)
        have memP : ∀ {z}, z ∈ Par ↔ z ∈ Lb ∧ (D.close Der).tdRank z < (D.close Der).tdRank x := by
          intro z; simp only [Par, List.mem_filter, decide_eq_true_eq]
        have inLb : ∀ {z}, BIn z tr → z ∈ Lb := fun {z} h => by
          simp only [Lb, BIn] at h ⊢; rcases h with e | e | e <;> simp [e]
        have hlen : Par.length ≤ 2 := by
          have := filter_len_lt (p := fun z => decide ((D.close Der).tdRank z < (D.close Der).tdRank x)) (inLb hin) (by simp)
          simp only [Lb, List.length_cons, List.length_nil] at this
          exact Nat.le_of_lt_succ this
        have hPb : ∀ z ∈ Par, BIn z tr := fun z hz => by
          have := (memP.mp hz).1
          simp only [Lb, List.mem_cons, List.not_mem_nil, or_false] at this
          simp only [BIn]; exact this
        obtain ⟨b', hab', hb'c⟩ := ext_bag D hD hR htrm hlen hPb hin (consOn_mono (fun z hz => (memP.mp hz).2) ha)
        refine ⟨upd a x (b' x), fun z hz => ?_, fun c hcl hcV => ?_⟩
        · have : z ≠ x := fun e => by subst e; omega
          simp [upd, this]
        · by_cases hcx : ClVar c x
          · have hin' : ∀ z, ClVar c z → z ≠ x → z ∈ Par := fun z hz hzx => by
              have hbag := (D.close Der).clause_in_top hb' hcl hcx (fun z hz => by have := hcV z hz; omega) hz
              rw [htop] at hbag
              obtain ⟨tr', htr', hin''⟩ := hbag
              rw [htr] at htr'
              cases htr'
              refine memP.mpr ⟨inLb hin'', ?_⟩
              have h1 := hcV z hz
              have h2 : (D.close Der).tdRank z ≠ (D.close Der).tdRank x := fun e => hzx (hinj z x e)
              omega
            refine satClause_congr (a := b') (fun z hz => ?_) (hb'c c hcl (fun z hz => ?_))
            · by_cases e : z = x
              · subst e; simp [upd]
              · simp only [upd, e, if_false]
                exact (hab' z (hin' z hz e)).symm
            · by_cases e : z = x
              · exact Or.inr e
              · exact Or.inl (hin' z hz e)
          · have hpre : ∀ z, ClVar c z → (D.close Der).tdRank z < (D.close Der).tdRank x := fun z hz => by
              have h1 := hcV z hz
              have h2 : z ≠ x := fun e => hcx (e ▸ hz)
              have h3 : (D.close Der).tdRank z ≠ (D.close Der).tdRank x := fun e => h2 (hinj z x e)
              omega
            refine satClause_congr (a := a) (fun z hz => ?_) (ha c hcl hpre)
            have : z ≠ x := fun e => hcx (e ▸ hz)
            simp [upd, this]
    · refine ⟨a, fun _ _ => rfl, fun c hcl hcV => ha c hcl (fun z hz => ?_)⟩
      have hzN : z < φ.nVars := by
        obtain ⟨b1, b2, b3⟩ := hb' c hcl
        rcases hz with rfl | rfl | rfl <;> assumption
      have h1 := hcV z hz
      have h2 : (D.close Der).tdRank z ≠ (D.close Der).tdRank x := fun e => by
        have := hinj z x e; subst this; exact hxN hzN
      omega
  · refine ⟨a, fun _ _ => rfl, fun c hcl hcV => ha c hcl (fun z hz => ?_)⟩
    have h1 := hcV z hz
    have h2 : (D.close Der).tdRank z ≠ n := fun e => hx ⟨z, e⟩
    omega

/-- **La prueba por bolsas, para cualquier sistema `Der` que cumpla `BagDer`**: si `Der` no deriva la vacía desde
`φ ∧ L`, el cierre por bolsas tiene solución (Freuder en el orden `tdRank`), y esa solución cumple `φ` y `L`. -/
theorem classDer_of_tdec (hb : Bounded φ) (D : TDec φ) {L : Lit → Prop} {Der : WCl → Prop}
    (hD : BagDer φ D.bags L Der) (hR : ¬ Der []) : ∃ a, Sat a φ ∧ ∀ l, L l → litVal a l = true := by
  classical
  have hb' := TDec.bounded_close hb D Der
  have hN : ∀ c ∈ (closeCnf φ D.bags Der).clauses, ∀ z, ClVar c z → (D.close Der).tdRank z < (D.close Der).depB * φ.nVars := by
    intro c hc' z hz
    obtain ⟨b1, b2, b3⟩ := hb' c hc'
    have hzN : z < φ.nVars := by rcases hz with rfl | rfl | rfl <;> assumption
    have h1 := (D.close Der).dep_lt_depB hzN
    have h2 : ((D.close Der).T.dep ((D.close Der).top z) + 1) * φ.nVars ≤ (D.close Der).depB * φ.nVars := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    unfold TDec.tdRank
    simp only [closeCnf_nVars, hzN, if_true]
    omega
  obtain ⟨b, -, hbs⟩ := sat_of_dirExt (dirExt_close hb D hD hR) hN 0 (fun _ => false)
    (fun c _ hcV => by have := hcV c.l1.v (Or.inl rfl); omega)
  let b' : Assign := fun v => if v < φ.nVars then b v else decide (L ⟨v, true⟩)
  have agree : ∀ c ∈ φ.clauses, Agree (ClVar c) b b' := fun c hc z hz => by
    have : z < φ.nVars := by
      obtain ⟨b1, b2, b3⟩ := hb c hc
      rcases hz with rfl | rfl | rfl <;> assumption
    simp [b', this]
  refine ⟨b', fun c hc => satClause_congr (agree c hc) (hbs c (mem_closeCnf.mpr (Or.inl hc))), fun l hl => ?_⟩
  by_cases hlN : l.v < φ.nVars
  · obtain ⟨tv, htv⟩ := D.allv l.v hlN
    cases tv with
    | cls j => exact htv.elim
    | var i =>
      obtain ⟨tr, htr, hin⟩ := htv
      have hc : (⟨l, l, l⟩ : Clause) ∈ (closeCnf φ D.bags Der).clauses :=
        mem_closeCnf.mpr (Or.inr ⟨tr, List.mem_of_getElem? htr,
          fun m hm => by
            simp only [lits, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
            rw [hm]; exact hin,
          hD.unit hl (Or.inr ⟨tr, List.mem_of_getElem? htr, fun m hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
              rw [hm]; exact hin⟩)⟩)
      have hlb : litVal b l = true := by
        rcases hbs _ hc with h | h | h <;> exact h
      have e : litVal b' l = litVal b l := by simp [litVal, b', hlN]
      rw [e]; exact hlb
  · obtain ⟨v, p⟩ := l
    simp only at hlN
    cases p
    · have hn : ¬ L ⟨v, true⟩ := fun ht => hR (hD.clash ht (by simpa [litNeg] using hl))
      simp [litVal, b', hlN, hn]
    · simp [litVal, b', hlN, hl]


/-- **Anchura de árbol ≤ 2 está en `ClassResBag φ D.bags`**, sin acolchado. -/
theorem classResBag_of_tdec (hb : Bounded φ) (D : TDec φ) : ClassResBag φ D.bags :=
  fun L hR => classDer_of_tdec hb D (bagDer_resBag D.bags L) hR

/-- **Anchura de árbol ≤ 2 está en `ClassRes φ 3`**, sin acolchado (la resolución de bolsa es de anchura 3). -/
theorem classRes_of_tdec (hb : Bounded φ) (D : TDec φ) : ClassRes φ 3 :=
  fun L hR => classResBag_of_tdec hb D L (fun h => hR (resW_of_resBag h))

-- ============================================================
-- Guardas de axiomas
-- ============================================================

/--
info: 'AbsSatBingo.Model.classRes_of_classUP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms classRes_of_classUP

/--
info: 'AbsSatBingo.Model.classRes_of_tdec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms classRes_of_tdec

/--
info: 'AbsSatBingo.Model.classResBag_of_tdec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms classResBag_of_tdec

end AbsSatBingo.Model
