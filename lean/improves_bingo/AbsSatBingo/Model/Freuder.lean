-- lean/improves_bingo/AbsSatBingo/Model/Freuder.lean
import AbsSatBingo.Model.SmallHelly
import AbsSatBingo.Model.ForbidOnBlock

/-!
# Freuder con anchura `w`: la forma de anchura k del lector, sobre asignaciones

Plan de `docs/reference/arxiv_teoremas_lector.md` §3. La ventana de tres está fijada en `PathNodeId` (id, padre,
abuelo) en la base compartida (`improves_bin`), así que una máquina con ventanas de `k+1` es una reforma de la base.
Este módulo enuncia y demuestra **lo que esa máquina tendría que dar**, sin la máquina: el teorema de Freuder
(JACM 29(1), 1982) en forma direccional, para una 3-CNF y el orden del lector (`rk`, el puesto de cada variable).

* **`ConsOn φ V a`**: `a` satisface toda cláusula cuyas variables están todas en `V`.
* **`Width φ rk w`**: cada variable `x` tiene a lo sumo `w` **padres** (variables anteriores con las que comparte una
  cláusula que se cierra en `x`). Anchura del orden en el sentido de Freuder.
* **`LocalCons φ k`**: consistencia fuerte `k`: toda asignación consistente en `≤ k − 1` variables se extiende a una
  más.
* **`DirExt φ rk`**: **sin retroceso**: toda asignación consistente en el prefijo `rk < n` se extiende, sin cambiar
  el prefijo, a una consistente en `rk < n + 1`.

Resultados:

* **`freuder`**: `Width φ rk w ∧ LocalCons φ (w + 1) ⇒ DirExt φ rk`.
* **`sat_of_dirExt`**: con `DirExt`, toda elección se completa a una asignación que satisface `φ`.
* **`ext_of_pairs`** (puente con `SmallHelly`): la extensión a una variable nueva solo pide que las cláusulas que se
  cierran en ella se puedan satisfacer **de dos en dos** (`bool_helly_pairs`). Así `LocalCons` se comprueba por
  parejas de cláusulas en cada paso.

Lo que la máquina con tríos ya da es el caso `w = 2` sobre lo que guarda (`reader_winNode_td_free`); este enunciado
dice qué falta para `w ≥ 3`: la consistencia `w + 1` sobre los padres, que con ventanas de tres no se guarda.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Cnf
open Classical

/-- `a` satisface toda cláusula de `φ` cuyas variables están todas en `V`. -/
def ConsOn (φ : Cnf) (V : Nat → Prop) (a : Assign) : Prop :=
  ∀ c ∈ φ.clauses, (∀ z, ClVar c z → V z) → SatClause a c

/-- `a` y `b` coinciden en `V`. -/
def Agree (V : Nat → Prop) (a b : Assign) : Prop := ∀ z, V z → a z = b z

/-- `a` con `x` puesto a `v`. -/
def upd (a : Assign) (x : Nat) (v : Bool) : Assign := fun z => if z = x then v else a z

/-- Una cláusula solo mira sus variables. -/
theorem satClause_congr {c : Clause} {a b : Assign} (h : Agree (ClVar c) a b) (hs : SatClause a c) :
    SatClause b c := by
  have e1 : litVal a c.l1 = litVal b c.l1 := by simp only [litVal, h c.l1.v (Or.inl rfl)]
  have e2 : litVal a c.l2 = litVal b c.l2 := by simp only [litVal, h c.l2.v (Or.inr (Or.inl rfl))]
  have e3 : litVal a c.l3 = litVal b c.l3 := by simp only [litVal, h c.l3.v (Or.inr (Or.inr rfl))]
  unfold SatClause at hs ⊢
  rw [← e1, ← e2, ← e3]
  exact hs

theorem consOn_mono {φ : Cnf} {V W : Nat → Prop} {a : Assign} (hWV : ∀ z, W z → V z) (h : ConsOn φ V a) :
    ConsOn φ W a :=
  fun c hc hcW => h c hc (fun z hz => hWV z (hcW z hz))

/-- **Anchura `w` del orden `rk`** (Freuder): toda variable `x` tiene una lista de a lo sumo `w` padres, anteriores a
ella, que contiene las otras variables de toda cláusula que se cierra en `x`. -/
def Width (φ : Cnf) (rk : Nat → Nat) (w : Nat) : Prop :=
  ∀ x, ∃ Par : List Nat, Par.length ≤ w ∧ (∀ z ∈ Par, rk z < rk x) ∧
    ∀ c ∈ φ.clauses, ClVar c x → (∀ z, ClVar c z → rk z ≤ rk x) → ∀ z, ClVar c z → z ≠ x → z ∈ Par

/-- **Consistencia fuerte `k`**: toda asignación consistente en a lo sumo `k − 1` variables se extiende a otra más
sin cambiarlas. -/
def LocalCons (φ : Cnf) (k : Nat) : Prop :=
  ∀ (S : List Nat), S.length + 1 ≤ k → ∀ (x : Nat) (a : Assign), ConsOn φ (· ∈ S) a →
    ∃ b, Agree (· ∈ S) a b ∧ ConsOn φ (fun z => z ∈ S ∨ z = x) b

/-- **Sin retroceso** en el orden `rk`: toda asignación consistente en el prefijo se extiende un puesto más. -/
def DirExt (φ : Cnf) (rk : Nat → Nat) : Prop :=
  ∀ (n : Nat) (a : Assign), ConsOn φ (fun z => rk z < n) a →
    ∃ b, Agree (fun z => rk z < n) a b ∧ ConsOn φ (fun z => rk z < n + 1) b

/-- **Teorema de Freuder** (forma direccional): un orden de anchura `w` y la consistencia fuerte `w + 1` dan la
búsqueda sin retroceso. `rk` inyectiva: un puesto por variable. -/
theorem freuder {φ : Cnf} {rk : Nat → Nat} {w : Nat} (hinj : ∀ y z, rk y = rk z → y = z)
    (hw : Width φ rk w) (hc : LocalCons φ (w + 1)) : DirExt φ rk := by
  intro n a ha
  by_cases hx : ∃ x, rk x = n
  · obtain ⟨x, rfl⟩ := hx
    obtain ⟨Par, hlen, hlt, hpar⟩ := hw x
    obtain ⟨b', hab', hb'⟩ := hc Par (by omega) x a (consOn_mono (fun z hz => hlt z hz) ha)
    refine ⟨upd a x (b' x), fun z hz => ?_, fun c hcl hcV => ?_⟩
    · have : z ≠ x := fun e => by subst e; omega
      simp [upd, this]
    · by_cases hcx : ClVar c x
      · -- la cláusula se cierra en `x`: sus otras variables son padres
        have hin := hpar c hcl hcx (fun z hz => by have := hcV z hz; omega)
        refine satClause_congr (a := b') (fun z hz => ?_) (hb' c hcl (fun z hz => ?_))
        · by_cases e : z = x
          · subst e; simp [upd]
          · simp only [upd, e, if_false]
            exact (hab' z (hin z hz e)).symm
        · by_cases e : z = x
          · exact Or.inr e
          · exact Or.inl (hin z hz e)
      · -- no la toca: está entera en el prefijo, donde `b = a`
        have hpre : ∀ z, ClVar c z → rk z < rk x := fun z hz => by
          have h1 := hcV z hz
          have h2 : z ≠ x := fun e => hcx (e ▸ hz)
          have h3 : rk z ≠ rk x := fun e => h2 (hinj z x e)
          omega
        refine satClause_congr (a := a) (fun z hz => ?_) (ha c hcl hpre)
        have : z ≠ x := fun e => hcx (e ▸ hz)
        simp [upd, this]
  · refine ⟨a, fun _ _ => rfl, fun c hcl hcV => ha c hcl (fun z hz => ?_)⟩
    have h1 := hcV z hz
    have h2 : rk z ≠ n := fun e => hx ⟨z, e⟩
    omega

/-- **El lector se completa.** Con `DirExt`, toda asignación consistente en el prefijo `rk < n` se extiende, sin
cambiarlo, a una consistente en `rk < n + m`. -/
theorem dirExt_iter {φ : Cnf} {rk : Nat → Nat} (h : DirExt φ rk) :
    ∀ (m n : Nat) (a : Assign), ConsOn φ (fun z => rk z < n) a →
      ∃ b, Agree (fun z => rk z < n) a b ∧ ConsOn φ (fun z => rk z < n + m) b := by
  intro m
  induction m with
  | zero => intro n a ha; exact ⟨a, fun _ _ => rfl, ha⟩
  | succ m ih =>
    intro n a ha
    obtain ⟨b, hab, hb⟩ := ih n a ha
    obtain ⟨b', hbb', hb'⟩ := h (n + m) b hb
    refine ⟨b', fun z hz => (hab z hz).trans (hbb' z (by omega)), ?_⟩
    have : n + (m + 1) = n + m + 1 := by omega
    rw [this]; exact hb'

/-- **Sin retroceso hasta el final**: si todas las variables de `φ` tienen puesto `< N`, toda asignación consistente
en un prefijo se completa a una que satisface `φ` y respeta el prefijo. -/
theorem sat_of_dirExt {φ : Cnf} {rk : Nat → Nat} {N : Nat} (h : DirExt φ rk)
    (hN : ∀ c ∈ φ.clauses, ∀ z, ClVar c z → rk z < N) (n : Nat) (a : Assign)
    (ha : ConsOn φ (fun z => rk z < n) a) :
    ∃ b, Agree (fun z => rk z < n) a b ∧ Sat b φ := by
  obtain ⟨b, hab, hb⟩ := dirExt_iter h N n a ha
  exact ⟨b, hab, fun c hc => hb c hc (fun z hz => by have := hN c hc z hz; omega)⟩

/-- **Puente con `SmallHelly`.** Sea `a` consistente en `S`. Si cada pareja de cláusulas que se cierran en
`x` (variables en `S ∪ {x}`, `x` entre ellas) se satisface con un mismo valor de `x`, hay un valor que las satisface
todas: la extensión de `LocalCons` en un paso se comprueba **por parejas de cláusulas** (`bool_helly_pairs`). -/
theorem ext_of_pairs {φ : Cnf} {S : Nat → Prop} {x : Nat} {a : Assign} (ha : ConsOn φ S a)
    (hp : ∀ c ∈ φ.clauses, ∀ c' ∈ φ.clauses,
      ClVar c x → (∀ z, ClVar c z → S z ∨ z = x) → ClVar c' x → (∀ z, ClVar c' z → S z ∨ z = x) →
      ∃ v, SatClause (upd a x v) c ∧ SatClause (upd a x v) c') :
    ∃ v, ConsOn φ (fun z => S z ∨ z = x) (upd a x v) := by
  let Rel : Clause → Prop := fun c => ClVar c x ∧ ∀ z, ClVar c z → S z ∨ z = x
  let R := φ.clauses.filter fun c => decide (Rel c)
  have memR : ∀ {c}, c ∈ R ↔ c ∈ φ.clauses ∧ Rel c := by
    intro c
    simp only [R, List.mem_filter, decide_eq_true_eq]
  let F : Clause → Bool → Prop := fun c v => SatClause (upd a x v) c
  obtain ⟨v, hv⟩ := bool_helly_pairs (R.map F) (fun G hG H hH => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hG
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hH
    obtain ⟨h1, r1⟩ := memR.mp hc
    obtain ⟨h2, r2⟩ := memR.mp hc'
    exact hp c h1 c' h2 r1.1 r1.2 r2.1 r2.2)
  refine ⟨v, fun c hcl hcV => ?_⟩
  by_cases hcx : ClVar c x
  · exact hv (F c) (List.mem_map_of_mem (memR.mpr ⟨hcl, hcx, hcV⟩))
  · have hS : ∀ z, ClVar c z → S z := fun z hz => by
      rcases hcV z hz with h | h
      · exact h
      · exact absurd (h ▸ hz) hcx
    refine satClause_congr (a := a) (fun z hz => ?_) (ha c hcl hS)
    have : z ≠ x := fun e => hcx (e ▸ hz)
    simp [upd, this]

/-- `LocalCons` desde parejas de cláusulas: para toda `S` de a lo sumo `k − 1` variables y toda `x`, basta que las
cláusulas que se cierran en `x` se satisfagan de dos en dos (con `x ∈ S` no hay nada que extender). -/
theorem localCons_of_pairs {φ : Cnf} {k : Nat}
    (hp : ∀ (S : List Nat), S.length + 1 ≤ k → ∀ (x : Nat) (a : Assign), ConsOn φ (· ∈ S) a → x ∉ S →
      ∀ c ∈ φ.clauses, ∀ c' ∈ φ.clauses,
        ClVar c x → (∀ z, ClVar c z → z ∈ S ∨ z = x) → ClVar c' x → (∀ z, ClVar c' z → z ∈ S ∨ z = x) →
        ∃ v, SatClause (upd a x v) c ∧ SatClause (upd a x v) c') :
    LocalCons φ k := by
  intro S hS x a ha
  by_cases hx : x ∈ S
  · refine ⟨a, fun _ _ => rfl, consOn_mono (fun z hz => ?_) ha⟩
    rcases hz with h | h
    · exact h
    · exact h ▸ hx
  · obtain ⟨v, hv⟩ := ext_of_pairs (S := (· ∈ S)) ha (hp S hS x a ha hx)
    refine ⟨upd a x v, fun z hz => ?_, hv⟩
    have : z ≠ x := fun e => hx (e ▸ hz)
    simp [upd, this]

end AbsSatBingo.Model
