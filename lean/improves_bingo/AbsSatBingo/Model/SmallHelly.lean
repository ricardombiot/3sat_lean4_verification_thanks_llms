-- lean/improves_bingo/AbsSatBingo/Model/SmallHelly.lean

/-!
# Helly con un conjunto pequeño (Zhang–Yap, JAIR 27, 2006, Lema 2 y Corolario 1)

Primera pieza del plan de `docs/reference/arxiv_teoremas_lector.md` §3 (Freuder con ventanas de k+1): el **paso**
de una variable nueva. Combinatoria pura, sin la máquina ni la fórmula.

* **`small_helly`** (Lema 2): si `E` tiene a lo sumo `m` elementos, `E` y toda la familia `S` tienen un punto común
  si y solo si lo tienen `E` y cada subfamilia de `S` con a lo sumo `m` miembros.
* **`bool_helly`**: en `Bool` (`m = 2`), basta `E` con cada pareja de `S`: **tríos** contando `E`.
* **`bool_helly_pairs`**: con `E` todo `Bool`, basta cada pareja de `S`.

La prueba no es la inducción del artículo, sino un contrarrecíproco más corto: si no hay punto común, cada elemento
de `E` tiene un miembro de `S` que lo excluye; esos testigos son a lo sumo `m` y no tienen punto común con `E`.
-/

namespace AbsSatBingo.Model

open Classical

/-- **Lema 2 de Zhang–Yap.** `E ⊆ L` con `|L| ≤ m`; si `E` y cada subfamilia de `S` con a lo sumo `m` miembros
tienen un punto común, `E` y toda `S` lo tienen. -/
theorem small_helly {α : Type} (E : α → Prop) (S : List (α → Prop)) (L : List α) (m : Nat)
    (hE : ∀ a, E a → a ∈ L) (hm : L.length ≤ m)
    (h : ∀ T : List (α → Prop), (∀ F ∈ T, F ∈ S) → T.length ≤ m → ∃ a, E a ∧ ∀ F ∈ T, F a) :
    ∃ a, E a ∧ ∀ F ∈ S, F a := by
  refine Classical.byContradiction fun hno => ?_
  -- cada elemento de `E` tiene un testigo en `S` que lo excluye
  have hw : ∀ a, ∃ F : α → Prop, E a → F ∈ S ∧ ¬ F a := fun a => by
    by_cases ha : E a
    · refine Classical.byContradiction fun hnot => hno ⟨a, ha, fun F hF => ?_⟩
      exact Classical.byContradiction fun hFa => hnot ⟨F, fun _ => ⟨hF, hFa⟩⟩
    · exact ⟨fun _ => True, fun h' => absurd h' ha⟩
  let f : α → (α → Prop) := fun a => Classical.choose (hw a)
  have hf : ∀ a, E a → f a ∈ S ∧ ¬ f a a := fun a => Classical.choose_spec (hw a)
  let T := (L.filter fun b => decide (E b)).map f
  have hTS : ∀ F ∈ T, F ∈ S := by
    intro F hF
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hF
    exact (hf b (of_decide_eq_true (List.mem_filter.mp hb).2)).1
  have hTm : T.length ≤ m := by
    simp only [T, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) hm
  obtain ⟨a, ha, hall⟩ := h T hTS hTm
  have hmem : f a ∈ T :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨hE a ha, decide_eq_true ha⟩)
  exact (hf a ha).2 (hall (f a) hmem)

/-- Las subfamilias de a lo sumo dos miembros: vacía, uno o dos. -/
private theorem le_two_cases {β : Type} (T : List β) (hT : T.length ≤ 2) :
    T = [] ∨ (∃ F, T = [F]) ∨ (∃ F G, T = [F, G]) := by
  match T, hT with
  | [], _ => exact Or.inl rfl
  | [F], _ => exact Or.inr (Or.inl ⟨F, rfl⟩)
  | [F, G], _ => exact Or.inr (Or.inr ⟨F, G, rfl⟩)
  | _ :: _ :: _ :: _, h => exact absurd h (by simp)

/-- **Helly en `Bool`: tríos.** Si `E` y cada pareja de `S` (la misma dos veces incluida) tienen un punto común, `E` y
toda `S` lo tienen. -/
theorem bool_helly (E : Bool → Prop) (S : List (Bool → Prop))
    (h : ∀ F ∈ S, ∀ G ∈ S, ∃ b, E b ∧ F b ∧ G b) (h0 : ∃ b, E b) :
    ∃ b, E b ∧ ∀ F ∈ S, F b := by
  refine small_helly E S [false, true] 2 (fun b _ => by cases b <;> simp) (by simp) ?_
  intro T hTS hT
  rcases le_two_cases T hT with rfl | ⟨F, rfl⟩ | ⟨F, G, rfl⟩
  · obtain ⟨b, hb⟩ := h0
    exact ⟨b, hb, by simp⟩
  · obtain ⟨b, hb, hF, _⟩ := h F (hTS F (by simp)) F (hTS F (by simp))
    exact ⟨b, hb, by simpa using hF⟩
  · obtain ⟨b, hb, hF, hG⟩ := h F (hTS F (by simp)) G (hTS G (by simp))
    refine ⟨b, hb, ?_⟩
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl
    · exact hF
    · exact hG

/-- **Helly en `Bool`: parejas.** Una familia de subconjuntos de `Bool` que se cortan dos a dos (cada uno consigo
mismo, es decir, no vacíos) tiene un punto común. -/
theorem bool_helly_pairs (S : List (Bool → Prop)) (h : ∀ F ∈ S, ∀ G ∈ S, ∃ b, F b ∧ G b) :
    ∃ b, ∀ F ∈ S, F b := by
  obtain ⟨b, -, hb⟩ := bool_helly (fun _ => True) S
    (fun F hF G hG => let ⟨b, hFb, hGb⟩ := h F hF G hG; ⟨b, trivial, hFb, hGb⟩) ⟨false, trivial⟩
  exact ⟨b, hb⟩

/-- La cota es justa: en `Bool` las parejas no bastan si se exige además un `E` sin contarlo en ellas. Con
`E = {true}` y `S = [{false}]`, `S` se corta consigo misma y `E` es no vacío, pero no hay punto común. -/
theorem bool_helly_needs_E :
    ¬ ∀ (E : Bool → Prop) (S : List (Bool → Prop)), (∀ F ∈ S, ∀ G ∈ S, ∃ b, F b ∧ G b) → (∃ b, E b) →
      ∃ b, E b ∧ ∀ F ∈ S, F b := by
  intro hall
  obtain ⟨b, hb, hF⟩ := hall (fun b => b = true) [fun b => b = false]
    (fun F hF G hG => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF hG
      subst hF; subst hG
      exact ⟨false, rfl, rfl⟩)
    ⟨true, rfl⟩
  have hfalse : b = false := hF _ (List.mem_cons_self ..)
  exact Bool.noConfusion (hb.symm.trans hfalse)

end AbsSatBingo.Model
