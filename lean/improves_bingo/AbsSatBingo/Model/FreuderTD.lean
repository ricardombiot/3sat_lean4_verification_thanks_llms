-- lean/improves_bingo/AbsSatBingo/Model/FreuderTD.lean
import AbsSatBingo.Model.Freuder
import AbsSatBingo.Model.ForbidOnBagPad

/-!
# Puente w = 2: la descomposición de anchura ≤ 2 da el orden de Freuder

La mitad estructural del puente entre `Freuder.lean` y la máquina: toda fórmula con una descomposición en árbol de
anchura ≤ 2 (`TDec`, la misma de `machineExactW_td` y `reader_winNode_td_free`) tiene un orden de las variables de
**anchura 2** en el sentido de Freuder (`Width φ rk 2`).

El orden (`tdRank`): por la profundidad de la **cima** de cada variable (la bolsa más alta que la contiene), y a
igualdad, por el índice. Una cláusula que se cierra en `x` (todas sus variables con puesto ≤ el de `x`) está en una
bolsa `t`; las cimas de sus variables son antepasados de `t`, y la de `x` es la más profunda; el camino de `t` a la
cima de cada otra variable pasa por la cima de `x`, así que **todas están en la bolsa de la cima de `x`**
(`bag_between`). Esa bolsa tiene tres variables, una es `x`: quedan a lo sumo dos padres.

* **`anc_top`**, **`bag_between`**: el subárbol de una variable es conexo hacia su cima.
* **`width_two_of_tdec`**: `TDec φ ⇒ ∃ rk inyectiva, Width φ rk 2`.
* **`freuder_td`**: con la consistencia fuerte 3 (`LocalCons φ 3`), el lector en ese orden no retrocede y toda
  elección se completa a una solución.

Lo que queda de la otra mitad: `LocalCons φ 3` es sobre la fórmula; la máquina la sustituye por lo que guarda (los
tríos de la ventana). Ver `docs/reference/arxiv_teoremas_lector.md` §3.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Cnf

variable {φ : Cnf}

/-- El máximo de `f` en `0, …, n − 1` (0 si `n = 0`). -/
def maxBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxBelow f n) (f n)

theorem le_maxBelow (f : Nat → Nat) : ∀ {n z : Nat}, z < n → f z ≤ maxBelow f n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, z, h => by
    simp only [maxBelow]
    by_cases e : z = n
    · subst e; exact Nat.le_max_right _ _
    · exact Nat.le_trans (le_maxBelow f (by omega)) (Nat.le_max_left _ _)

theorem filter_len_lt {α : Type} {p : α → Bool} : ∀ {L : List α} {x : α}, x ∈ L → p x = false →
    (L.filter p).length < L.length
  | [], _, h, _ => absurd h List.not_mem_nil
  | y :: L, x, h, hp => by
    rw [List.filter_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · simp only [hp, Bool.false_eq_true, if_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · by_cases hy : p y = true
      · simp only [hy, if_true, List.length_cons]
        exact Nat.succ_lt_succ (filter_len_lt h' hp)
      · simp only [hy, Bool.false_eq_true, if_false, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)

namespace TDec

variable (D : TDec φ)

/-- Un antepasado con la misma profundidad es el mismo vértice. -/
theorem anc_eq {a v : Vx} (h : D.T.Anc a v) (hd : D.T.dep v ≤ D.T.dep a) : a = v := by
  by_cases e : a = v
  · exact e
  · have := D.T.dep_lt_of_anc h e; omega

/-- **La cima de `z` es antepasado de toda bolsa con `z`**, y contiene `z`. -/
theorem anc_top {z : Nat} : ∀ (n : Nat) (t : Vx), D.T.dep t ≤ n → TBag D.bags t z →
    D.T.Anc (D.top z) t ∧ TBag D.bags (D.top z) z := by
  intro n
  induction n with
  | zero =>
    intro t ht hb
    rcases D.conn z t hb with e | ⟨p, hp, _⟩
    · subst e; exact ⟨D.T.anc_refl _, hb⟩
    · have := D.T.dep_lt t p hp; omega
  | succ n ih =>
    intro t ht hb
    rcases D.conn z t hb with e | ⟨p, hp, hpz⟩
    · subst e; exact ⟨D.T.anc_refl _, hb⟩
    · have := D.T.dep_lt t p hp
      obtain ⟨h1, h2⟩ := ih p (by omega) hpz
      exact ⟨D.T.anc_par hp h1, h2⟩

/-- **Entre una bolsa con `z` y la cima de `z`, todas las bolsas tienen `z`.** -/
theorem bag_between {z : Nat} : ∀ (n : Nat) (t : Vx), D.T.dep t ≤ n → TBag D.bags t z →
    ∀ s, D.T.Anc s t → D.T.Anc (D.top z) s → TBag D.bags s z := by
  intro n
  induction n with
  | zero =>
    intro t ht hb s hst hts
    rcases D.conn z t hb with e | ⟨p, hp, _⟩
    · subst e
      have hd1 := D.T.dep_le_of_anc hst
      rw [← D.anc_eq hts hd1]; exact hb
    · have := D.T.dep_lt t p hp; omega
  | succ n ih =>
    intro t ht hb s hst hts
    by_cases est : s = t
    · subst est; exact hb
    rcases D.conn z t hb with e | ⟨p, hp, hpz⟩
    · subst e
      have hd1 := D.T.dep_le_of_anc hst
      rw [← D.anc_eq hts hd1]; exact hb
    · have := D.T.dep_lt t p hp
      exact ih p (by omega) hpz s (D.T.anc_of_par hp hst est) hts

/-- La cota de las profundidades de las cimas. -/
def depB : Nat := maxBelow (fun z => D.T.dep (D.top z)) φ.nVars + 1

theorem dep_lt_depB {z : Nat} (hz : z < φ.nVars) : D.T.dep (D.top z) < D.depB := by
  have := le_maxBelow (fun z => D.T.dep (D.top z)) hz
  unfold depB; omega

/-- **El orden**: por la profundidad de la cima, luego por el índice; las variables fuera de la fórmula, al final. -/
def tdRank (z : Nat) : Nat :=
  if z < φ.nVars then z + D.T.dep (D.top z) * φ.nVars else z + D.depB * φ.nVars

theorem tdRank_inj : ∀ y z, D.tdRank y = D.tdRank z → y = z := by
  intro y z h
  have bnd : ∀ {v}, v < φ.nVars → v + D.T.dep (D.top v) * φ.nVars < D.depB * φ.nVars := fun {v} hv => by
    have h1 := D.dep_lt_depB hv
    have h2 : (D.T.dep (D.top v) + 1) * φ.nVars ≤ D.depB * φ.nVars := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  unfold tdRank at h
  by_cases hy : y < φ.nVars <;> by_cases hz : z < φ.nVars <;> simp only [hy, hz, if_true, if_false] at h
  · have := congrArg (· % φ.nVars) h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz] at this
    exact this
  · have := bnd hy; omega
  · have := bnd hz; omega
  · omega

/-- Con las dos variables en la fórmula, el puesto ordena las profundidades de las cimas. -/
theorem dep_le_of_rank {y z : Nat} (hy : y < φ.nVars) (hz : z < φ.nVars) (h : D.tdRank y ≤ D.tdRank z) :
    D.T.dep (D.top y) ≤ D.T.dep (D.top z) := by
  unfold tdRank at h
  simp only [hy, hz, if_true] at h
  refine Nat.le_of_not_lt fun hlt => ?_
  have h2 : (D.T.dep (D.top z) + 1) * φ.nVars ≤ D.T.dep (D.top y) * φ.nVars := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- **Una cláusula que se cierra en `x` está en la bolsa de la cima de `x`.** -/
theorem clause_in_top (hb : Bounded φ) {c : Clause} (hc : c ∈ φ.clauses) {x : Nat} (hx : ClVar c x)
    (hle : ∀ z, ClVar c z → D.tdRank z ≤ D.tdRank x) {z : Nat} (hz : ClVar c z) :
    TBag D.bags (D.top x) z := by
  obtain ⟨t, ht⟩ := D.cover c hc
  have bv : ∀ {v}, ClVar c v → v < φ.nVars := fun {v} hv => by
    obtain ⟨b1, b2, b3⟩ := hb c hc
    rcases hv with rfl | rfl | rfl <;> assumption
  have hxt := ht x hx
  have hzt := ht z hz
  have ax := (D.anc_top _ t (Nat.le_refl _) hxt).1
  obtain ⟨az, hzz⟩ := D.anc_top _ t (Nat.le_refl _) hzt
  rcases D.T.anc_total ax az with h | h
  · -- la cima de `x` está por encima de la de `z`: misma profundidad, misma cima
    have hd := D.dep_le_of_rank (bv hz) (bv hx) (hle z hz)
    rw [D.anc_eq h hd]; exact hzz
  · exact D.bag_between _ t (Nat.le_refl _) hzt (D.top x) ax h

open Classical in
/-- **Anchura 2.** Toda fórmula con una descomposición de anchura ≤ 2 tiene un orden de anchura 2 de Freuder. -/
theorem width_two_of_tdec (hb : Bounded φ) (D : TDec φ) :
    (∀ y z, D.tdRank y = D.tdRank z → y = z) ∧ Width φ D.tdRank 2 := by
  refine ⟨D.tdRank_inj, fun x => ?_⟩
  by_cases hxN : x < φ.nVars
  · obtain ⟨t0, ht0⟩ := D.allv x hxN
    have hxtop := (D.anc_top _ t0 (Nat.le_refl _) ht0).2
    cases htop : D.top x with
    | cls j => rw [htop] at hxtop; exact hxtop.elim
    | var i =>
      rw [htop] at hxtop
      obtain ⟨tr, htr, hin⟩ := hxtop
      let L : List Nat := [tr.1, tr.2.1, tr.2.2]
      let Par := L.filter fun z => decide (D.tdRank z < D.tdRank x)
      have memP : ∀ {z}, z ∈ Par ↔ z ∈ L ∧ D.tdRank z < D.tdRank x := by
        intro z; simp only [Par, List.mem_filter, decide_eq_true_eq]
      refine ⟨Par, ?_, fun z hz => (memP.mp hz).2, fun c hc hcx hle z hz hzx => ?_⟩
      · -- `x` está en la bolsa y no pasa el filtro
        have hxx : ¬ D.tdRank x < D.tdRank x := Nat.lt_irrefl _
        have hxL : x ∈ L := by
          simp only [L, BIn] at hin ⊢
          rcases hin with e | e | e <;> simp [e]
        have := filter_len_lt (p := fun z => decide (D.tdRank z < D.tdRank x)) hxL (by simp [hxx])
        exact Nat.le_of_lt_succ this
      · have hbag := D.clause_in_top hb hc hcx hle hz
        rw [htop] at hbag
        obtain ⟨tr', htr', hin'⟩ := hbag
        rw [htr] at htr'
        cases htr'
        refine memP.mpr ⟨?_, ?_⟩
        · simp only [L, BIn] at hin' ⊢
          rcases hin' with e | e | e <;> simp [e]
        · have h1 := hle z hz
          have h2 : D.tdRank z ≠ D.tdRank x := fun e => hzx (D.tdRank_inj z x e)
          omega
  · refine ⟨[], by simp, by simp, fun c hc hcx _ _ _ _ => ?_⟩
    obtain ⟨b1, b2, b3⟩ := hb c hc
    exact absurd (by rcases hcx with rfl | rfl | rfl <;> assumption) hxN

/-- **Freuder en anchura ≤ 2.** Con una descomposición de anchura ≤ 2 y la consistencia fuerte 3, el lector en el
orden `tdRank` no retrocede, y toda asignación consistente en un prefijo se completa a una solución. -/
theorem freuder_td (hb : Bounded φ) (D : TDec φ) (hc : LocalCons φ 3) :
    DirExt φ D.tdRank ∧ ∀ (n : Nat) (a : Assign), ConsOn φ (fun z => D.tdRank z < n) a →
      ∃ b, Agree (fun z => D.tdRank z < n) a b ∧ Sat b φ := by
  obtain ⟨hinj, hw⟩ := width_two_of_tdec hb D
  have hd := freuder hinj hw hc
  refine ⟨hd, sat_of_dirExt (N := D.depB * φ.nVars) hd (fun c hc' z hz => ?_)⟩
  obtain ⟨b1, b2, b3⟩ := hb c hc'
  have hzN : z < φ.nVars := by rcases hz with rfl | rfl | rfl <;> assumption
  have h1 := D.dep_lt_depB hzN
  have h2 : (D.T.dep (D.top z) + 1) * φ.nVars ≤ D.depB * φ.nVars := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  unfold tdRank; simp only [hzN, if_true]
  omega

end TDec

end AbsSatBingo.Model
