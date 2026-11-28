-- lean/improves_bingo/AbsSatBingo/Model/FreuderProj.lean
import AbsSatBingo.Model.FreuderTD

/-!
# Puente w = 2, la otra mitad: las proyecciones de las soluciones sobre las bolsas bastan

`freuder_td` pide `LocalCons φ 3`, la consistencia fuerte 3 **de la fórmula**: toda pareja de variables, aunque sean
de bolsas distintas, se extiende a una tercera. Eso no lo da la máquina ni lo cumple una 3-CNF cualquiera. Lo que la
máquina exacta da (`machineExactW_td`: lo que guarda es lo que alguna solución usa) es otra cosa: **la proyección de
las soluciones sobre cada bolsa**.

Este módulo demuestra que esa información basta para el lector en el orden `tdRank`, con la forma de Freuder
(extensión direccional, un puesto cada vez):

* **`ProjCons D V a`**: para toda bolsa `t` y todo conjunto `U` de variables de `t` dentro de `V`, alguna solución
  de `φ` coincide con `a` en `U` (la proyección de las soluciones sobre los trozos de bolsa ya elegidos).
* **`projCons_ext`**: toda asignación con `ProjCons` en el prefijo `tdRank < n` se extiende un puesto sin cambiar el
  prefijo. El valor de la variable nueva `x` lo da una solución que coincide con el prefijo en la bolsa de la cima de
  `x`: toda bolsa que contiene `x` y solo variables ya elegidas está, en esas variables, dentro de esa bolsa
  (`bag_in_top`, la misma cuenta que `clause_in_top`).
* **`reader_proj`**: desde cualquier prefijo con `ProjCons` (en particular desde el vacío si `φ` es
  satisfacible, `projCons_zero`), el lector llega a una solución de `φ` sin retroceder.

La prueba **no usa el tamaño de la bolsa**: solo la conexión del subárbol de cada variable. El tamaño entra en lo que
queda: que lo que guarda la máquina en la ventana que lee la bolsa (`cut`) sea esa proyección. Con ventanas de tres y
bolsas de tres, `machineExactW_td` es esa exactitud; con bolsas de `k + 1` haría falta una ventana que las lea.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Cnf

variable {φ : Cnf}

namespace TDec

variable (D : TDec φ)

/-- Las variables de las bolsas son de la fórmula. -/
theorem bag_var_lt {t : Vx} {z : Nat} (h : TBag D.bags t z) : z < φ.nVars := by
  cases t with
  | cls _ => exact h.elim
  | var i =>
    obtain ⟨tr, htr, hin⟩ := h
    obtain ⟨b1, b2, b3⟩ := D.bnd tr (List.mem_of_getElem? htr)
    rcases hin with rfl | rfl | rfl <;> assumption

/-- Las variables de la fórmula tienen puesto por debajo de `depB * nVars`. -/
theorem rank_lt {z : Nat} (hz : z < φ.nVars) : D.tdRank z < D.depB * φ.nVars := by
  have h1 := D.dep_lt_depB hz
  have h2 : (D.T.dep (D.top z) + 1) * φ.nVars ≤ D.depB * φ.nVars := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  unfold tdRank; simp only [hz, if_true]
  omega

/-- **Una bolsa con `x` y `z`, con `z` antes que `x`: `z` está en la bolsa de la cima de `x`.** -/
theorem bag_in_top {t : Vx} {x z : Nat} (hxt : TBag D.bags t x) (hzt : TBag D.bags t z)
    (hle : D.tdRank z ≤ D.tdRank x) : TBag D.bags (D.top x) z := by
  have ax := (D.anc_top _ t (Nat.le_refl _) hxt).1
  obtain ⟨az, hzz⟩ := D.anc_top _ t (Nat.le_refl _) hzt
  rcases D.T.anc_total ax az with h | h
  · have hd := D.dep_le_of_rank (D.bag_var_lt hzt) (D.bag_var_lt hxt) hle
    rw [D.anc_eq h hd]; exact hzz
  · exact D.bag_between _ t (Nat.le_refl _) hzt (D.top x) ax h

/-- **Consistencia por proyecciones**: todo trozo de bolsa dentro de `V` lo usa, con los valores de `a`, alguna
solución de `φ`. -/
def ProjCons (V : Nat → Prop) (a : Assign) : Prop :=
  ∀ (t : Vx) (U : Nat → Prop), (∀ z, U z → TBag D.bags t z ∧ V z) → ∃ s, Sat s φ ∧ Agree U a s

/-- Desde el prefijo vacío, `ProjCons` es la satisfacibilidad. -/
theorem projCons_zero (hs : Satisfiable φ) (a : Assign) : D.ProjCons (fun z => D.tdRank z < 0) a := by
  intro t U hU
  obtain ⟨s, hs⟩ := hs
  exact ⟨s, hs, fun z hz => absurd (hU z hz).2 (Nat.not_lt_zero _)⟩

/-- **Un puesto más, sin retroceso.** -/
theorem projCons_ext (n : Nat) (a : Assign) (ha : D.ProjCons (fun z => D.tdRank z < n) a) :
    ∃ b, Agree (fun z => D.tdRank z < n) a b ∧ D.ProjCons (fun z => D.tdRank z < n + 1) b := by
  -- si el puesto `n` no es de una variable de alguna bolsa, nada cambia
  have keep : (∀ t z, TBag D.bags t z → D.tdRank z ≠ n) →
      ∃ b, Agree (fun z => D.tdRank z < n) a b ∧ D.ProjCons (fun z => D.tdRank z < n + 1) b := fun hno =>
    ⟨a, fun _ _ => rfl, fun t U hU => ha t U fun z hz => by
      obtain ⟨h1, h2⟩ := hU z hz
      have := hno t z h1
      exact ⟨h1, by omega⟩⟩
  by_cases hx : ∃ t x, TBag D.bags t x ∧ D.tdRank x = n
  · obtain ⟨t0, x, hxt0, rfl⟩ := hx
    -- una solución que coincide con el prefijo en la bolsa de la cima de `x`
    obtain ⟨s, hs, hag⟩ := ha (D.top x) (fun z => TBag D.bags (D.top x) z ∧ D.tdRank z < D.tdRank x)
      (fun z hz => hz)
    refine ⟨upd a x (s x), fun z hz => ?_, fun t U hU => ?_⟩
    · have : z ≠ x := fun e => by subst e; exact Nat.lt_irrefl _ hz
      simp [upd, this]
    · by_cases hxU : U x
      · -- el trozo contiene `x`: está en la bolsa de la cima de `x`, donde manda `s`
        refine ⟨s, hs, fun z hz => ?_⟩
        by_cases e : z = x
        · subst e; simp [upd]
        · obtain ⟨hzt, hzr⟩ := hU z hz
          have hxt := (hU x hxU).1
          have hne : D.tdRank z ≠ D.tdRank x := fun h => e (D.tdRank_inj z x h)
          have hlt : D.tdRank z < D.tdRank x := by omega
          have htop := D.bag_in_top hxt hzt (Nat.le_of_lt hlt)
          simp only [upd, e, if_false]
          exact hag z ⟨htop, hlt⟩
      · -- no lo contiene: está en el prefijo, donde `b = a`
        obtain ⟨s', hs', hag'⟩ := ha t U fun z hz => by
          obtain ⟨h1, h2⟩ := hU z hz
          have e : z ≠ x := fun e => hxU (e ▸ hz)
          have hne : D.tdRank z ≠ D.tdRank x := fun h => e (D.tdRank_inj z x h)
          exact ⟨h1, by omega⟩
        refine ⟨s', hs', fun z hz => ?_⟩
        have e : z ≠ x := fun e => hxU (e ▸ hz)
        simp only [upd, e, if_false]
        exact hag' z hz
  · exact keep fun t z hz e => hx ⟨t, z, hz, e⟩

/-- `m` puestos más. -/
theorem projCons_iter : ∀ (m n : Nat) (a : Assign), D.ProjCons (fun z => D.tdRank z < n) a →
    ∃ b, Agree (fun z => D.tdRank z < n) a b ∧ D.ProjCons (fun z => D.tdRank z < n + m) b := by
  intro m
  induction m with
  | zero => intro n a ha; exact ⟨a, fun _ _ => rfl, ha⟩
  | succ m ih =>
    intro n a ha
    obtain ⟨b, hab, hb⟩ := ih n a ha
    obtain ⟨b', hbb', hb'⟩ := D.projCons_ext (n + m) b hb
    refine ⟨b', fun z hz => (hab z hz).trans (hbb' z (by omega)), ?_⟩
    have : n + (m + 1) = n + m + 1 := by omega
    rw [this]; exact hb'

/-- **El lector con las proyecciones llega a una solución.** Desde todo prefijo de `tdRank` con `ProjCons`, eligiendo
cada variable por la proyección de su bolsa, se llega sin retroceder a una asignación que satisface `φ` y respeta el
prefijo. -/
theorem reader_proj (n : Nat) (a : Assign) (ha : D.ProjCons (fun z => D.tdRank z < n) a) :
    ∃ b, Agree (fun z => D.tdRank z < n) a b ∧ Sat b φ := by
  obtain ⟨b, hab, hpb⟩ := D.projCons_iter (D.depB * φ.nVars) n a ha
  refine ⟨b, hab, fun c hc => ?_⟩
  obtain ⟨t, ht⟩ := D.cover c hc
  obtain ⟨s, hs, hag⟩ := hpb t (ClVar c) fun z hz => by
    refine ⟨ht z hz, ?_⟩
    have := D.rank_lt (D.bag_var_lt (ht z hz))
    omega
  exact satClause_congr (a := s) (fun z hz => (hag z hz).symm) (hs c hc)

end TDec

end AbsSatBingo.Model
