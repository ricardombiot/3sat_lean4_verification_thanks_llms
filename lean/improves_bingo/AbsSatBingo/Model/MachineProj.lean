-- lean/improves_bingo/AbsSatBingo/Model/MachineProj.lean
import AbsSatBingo.Model.FreuderProj
import AbsSatBingo.Model.ForbidOnBagLines

/-!
# El enlace: lo que guarda la máquina en una ventana es la proyección de las soluciones

Cierra el puente w = 2 de `docs/reference/arxiv_teoremas_lector.md` §3. `FreuderProj.lean` demuestra que las
**proyecciones de las soluciones sobre las bolsas** (`ProjCons`) bastan al lector en el orden `tdRank`. Aquí:

* **`alive_iff_proj`** (toda fórmula, máquina exacta): en el estado final, un trozo `U` de lo que lee la ventana del
  paso `k` con los valores de `a` lo lleva un nodo vivo de alguna entrada si y solo si alguna solución lo usa.
  Una dirección es la exactitud (`Snd3`: todo nodo vivo es de una solución); la otra, que no se pierde ninguna
  solución (`comp_line`, `compLine_base`: la entrada de su clave lleva su rama).
* **`projCons_iff_machine`** (anchura ≤ 2): `ProjCons D V a` es exactamente «para cada bolsa `t`, todo trozo elegido
  lo lleva un nodo vivo en la ventana `tdCut t` de la acolchada `tdCnf φ D.bags`», sin hipótesis (la exactitud es
  `machineExactW_td`).
* **`reader_machine_td`**: juntando las dos con `reader_proj`, el lector que elige variable a variable en el orden
  `tdRank`, comprobando cada bolsa contra los nodos vivos de su ventana, llega sin retroceder a una solución de `φ`.

Con esto la ruta de Freuder da el resultado de anchura ≤ 2 por otro camino: **exactitud de la máquina en cada
ventana** + **conexión del árbol de bolsas**. Para anchura `k` lo segundo ya está (`reader_proj` no mira el tamaño de
la bolsa); lo primero pide una ventana que lea la bolsa entera.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Utils.Alias
open AbsSatBin.Cnf
open AbsSatBin.GraphMap.CnfMapBin
open AbsSatBin.GraphMap.CnfSelBin
open GPathB Driver Machine MachineOn

/-- La máquina final lleva, en el paso `k`, un nodo vivo cuyas asignaciones coinciden con `a` en `U`. -/
def MachHas (ψ : Cnf) (k : Int) (U : Nat → Prop) (a : Assign) : Prop :=
  ∃ kv ∈ runM .on ψ, ∃ q ∈ kv.2.alive, q.id.step = k ∧ ∃ s, pidOfAssign ψ s k = q ∧ Agree U a s

/-- **Lo vivo es lo que usan las soluciones** (máquina exacta): para todo trozo `U` de lo que lee la ventana del paso
`k`, lo lleva un nodo vivo si y solo si lo usa una solución. -/
theorem alive_iff_proj {ψ : Cnf} (hb : Bounded ψ) (hM : MachineExactW ψ) {k : Int} (hk0 : 0 ≤ k)
    (hkT : k < stepCount ψ) {U : Nat → Prop} (hU : ∀ z, U z → WR ψ k z) (a : Assign) :
    MachHas ψ k U a ↔ ∃ s, Sat s ψ ∧ Agree U a s := by
  have hpos := stepCount_pos ψ
  have hn : (((stepCount ψ - 1).toNat : Nat) : Int) + 1 = stepCount ψ := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  constructor
  · rintro ⟨kv, hkv, q, hq, hqk, s, hsq, hag⟩
    have hkv' : kv ∈ stepsM .on ψ (stepCount ψ - 1).toNat (initM .on ψ) := hkv
    have hsnd := (hM _ kv hkv').1
    obtain ⟨b, hbP, hbq, _⟩ := hsnd.1 q q (adj_refl _ _ hq)
    rw [hn] at hbP
    refine ⟨b, sat_of_validUpTo hbP.1, fun z hz => ?_⟩
    obtain ⟨k', hw, hz'⟩ := hU z hz
    have hpid : pidOfAssign ψ s k = pidOfAssign ψ b k := by rw [hsq, ← hqk, hbq]
    rw [hag z hz]
    exact var_of_pid_eq hpid hw hz'
  · rintro ⟨s, hs, hag⟩
    have hv : ValidUpTo ψ s (((stepCount ψ - 1).toNat : Nat) + 1 : Int) := validUpTo_of_sat hs _
    obtain ⟨_, g, hf, _⟩ := comp_line hb s (stepCount ψ - 1).toNat (by omega) hv
    have hmem := List.mem_of_find?_eq_some hf
    have hct := compLine_base hb (stepCount ψ - 1).toNat _ hmem s ⟨hv, by
      show selOfAssign ψ s (((stepCount ψ - 1).toNat : Nat) + 1 - 1) = selOfAssign ψ s ((stepCount ψ - 1).toNat : Nat)
      rw [Int.add_sub_cancel]⟩
    have hstep := ((lInvBase_steps ψ (stepCount ψ - 1).toNat).on _ hmem).1.step
    rw [hn] at hstep
    simp only at hct hstep
    exact ⟨_, hmem, pidOfAssign ψ s k, hct.1.alive k hk0 (by rw [hstep]; exact hkT),
      hct.1.step k hk0 (by rw [hstep]; exact hkT), s, rfl, hag⟩

namespace TDec

variable {φ : Cnf} (D : TDec φ)

/-- **`ProjCons` es lo que lleva la máquina** en las ventanas de las bolsas de la acolchada, sin hipótesis. -/
theorem projCons_iff_machine (hbd : Bounded φ) (V : Nat → Prop) (a : Assign) :
    D.ProjCons V a ↔ ∀ (t : Vx) (U : Nat → Prop), (∀ z, U z → TBag D.bags t z ∧ V z) →
      MachHas (tdCnf φ D.bags) (D.tdCut t) (fun z => ∃ v, z = 2 * v + 1 ∧ U v) (fun z => a (z / 2)) := by
  have hbψ := bounded_td hbd D.bnd
  have hM := GPathB.machineExactW_td hbd D
  -- un trozo de bolsa, en la acolchada: lo lee la ventana de su corte
  have hread : ∀ (t : Vx) (U : Nat → Prop), (∀ z, U z → TBag D.bags t z ∧ V z) →
      ∀ z, (∃ v, z = 2 * v + 1 ∧ U v) → WR (tdCnf φ D.bags) (D.tdCut t) z := by
    intro t U hU z ⟨v, hz, hv⟩
    rcases D.td_read t z ⟨v, hz, (hU v hv).1⟩ with h | h
    · exact h
    · simp only [PadFree] at h; omega
  have half : ∀ v : Nat, (2 * v + 1) / 2 = v := fun v => by omega
  -- las soluciones de la acolchada y las de `φ`, en un trozo
  have trans : ∀ (U : Nat → Prop),
      (∃ s, Sat s (tdCnf φ D.bags) ∧ Agree (fun z => ∃ v, z = 2 * v + 1 ∧ U v) (fun z => a (z / 2)) s) ↔
      ∃ s, Sat s φ ∧ Agree U a s := by
    intro U
    constructor
    · rintro ⟨s, hs, hag⟩
      refine ⟨fun v => s (2 * v + 1), (sat_td_iff s).mp hs, fun v hv => ?_⟩
      have := hag (2 * v + 1) ⟨v, rfl, hv⟩
      simp only [half] at this
      exact this
    · rintro ⟨s, hs, hag⟩
      refine ⟨fun z => s (z / 2), (sat_td_iff _).mpr (by simp only [half]; exact hs), ?_⟩
      rintro z ⟨v, rfl, hv⟩
      simp only [half]
      exact hag v hv
  constructor
  · intro hP t U hU
    exact (alive_iff_proj hbψ hM (D.tdCut_lo t) (D.tdCut_hi t) (hread t U hU) _).mpr
      ((trans U).mpr (hP t U hU))
  · intro hm t U hU
    exact (trans U).mp ((alive_iff_proj hbψ hM (D.tdCut_lo t) (D.tdCut_hi t) (hread t U hU) _).mp (hm t U hU))

/-- **El lector de Freuder sobre la máquina, anchura ≤ 2.** Si cada trozo de bolsa del prefijo `tdRank < n` lo lleva
un nodo vivo de la ventana de su bolsa, el prefijo se completa sin retroceder a una solución de `φ`. -/
theorem reader_machine_td (hbd : Bounded φ) (n : Nat) (a : Assign)
    (hm : ∀ (t : Vx) (U : Nat → Prop), (∀ z, U z → TBag D.bags t z ∧ D.tdRank z < n) →
      MachHas (tdCnf φ D.bags) (D.tdCut t) (fun z => ∃ v, z = 2 * v + 1 ∧ U v) (fun z => a (z / 2))) :
    ∃ b, Agree (fun z => D.tdRank z < n) a b ∧ Sat b φ :=
  D.reader_proj n a ((D.projCons_iff_machine hbd _ a).mpr hm)

end TDec

end AbsSatBingo.Model
