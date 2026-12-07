-- lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean
import AbsSatBingo.Model.ForbidOnUnitFree
import AbsSatBingo.Model.Decode
import AbsSatBingo.Model.LiveDriver
import AbsSatBingo.Model.Struct

/-!
# El puente al lector original (`readG`, `:off`)

`ForbidOnUnitFree` cerró los pines `:on` (`pinOn`) sobre la máquina `:on`. El lector original (`readG`,
`readerVerdict`) es otro: corre sobre la máquina `:off` (`run φ`) y fija con `filterAll` (review `:off`).

**Por qué no hay puente directo.** El review `:on` es el `:off` más la regla de los tríos: el `:off` mata menos. Un pin
válido en `:off` no tiene por qué serlo en `:on`, y además los estados de partida son de máquinas distintas. Así que no
se traslada la validez de un modo al otro.

**La otra vía.** El lema 0 y el cierre (`fixedLit_of_derives`, `not_upConflict`, `sel_of_pinned`) no miran el modo:
piden un estado cerrado con `Snd φ (fun _ => True)` y `NoProhib`. Aquí se demuestra que la máquina `:off` y los estados
que visita el lector cumplen eso, con el mismo invariante de entrada `EntC` y la misma llegada (`entC_up`).

* `entC_filterOff`, `entC_join`, `cInvOff_steps`: el invariante en todas las líneas de `run φ`.
* `visInv`: los estados que visita el lector desde un estado final son cerrados (si son válidos), están dentro del
  estado final, fijan sus pines y llevan la rama de toda solución que cumple los pines.
* **`readerVerdict_sound`**: si el lector dice SAT, la fórmula es satisfacible. **Para toda fórmula.** El estado en que
  termina no tiene elección: fija todas las variables, y el lema 0 dice que esa asignación no falsea ninguna cláusula.
* **`noZombie_classUP`**: en `ClassUP`, ningún estado que visita el lector es un zombi.
* **`readerVerdict_iff_classUP`**, `readerVerdict_iff_horn`, `readerVerdict_iff_dualHorn`,
  `readerVerdict_iff_twoLike`: el lector original decide estas clases.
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
-- El filtro y el join `:off`
-- ============================================================

/-- **El filtro `:off` de un requisito conserva el invariante.** -/
theorem entC_filterOff {E : GPathB} {T : Int} {k : NodeId} {reqs : List NodeId} (hE : SInvB E)
    (hcs : E.current_step = T) (hvE : E.isValid = true) (hlen : reqs.length ≤ 1)
    (hrange : ∀ r ∈ reqs, 1 ≤ r.step ∧ r.step < T) (hT2 : 2 ≤ T ∨ E.dirty = false) (hC : EntC φ T k E)
    (hvY : (E.filterAll reqs).isValid = true) :
    Snd φ (fun a => SelE φ T k a ∧ ∀ r ∈ reqs, selOfAssign φ a r.step = r) (E.filterAll reqs) ∧
      PairCl (E.filterAll reqs) ∧ NoProhib φ (E.filterAll reqs) := by
  have hshape : reqs = [] ∨ ∃ r, reqs = [r] := by
    match reqs, hlen with
    | [], _ => exact Or.inl rfl
    | [r], _ => exact Or.inr ⟨r, rfl⟩
    | _ :: _ :: _, h => simp at h
  have hsh := (shrinks_filterAll E reqs).1
  have hnp : NoProhib φ (E.filterAll reqs) := fun x hx => hC.np x (hsh.alive x hx)
  have hmajE : ∀ a b c, SelE φ T k a → SelE φ T k b → SelE φ T k c → SelE φ T k (maj3 a b c) :=
    fun _ _ _ ha hb _ => maj_sel ha hb
  cases hd : (reqs.foldl filterRequire E).dirty
  · obtain ⟨e, hnv⟩ := foldl_clean reqs hd
    have hdE : E.dirty = false := by rw [e] at hd; exact hd
    have hY : E.filterAll reqs = E := by
      unfold filterAll review
      rw [e]
      exact reviewFuel_skip (by simp [hdE])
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
  · have h2 : 2 ≤ T := by
      rcases hT2 with h | h
      · exact h
      · rcases hshape with rfl | ⟨r, rfl⟩
        · simp only [List.foldl_nil] at hd; rw [h] at hd; cases hd
        · have := hrange r (List.mem_singleton_self _); omega
    have hiF : SInvB (reqs.foldl filterRequire E) := sInvB_foldl hE reqs
    have hcsF : (reqs.foldl filterRequire E).current_step = T := by
      rw [(shrinks_foldl filterRequire shrinks_filterRequire reqs E).1.step, hcs]
    have hcl : ClosedState (E.filterAll reqs) :=
      closedState_review hd hvY hiF.docs hiF.nodup hiF.below hiF.zero (by rw [hcsF]; exact h2)
    have hiY : SInvB (E.filterAll reqs) := sInvB_filterAll hE reqs
    refine ⟨fun x w hxw => ?_, pairCl_of_closed hcl hiY.edges, hnp⟩
    rcases hshape with rfl | ⟨r, rfl⟩
    · obtain ⟨a, ha, hx, hw⟩ := hC.snd x w (hsh.adj _ _ hxw)
      exact ⟨a, ⟨ha, fun r hr => absurd hr List.not_mem_nil⟩, hx, hw⟩
    · obtain ⟨hr1, hr2⟩ := hrange r (List.mem_singleton_self _)
      obtain ⟨hxa, hwa⟩ := hiY.edges x w hxw
      obtain ⟨s, hss, hxs, hws⟩ := hcl.pair (y := x) (w := w) ⟨hxa, hwa, hxw⟩ r.step (by omega)
        (by rw [hsh.step, hcs]; exact hr2)
      have hsid : s.id = r := pinned_filterAll_list hE.docs [r] hvY r (List.mem_singleton_self _) s hxs.2.1 hss
      obtain ⟨a, ha, hx, hw, hs⟩ := merge3 hmajE hC.snd (hsh.adj _ _ hxw) (hsh.adj _ _ hxs.2.2)
        (hsh.adj _ _ hws.2.2)
      refine ⟨a, ⟨ha, fun r' hr' => ?_⟩, hx, hw⟩
      rw [List.mem_singleton] at hr'; subst hr'
      have := congrArg PathNodeId.id hs
      rw [pid_id, hss] at this
      rw [this, hsid]

theorem entC_join {T : Int} {k : NodeId} {A B : GPathB} (hA : EntC φ T k A) (hB : EntC φ T k B)
    (hcs : A.current_step = B.current_step) : EntC φ T k (join A B) := by
  refine ⟨fun x w hxw => ?_, ?_, ?_⟩
  · rcases adj_join_cases hxw with h | h
    · exact hA.snd x w h
    · exact hB.snd x w h
  · intro x w hxw l h0 hl
    have hl' : l < A.current_step := hl
    rcases adj_join_cases hxw with h | h
    · obtain ⟨s, hss, h1, h2⟩ := hA.pair x w h l h0 hl'
      exact ⟨s, hss, adj_join_left h1, adj_join_left h2⟩
    · obtain ⟨s, hss, h1, h2⟩ := hB.pair x w h l h0 (by rw [← hcs]; exact hl')
      exact ⟨s, hss, adj_join_right h1, adj_join_right h2⟩
  · intro x hx
    rcases (alive_join A B x).mp hx with h | h
    · exact hA.np x h
    · exact hB.np x h

-- ============================================================
-- Todas las líneas de la máquina `:off`
-- ============================================================

theorem pid_zero (a : Assign) : pidOfAssign φ a 0 = { id := ⟨0, 0⟩, parent_id := none, gparent_id := none } := by
  simp [pidOfAssign, sel_fusion (φ := φ) (Or.inl (Int.le_refl 0))]

/-- **El invariante de las líneas `:off`**, con la contabilidad que hace falta para pasarlo. -/
def LInvOff (φ : Cnf) (T : Int) (line : Line) : Prop :=
  LineOk T line ∧ (line.map (·.1)).Nodup ∧
    ∀ kv ∈ line, EntC φ T kv.1 kv.2 ∧ SInvB kv.2 ∧ DocsAlive kv.2 ∧ (T = 1 → kv.2.dirty = false)

theorem lInvOff_init (φ : Cnf) : LInvOff φ 1 (init φ) := by
  have hl := (init_inv φ (fun _ => false)).1
  let d : NodeId := ⟨0, 0⟩
  have hi : SInvB (initSeed d "") := sInvB_up sInvB_empty (by rfl) (by decide)
  have hmem : (d, initSeed d "") ∈ init φ := by rw [init_eq]; exact List.mem_singleton_self _
  have hok := hl _ hmem
  have hsub : Sub (initSeed d "") (GPathB.empty.addNode d "" (fun _ => false)) :=
    sub_up_addNode (Z := GPathB.empty) (by rfl)
  have huniq : ∀ q ∈ (initSeed d "").alive, q = { id := ⟨0, 0⟩, parent_id := none, gparent_id := none } := by
    intro q hq
    have := hsub.alive q hq
    rw [seedRow_alive] at this
    exact List.mem_singleton.mp this
  refine ⟨hl, by rw [init_eq]; simp, ?_⟩
  rw [init_eq]; intro kv hkv; rw [List.mem_singleton] at hkv; subst hkv
  refine ⟨⟨fun x w hxw => ?_, fun x w hxw l h0 hl' => ?_, fun x hx => ?_⟩, hi,
    docsAlive_up (fun n hn => absurd hn List.not_mem_nil) hok.valid, fun _ => by rfl⟩
  · obtain ⟨hx, hw⟩ := hi.edges x w hxw
    refine ⟨fun _ => false, by unfold SelE; rw [show (1 : Int) - 1 = 0 by omega, sel_fusion (Or.inl (Int.le_refl 0))],
      ?_, ?_⟩
    · rw [huniq x hx]; exact pid_zero _
    · rw [huniq w hw]; exact pid_zero _
  · obtain ⟨hx, hw⟩ := hi.edges x w hxw
    have hstep : (initSeed d "").current_step = 1 := hok.step
    rw [hstep] at hl'
    have ex := huniq x hx
    have ew := huniq w hw
    refine ⟨x, by rw [ex]; show (0 : Int) = l; omega, adj_refl _ _ hx, ?_⟩
    rw [ew, ← ex]; exact adj_refl _ _ hx
  · rw [huniq x hx]
    have : ¬ midFusion φ < 0 := by unfold midFusion; omega
    simp [isProhibited, isL3, this]

/-- **El invariante en todas las líneas de la máquina `:off`**, sin hipótesis. -/
theorem lInvOff_steps (hb : Bounded φ) : ∀ n : Nat, LInvOff φ ((n : Int) + 1) (steps φ n (init φ)) := by
  intro n
  induction n with
  | zero => exact lInvOff_init φ
  | succ n ih =>
    obtain ⟨hl, hnd, hent⟩ := ih
    have hT : 1 ≤ (n : Int) + 1 := by omega
    have hst := Struct.lineStruct_steps hb n 1 (init φ) (init_inv φ (fun _ => false)).1 (Struct.lineStruct_init hb)
    have hkeys : ∀ kv ∈ steps φ n (init φ), kv.1 ∈ mapNodes φ ((n : Int) + 1 - 1) := by
      intro kv hkv
      have := (hst kv hkv).2
      rw [(hl kv hkv).key] at this; exact this
    have hlen := line_cases hnd hkeys
    have arr : ∀ kv ∈ steps φ n (init φ), ∀ d, Sends φ kv d →
        EntC φ ((n : Int) + 1 + 1) d (arrOf φ kv d) ∧ SInvB (arrOf φ kv d) ∧ DocsAlive (arrOf φ kv d) := by
      intro kv hkv d hs
      have hok := hl kv hkv
      obtain ⟨hC, hi, hda, hd1⟩ := hent kv hkv
      have hd : d.step = kv.2.current_step := by rw [sonsOfMap_step φ kv.1 d hs.1, hok.key, hok.step]; omega
      have hcsY : (kv.2.filterAll (reqOf φ d)).current_step = (n : Int) + 1 := by
        rw [(shrinks_filterAll _ _).1.step]; exact hok.step
      have hvY : (kv.2.filterAll (reqOf φ d)).isValid = true :=
        valid_of_up (d := d) (title := "") (forb := isProhibited φ) hs.2
      have hiY := sInvB_filterAll hi (reqOf φ d)
      have hdaY := docsAlive_filterAll hda (reqOf φ d) hvY
      have hdm : d ∈ mapNodes φ ((n : Int) + 1) := by
        have hk' : kv.1 ∈ mapNodes φ kv.1.step := (hst kv hkv).2
        have := sonsOfMap_subset φ kv.1 hk' d hs.1
        rw [hok.key, show (n : Int) + 1 - 1 + 1 = (n : Int) + 1 by omega] at this
        exact this
      have hT2 : 2 ≤ (n : Int) + 1 ∨ kv.2.dirty = false := by
        cases n with
        | zero => right; exact hd1 rfl
        | succ m => left; omega
      obtain ⟨sY, pY, npY⟩ := entC_filterOff hi hok.step hok.valid (reqOf_length_le_one φ d)
        (fun r hr => by have := reqOf_range hb r hr; rw [hd, hok.step] at this; exact this) hT2 hC hvY
      have hdY : d.step = (kv.2.filterAll (reqOf φ d)).current_step := by rw [hcsY, hd, hok.step]
      refine ⟨entC_up hb hiY hcsY hT hvY hdaY hs.1 hdm sY pY npY hs.2,
        sInvB_up hiY hdY (by rw [hdY, hcsY]; omega), docsAlive_up hdaY hs.2⟩
    rw [steps_succ, show ((n + 1 : Nat) : Int) + 1 = (n : Int) + 1 + 1 by push_cast; omega]
    refine ⟨lineOk_advance hl, advance_nodup φ _, fun E hE => ?_⟩
    have hT1 : ¬ ((n : Int) + 1 + 1 = 1) := by omega
    rcases entry_shape (fun _ => botF) hlen hnd hE with ⟨kv, hkv, hs, he, _⟩ | ⟨a, ha, b, hb', _, hsa, hsb, he, _⟩
    · rw [he]
      obtain ⟨h1, h2, h3⟩ := arr kv hkv E.1 hs
      exact ⟨h1, h2, h3, fun h => absurd h hT1⟩
    · rw [he]
      obtain ⟨ea, ia, da⟩ := arr a ha E.1 hsa
      obtain ⟨eb, ib, db⟩ := arr b hb' E.1 hsb
      unfold doJoin
      split
      · rename_i hok
        have hcs : (arrOf φ a E.1).current_step = (arrOf φ b E.1).current_step := by
          unfold okJoin at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.1.1
        exact ⟨entC_join ea eb hcs, sInvB_join ia ib hcs, docsAlive_join da db, fun h => absurd h hT1⟩
      · exact ⟨ea, ia, da, fun h => absurd h hT1⟩

/-- Lo que se sabe sin hipótesis de un estado final de la máquina `:off`. -/
theorem final_off (hb : Bounded φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ) :
    EntC φ (stepCount φ) kv.1 kv.2 ∧ SInvB kv.2 ∧ kv.2.current_step = stepCount φ ∧
      (∀ a, Sat a φ → Carried kv.2 (pidOfAssign φ a)) := by
  have hpos := stepCount_pos φ
  have hn : (((stepCount φ - 1).toNat : Nat) : Int) + 1 = stepCount φ := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  have hkv' : kv ∈ steps φ (stepCount φ - 1).toNat (init φ) := hkv
  obtain ⟨hl, hnd, hent⟩ := lInvOff_steps hb (stepCount φ - 1).toNat
  rw [hn] at hl hent
  obtain ⟨hC, hi, _, _⟩ := hent kv hkv'
  refine ⟨hC, hi, (hl kv hkv').step, fun a ha => ?_⟩
  obtain ⟨g, hf, hc, _⟩ := run_carries φ hb a ha
  -- la entrada de la clave de `a` es `kv`: la línea final tiene una sola clave
  have hst := Struct.lineStruct_steps hb _ 1 (init φ) (init_inv φ (fun _ => false)).1 (Struct.lineStruct_init hb) kv hkv'
  have hkey : kv.1 = selOfAssign φ a (stepCount φ - 1) := by
    have hk := hst.2
    rw [(hl kv hkv').key] at hk
    have htop : stepCount φ - 1 = fusionTop φ := by simp only [stepCount, fusionTop]; omega
    rw [htop] at hk ⊢
    rw [mapNodes_fusion φ _ (Or.inr (Or.inr ⟨Int.le_refl _, by simp only [fusionTop, stepCount]; omega⟩))] at hk
    rw [List.mem_singleton.mp hk, sel_fusion (Or.inr (Or.inr (Int.le_refl _)))]
  have hlk := lookup_of_mem hnd hkv'
  unfold lookup at hlk
  have hf' : (steps φ (stepCount φ - 1).toNat (init φ)).find? (fun x => x.1 == kv.1) =
      some (selOfAssign φ a (stepCount φ - 1), g) := by rw [hkey]; exact hf
  rw [hf'] at hlk
  simp only [Option.map_some, Option.some.injEq] at hlk
  rw [← hlk]; exact hc

-- ============================================================
-- Los estados que visita el lector
-- ============================================================

/-- **Lo que cumple un estado que visita el lector**, desde un estado final `g₀`. -/
structure VisInv (φ : Cnf) (g₀ h : GPathB) : Prop where
  inv    : SInvB h
  sub    : Sub h g₀
  closed : h.isValid = true → ClosedState h
  pins   : ∃ R : List NodeId, (h.isValid = true → ∀ r ∈ R, ∀ s ∈ h.alive, s.id.step = r.step → s.id = r) ∧
    ∀ a, Sat a φ → (∀ r ∈ R, Agrees g₀.current_step (pidOfAssign φ a) r) → Carried h (pidOfAssign φ a)

theorem visInv {g₀ : GPathB} (hi : SInvB g₀) (hcs2 : 2 ≤ g₀.current_step)
    (hcomp : ∀ a, Sat a φ → Carried g₀ (pidOfAssign φ a)) {h : GPathB} (hv : Visited g₀ h) : VisInv φ g₀ h := by
  induction hv with
  | start =>
    have hiD := sInvB_dirty hi true
    refine ⟨sInvB_review hiD, (shrinks_review _).1.trans (shrinks_dirty g₀ true).1, fun hvv => ?_,
      ⟨[], fun _ r hr => absurd hr List.not_mem_nil, fun a ha _ => carried_review (carried_dirty (hcomp a ha) _)⟩⟩
    exact closedState_review rfl hvv hiD.docs hiD.nodup hiD.below hiD.zero hcs2
  | @pin h q _ ih =>
    obtain ⟨ihi, ihs, ihc, R, ihp, ihr⟩ := ih
    have hsh := (shrinks_filterAll h [q.id]).1
    have hcsh : h.current_step = g₀.current_step := ihs.step
    refine ⟨sInvB_filterAll ihi [q.id], hsh.trans ihs, fun hvv => ?_, ⟨R ++ [q.id], fun hvv => ?_, fun a ha hag => ?_⟩⟩
    · cases hd : ([q.id].foldl filterRequire h).dirty
      · obtain ⟨e, _⟩ := foldl_clean [q.id] hd
        have hdh : h.dirty = false := by rw [e] at hd; exact hd
        have hY : h.filterAll [q.id] = h := by
          unfold filterAll review; rw [e]; exact reviewFuel_skip (by simp [hdh])
        rw [hY] at hvv ⊢; exact ihc hvv
      · have hiF : SInvB ([q.id].foldl filterRequire h) := sInvB_foldl ihi [q.id]
        have hcsF : ([q.id].foldl filterRequire h).current_step = g₀.current_step := by
          rw [(shrinks_foldl filterRequire shrinks_filterRequire [q.id] h).1.step, hcsh]
        exact closedState_review hd hvv hiF.docs hiF.nodup hiF.below hiF.zero (by rw [hcsF]; exact hcs2)
    · intro r hr s hs hss
      rcases List.mem_append.mp hr with h' | h'
      · exact ihp (isValid_of_sub hsh hvv) r h' s (hsh.alive s hs) hss
      · exact pinned_filterAll_list ihi.docs [q.id] hvv r h' s hs hss
    · have hc := ihr a ha (fun r hr => hag r (List.mem_append_left _ hr))
      exact carried_filterAll hc [q.id] (fun r hr => by
        rw [hcsh]; exact hag r (List.mem_append_right _ hr))

-- ============================================================
-- El lector original: sin zombis en la clase, y siempre sólido
-- ============================================================

/-- **En `ClassUP`, ningún estado que visita el lector original es un zombi.** -/
theorem noZombie_classUP (hb : Bounded φ) (hC : ClassUP φ) {kv : NodeId × GPathB} (hkv : kv ∈ run φ)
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
    (not_upConflict hb hcsh hcoh hcl hnp hv (fun _ h => h.1) (fun _ h => h.2))
  refine ⟨_, hcar a hsat (fun r hr h0 hlt => ?_)⟩
  rw [pid_id]
  exact sel_of_pinned hb hcoh hcl hv h0 (by rw [hsub.step]; exact hlt) (hpin hv r hr) (fun l h1 h2 => hL l ⟨h1, h2⟩)

/-- Cuando el lector termina, el estado no tiene elección en ningún paso. -/
theorem readLoop_noChoice : ∀ (n : Nat) (g h : GPathB), readLoop n g = some h → hasChoice h = false := by
  intro n
  induction n with
  | zero =>
    intro g h hr
    simp only [readLoop] at hr
    split at hr
    · cases hr
    · rename_i hc; cases hr; simpa using hc
  | succ n ih =>
    intro g h hr
    simp only [readLoop] at hr
    split at hr
    · rename_i hf
      cases hr
      unfold hasChoice
      unfold firstChoice at hf
      exact List.any_eq_false.mpr (fun k hk => by simpa using List.find?_eq_none.mp hf k hk)
    · split at hr
      · cases hr
      · exact ih _ h hr

/-- **Un estado sin elección, cerrado, con parejas en ramas de asignaciones y sin vivos prohibidos, que es válido,
da una solución**: fija todas las variables, y por el lema 0 esa asignación no falsea ninguna cláusula. -/
theorem sat_of_noChoice (hb : Bounded φ) {g : GPathB} (hcs : g.current_step = stepCount φ)
    (hcoh : Snd φ (fun _ => True) g) (hcl : ClosedState g) (hnp : NoProhib φ g) (hv : g.isValid = true)
    (hnc : hasChoice g = false) : Satisfiable φ := by
  classical
  let a : Assign := fun v => decide (∃ x ∈ g.alive, x.id.step = varStep v ∧ x.id.index = 1)
  -- toda variable queda fijada al valor de `a`
  have hfix : ∀ v, v < φ.nVars → FixedLit g ⟨v, a v⟩ := by
    intro v hv' x hx hxs
    show x.id.index = bit (a v)
    obtain ⟨b, -, hbx, -⟩ := hcoh x x (adj_refl _ _ hx)
    rw [hxs] at hbx
    have hxi := index_of_pid_var hv' hbx
    have hsame : ∀ y ∈ g.alive, y.id.step = varStep v → y.id = x.id := by
      intro y hy hys
      have hmem : varStep v ∈ intRange 0 (g.current_step - 1) :=
        mem_intRange (by simp only [varStep]; omega) (by rw [hcs]; simp only [varStep, stepCount]; omega)
      have hck : choiceAt g (varStep v) = false := by
        unfold hasChoice at hnc
        exact (Bool.not_eq_true _).mp (List.any_eq_false.mp hnc _ hmem)
      unfold choiceAt at hck
      have h1 := (Bool.not_eq_true _).mp (List.any_eq_false.mp hck y (List.mem_filter.mpr ⟨hy, by simp [hys]⟩))
      have h2 := List.any_eq_false.mp h1 x (List.mem_filter.mpr ⟨hx, by simp [hxs]⟩)
      simpa using h2
    cases hav : a v
    · have : ¬ ∃ y ∈ g.alive, y.id.step = varStep v ∧ y.id.index = 1 := by simpa [a] using hav
      rw [hxi]
      cases hbv : b v
      · rfl
      · exact absurd ⟨x, hx, hxs, by rw [hxi, hbv]; rfl⟩ this
    · have : ∃ y ∈ g.alive, y.id.step = varStep v ∧ y.id.index = 1 := by simpa [a] using hav
      obtain ⟨y, hy, hys, hyi⟩ := this
      rw [← hsame y hy hys, hyi]; rfl
  refine ⟨a, fun c hc => Classical.byContradiction fun hsat => ?_⟩
  simp only [SatClause, not_or, Bool.not_eq_true] at hsat
  have hcb := hb c hc
  have hneg : ∀ l ∈ lits c, litVal a l = false → FixedLit g (litNeg l) := by
    intro l hl hf
    have hlv := lits_bounded hcb l hl
    have e : a l.v = !l.pos := by
      obtain ⟨v, p⟩ := l
      cases p <;> cases hav : a v <;> simp_all [litVal]
    have := hfix l.v hlv
    rw [e] at this
    exact this
  have hf : ∀ l ∈ lits c, litVal a l = false := by
    intro l hl
    simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hsat.1
    · exact hsat.2.1
    · exact hsat.2.2
  have hbase : ∀ l' ∈ lits c, Derives φ (fun l => FixedLit g l ∧ l.v < φ.nVars) (litNeg l') := fun l' hl' =>
    Derives.base ⟨hneg l' hl' (hf l' hl'), by rw [litNeg_v]; exact lits_bounded hcb l' hl'⟩
  have h1 : c.l1 ∈ lits c := by simp [lits]
  exact not_upConflict hb hcs hcoh hcl hnp hv (fun _ h => h.1) (fun _ h => h.2)
    ⟨c.l1, Derives.unit hc h1 (fun l' hl' _ => hbase l' hl'), hbase c.l1 h1⟩

/-- **El lector original es sólido, para toda fórmula**: si dice SAT, la fórmula es satisfacible. -/
theorem readerVerdict_sound (hb : Bounded φ) (h : readerVerdict φ = true) : Satisfiable φ := by
  unfold readerVerdict at h
  obtain ⟨kv, hkv, hs⟩ := List.any_eq_true.mp h
  unfold readG at hs
  dsimp only at hs
  split at hs
  · rename_i hv
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hvis, hval⟩ := Decode.readLoop_visited kv.2 _ _ res Visited.start hv hres
    have hnc := readLoop_noChoice _ _ res hres
    obtain ⟨hE, hi, hcs, hcomp⟩ := final_off hb hkv
    have hcs2 : 2 ≤ kv.2.current_step := by rw [hcs]; simp only [stepCount]; omega
    obtain ⟨_, hsub, hcl, _⟩ := visInv hi hcs2 hcomp hvis
    exact sat_of_noChoice hb (hsub.step.trans hcs)
      (fun x w hxw => by obtain ⟨a, _, h1, h2⟩ := hE.snd x w (hsub.adj _ _ hxw); exact ⟨a, trivial, h1, h2⟩)
      (hcl hval) (fun x hx => hE.np x (hsub.alive x hx)) hval hnc
  · cases hs

/-- **El lector original decide toda clase `ClassUP`.** -/
theorem readerVerdict_iff_classUP (hb : Bounded φ) (hC : ClassUP φ) :
    readerVerdict φ = true ↔ Satisfiable φ :=
  ⟨readerVerdict_sound hb, fun hs => readerVerdict_of_sat_noZombie φ hb hs
    (fun _ hkv _ hvis => noZombie_classUP hb hC hkv hvis)⟩

theorem readerVerdict_iff_horn (hb : Bounded φ) (hh : Horn φ) : readerVerdict φ = true ↔ Satisfiable φ :=
  readerVerdict_iff_classUP hb (classUP_horn hh)

theorem readerVerdict_iff_dualHorn (hb : Bounded φ) (hh : DualHorn φ) : readerVerdict φ = true ↔ Satisfiable φ :=
  readerVerdict_iff_classUP hb (classUP_dualHorn hh)

/-- **2-SAT**: el lector original decide (la completitud por la clase, que pide la solución; la solidez es la
general). -/
theorem readerVerdict_iff_twoLike (hb : Bounded φ) (h2 : TwoLike φ) : readerVerdict φ = true ↔ Satisfiable φ :=
  ⟨readerVerdict_sound hb, fun hs => readerVerdict_of_sat_noZombie φ hb hs
    (fun _ hkv _ hvis => noZombie_classUP hb (classUP_twoLike h2 hs) hkv hvis)⟩

end GPathB

-- ============================================================
-- Guardas de axiomas
-- ============================================================

/--
info: 'AbsSatBingo.Model.GPathB.lInvOff_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.lInvOff_steps

/--
info: 'AbsSatBingo.Model.GPathB.noZombie_classUP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.noZombie_classUP

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_sound

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_iff_classUP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_iff_classUP

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_iff_horn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_iff_horn

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_iff_dualHorn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_iff_dualHorn

/--
info: 'AbsSatBingo.Model.GPathB.readerVerdict_iff_twoLike' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GPathB.readerVerdict_iff_twoLike

end AbsSatBingo.Model
