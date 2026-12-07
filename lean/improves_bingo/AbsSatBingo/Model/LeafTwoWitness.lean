-- lean/improves_bingo/AbsSatBingo/Model/LeafTwoWitness.lean
import AbsSatBingo.Model.SupportGraph

/-!
# Hojas del grafo de apoyos y H2′ (camino 5, siguiente paso)

## Paso 0: `dropRev` es la operación de la máquina

* **`foldl_killVertex_eq`**: matar una lista de vértices solo filtra los vivos y las aristas que los tocan.
* **`filterAll_eq_dropRev_victims`**: en un estado válido, `filterAll g [r]` es `dropRev g` con las víctimas de
  `filterRequire` (los ids de documento del paso de `r` que no son `r`), si hay alguna. Matiz del `dirty`: con la
  lista vacía, `filterRequire` deja el estado sin marcar y `filterAll g [r] = review g`, mientras que `dropRev g []`
  revisa siempre; por eso la condición «hay alguna víctima».
* **`filterAll_eq_dropRev`**: la misma igualdad con **los otros vivos del paso de `r`**, con `AliveDocs` y
  `EdgesAlive` (`SInvB` los da): las víctimas sin vida no cambian nada.

## Paso 1: la traducción

| | H2′ (`TwoWitnessF`, `PhantomAtW`) | hojas (`SuppG`, `famLeaf`) |
|---|---|---|
| objeto | un **trío** `(x, u, w)` Helly-fallido de una estructura cerrada `R` (ramas de `P0` por los tres y de `P` por cada pareja, ninguna de `P` por los tres): existe un **paso** `λ` en el que todo testigo común `s` alcanzable por `P` tiene una **cara** `(y, z, s)` fuera de `P0`; esa cara es un trío prohibido y la regla de tríos mata al trío | una **exigencia** del cierre `SecStruct` de un vivo `a` (pareja en el paso de `y`, padre/hijo de documento, padre/hijo común con un vecino) cuyo **único** testigo es `y` |
| «dos testigos» | dos **pasos**: el ancla `σ` (da las parejas, `pairs_of_anchor`) y `λ` (mata los tríos) | dos **vivos** en el mismo paso para la misma exigencia |
| conclusión | `PhantomFree`: toda pareja y todo trío permitido de `R` es de una rama de `P` (exactitud semántica, `Snd3`) | `closedOn_erase`: los demás vivos siguen cerrados sin `y` |
| modo | `:on` (`runM .on`, `reviewOn`, `filterAllOn`, tríos `Tf`); el mecanismo **es** la regla de tríos | `:off` (`run φ`, `review`, `filterAll`, `readG`); `trios = []` |
| estado | todas las líneas de la máquina `:on` (`MachineExactW`) y lo que lee el lector de ventanas (`WinReading`, pines de tres ids) | los visitados por `readG` desde un estado final y su familia (`DropFam`: `dropRev` y pines de un id) |
| fórmula | acolchada (`padCnf`, `tdCnf`); sin hipótesis ahí | cualquiera |

**No coinciden ni el modo ni el estado, y tampoco el objeto**: H2′ no dice que una exigencia tenga dos testigos;
dice que un trío fantasma muere por una cara en otro paso. Su consecuencia es la exactitud, que ya da al lector de
ventanas sin pasar por hojas (`reader_winNode_tree`, `reader_winNode_td_free`). Ver la elección de opción en el
resumen de la sesión.
-/

namespace AbsSatBingo.Model

open AbsSatBin.Utils.Alias

namespace GPathB

-- ============================================================
-- Paso 0
-- ============================================================

/-- El resultado de matar `l`, en una sola operación. -/
def killAll (g : GPathB) (l : List PathNodeId) : GPathB :=
  { g with
    alive := g.alive.filter (fun q => !l.contains q)
    edges := g.edges.filter (fun e => !l.any (fun x => touches x e)) }

/-- **Matar una lista de vértices** filtra los vivos y las aristas que tocan a alguno. -/
theorem foldl_killVertex_eq : ∀ (l : List PathNodeId) (g : GPathB), l.foldl killVertex g = killAll g l := by
  intro l
  induction l with
  | nil =>
    intro g
    cases g
    simp only [killAll, List.foldl_nil, List.contains_nil, List.any_nil, Bool.not_false]
    congr <;> exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons a as ih =>
    intro g
    rw [List.foldl_cons, ih]
    cases g
    simp only [killAll, killVertex, List.filter_filter, GPathB.mk.injEq, and_true, true_and]
    constructor
    · congr 1; funext q
      simp only [List.contains_cons, bne]
      cases q == a <;> cases as.contains q <;> rfl
    · congr 1; funext e
      simp only [List.any_cons]
      cases touches a e <;> cases as.any (fun x => touches x e) <;> rfl

/-- Las víctimas de `filterRequire g r`. -/
def victims (g : GPathB) (r : NodeId) : List PathNodeId :=
  ((g.line r.step).map (·.id)).filter (fun q => q.id != r)

/-- **Paso 0, con las víctimas de la máquina.** -/
theorem filterAll_eq_dropRev_victims {g : GPathB} {r : NodeId} (hv : g.isValid = true)
    (hne : victims g r ≠ []) : g.filterAll [r] = dropRev g (victims g r) := by
  unfold filterAll dropRev
  simp only [List.foldl_cons, List.foldl_nil, filterRequire, hv, if_true]
  congr 2
  have : (victims g r).isEmpty = false := by
    cases h : victims g r with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  unfold victims at this
  rw [this]
  simp

/-- Dos listas con los mismos vivos matan lo mismo, si las aristas son entre vivos. -/
theorem foldl_killVertex_congr {g : GPathB} (hea : EdgesAlive g) {l₁ l₂ : List PathNodeId}
    (h : ∀ q ∈ g.alive, q ∈ l₁ ↔ q ∈ l₂) : l₁.foldl killVertex g = l₂.foldl killVertex g := by
  have hc : ∀ q ∈ g.alive, l₁.contains q = l₂.contains q := by
    intro q hq
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem]
    exact h q hq
  rw [foldl_killVertex_eq, foldl_killVertex_eq]
  unfold killAll
  congr 1
  · apply List.filter_congr
    intro q hq
    rw [hc q hq]
  · apply List.filter_congr
    intro e he
    have hadj : g.Adj e.1 e.2 := (adj_iff g e.1 e.2).mpr (Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
    obtain ⟨h1, h2⟩ := hea _ _ hadj
    have key : ∀ l : List PathNodeId, l.any (fun x => touches x e) = (l.contains e.1 || l.contains e.2) := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        rw [List.any_cons, ih, List.contains_cons, List.contains_cons]
        show ((e.1 == a || e.2 == a) || _) = _
        generalize (e.1 == a) = b1
        generalize (e.2 == a) = b2
        generalize (as.contains e.1) = b3
        generalize (as.contains e.2) = b4
        cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl
    rw [key, key, hc _ h1, hc _ h2]

/-- Los otros vivos del paso de `r`. -/
def otherAlive (g : GPathB) (r : NodeId) : List PathNodeId :=
  g.alive.filter (fun s => s.id.step == r.step && s.id != r)

/-- **Paso 0.** En un estado válido con documentos y aristas entre vivos, fijar `r` es quitar los otros vivos de su
paso y revisar, si hay alguno. -/
theorem filterAll_eq_dropRev {g : GPathB} {r : NodeId} (hv : g.isValid = true) (hdocs : AliveDocs g)
    (hea : EdgesAlive g) (hex : otherAlive g r ≠ []) : g.filterAll [r] = dropRev g (otherAlive g r) := by
  have hmem : ∀ q ∈ g.alive, q ∈ victims g r ↔ q ∈ otherAlive g r := by
    intro q hq
    simp only [victims, otherAlive, List.mem_filter, List.mem_map, line, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨⟨n, hn, rfl⟩, hne⟩
      exact ⟨hq, hn.2, hne⟩
    · rintro ⟨_, hs, hne⟩
      obtain ⟨n, hn, rfl⟩ := hdocs q hq
      exact ⟨⟨n, ⟨hn, hs⟩, rfl⟩, hne⟩
  have hvne : victims g r ≠ [] := by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hex
    have hqa := (List.mem_filter.mp hq).1
    exact List.ne_nil_of_mem ((hmem q hqa).mpr hq)
  rw [filterAll_eq_dropRev_victims hv hvne]
  unfold dropRev
  rw [foldl_killVertex_congr hea hmem]

end GPathB

end AbsSatBingo.Model

/--
info: 'AbsSatBingo.Model.GPathB.filterAll_eq_dropRev' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms AbsSatBingo.Model.GPathB.filterAll_eq_dropRev
