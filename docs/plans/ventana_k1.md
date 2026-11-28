# Plan — la ventana de k+1 ids: el lector sin retroceso en anchura de árbol k

**Estado: plan, nada hecho.** 2026-11-28, rama `reader-window` (tras `60fe9b3`).

## 0. Por qué, en una frase

El puente `w = 2` (`FreuderTD`, `FreuderProj`, `MachineProj`) separó el resultado en dos piezas:

1. **conexión del árbol de bolsas ⇒ el lector de Freuder llega a una solución con las proyecciones de las soluciones
   sobre las bolsas** (`reader_proj`). **No usa el tamaño de la bolsa**: vale para cualquier anchura;
2. **lo que la máquina deja vivo en la ventana que lee una bolsa es esa proyección** (`alive_iff_proj`). Vale para toda
   fórmula con máquina exacta, pero solo habla de **lo que lee una ventana**, y la ventana lee 3 pasos.

Con bolsas de `k + 1` variables, la pieza 2 pide una ventana que lea la bolsa entera: **ventanas de `k + 1` ids**. Es un
cambio de la máquina; este plan dice dónde toca, cuánto cuesta y en qué orden hacerlo.

## 1. Dónde está fijado el 3

| sitio | qué hace el 3 | coste de cambiarlo |
|---|---|---|
| `PathNodeId` (`improves_bin/AbsSatBin/Utils/Alias.lean`; Julia `utils/alias.jl`) | `(id, parent_id, gparent_id)` | campo nuevo con default: barato (lección E1 del plan `ventana_id_3_lean.md`) |
| `shiftPid` / `shift_path_id` | `(gp, p, last) + d ↦ (p, last, d)` | una línea por lado; 24 + 38 ficheros Lean lo citan |
| `pidOfAssign` (`CnfSelBin.lean`) | la ventana de una rama: 3 valores | versión de `w` componentes; 9 + 57 ficheros |
| prohibición (`isProhibited`, `isL3`; Julia `prohibited_windows`) | una cláusula = 3 pasos seguidos = **una** ventana | con `w > 3`, prohibir por **sufijo de 3**; 44 + 53 ficheros |
| `InWin`, `WR` (`ForbidOnBlock`, `ForbidOnGluePeg`) | lo que lee la ventana: `k, k−1, k−2` | `k, …, k−w+1`; 5 ficheros |
| acolchado `tdCnf` (`ForbidOnBagPad`, `td_formula.py`) | lee `(a,b,c)` con `(a∨¬a∨b)(c∨¬c∨c)` | bloques que lean `k + 1` variables en `≤ w` pasos seguidos |
| Julia, total | `gparent_id` en 9 sitios de 3 ficheros | barato |

## 2. Decisión de diseño (recomendada)

**Ventana fija por ejecución, como parámetro, empezando por `w = 4` (anchura 3).**

* **Julia**: `WINDOW[]` ya existe (2 y 3). Generalizar `PathNodeId` a una historia de `w − 1` ids (tupla, no
  `Vector`, por el hash: el comentario de `alias.jl` midió ×15 con tipos anidados) y la prohibición por sufijo. El
  `WINDOW = 3` actual sigue siendo la regresión.
* **Lean**: no tocar la máquina de 3 ni sus teoremas. En la base, añadir un cuarto campo
  `g2parent_id : Option NodeId := none` (el `:= none` mantiene compilando todo lo escrito, como en E1). Escribir la
  máquina de 4 en **módulos nuevos** (`pidOfAssign4`, `shiftPid4`, prohibición por sufijo), con su propio espejo de
  `MachineExactW`. Así `machineExactW_td`, `reader_winNode_td_free` y todo `FreuderProj` siguen valiendo tal cual.
* **No** una lista de longitud `w` en Lean desde el principio: el plan de la ventana 3 descartó el parámetro porque
  `GPMP` es falso si se mezclan ventanas en un mismo estado, y obliga a arrastrar `w` por 300+ ficheros. Si `w = 4`
  sale, generalizar a lista es un segundo paso con la forma ya conocida.

**Riesgo nº 1, heredado del plan de la ventana 3**: el default silencioso (un `{ id, parent_id, gparent_id }` escrito a
mano que compila y significa ventana 3). Mitigación: el test que ese plan dejó sin hacer —recorrer un estado de `W = 4`
y comprobar que ningún nodo por encima del paso 2 tiene `g2parent_id = none`— va **antes** que cualquier prueba.

## 3. Fases

### V0 — medir en Julia (primero, y decide si sigue)

Sondas rápidas (3–6 instancias, con `--heap-size-hint` y corte por `Sys.maxrss`), en el mismo modo que modela Lean
(`:on`, `ForbidOn*`):

1. `WINDOW = 4` en Julia (historia de 3 ids, prohibición por sufijo). Regresión: con `WINDOW = 3` las salidas de
   `test_3sat/output_probes` no cambian.
2. Acolchado de bolsas de 4 (`td_formula.py` → bloques que lean 4 variables en 4 pasos seguidos; gemelo Julia).
   Instancias de anchura 3: un `K4` con orejas, una rejilla 3×n pequeña, y `clause_mix` con su descomposición.
3. Medir: veredicto y número de soluciones contra fuerza bruta; `probe_exactw.jl` (MachineExactW) con `W = 4`;
   `probe_reader_win.jl` (atascos); nodos, `peak_row`, segundos frente a `W = 3`.

**Criterio**: si MachineExactW con `W = 4` da 0 fallos en las acolchadas de anchura 3, se sigue a V1. Si falla, el
volcado del fallo dice si es la máquina o el acolchado.

### V1 — la base Lean y la máquina de 4

1. `g2parent_id := none` en `PathNodeId`; reparar usos posicionales y `PathNodeId.mk.injEq` (lista de E1).
2. `shiftPid4`, `pidOfAssign4`, prohibición por sufijo; `pidOfAssign4_not_prohibited` (donde entra `Sat`).
3. El test del default silencioso (riesgo nº 1).
4. La máquina de 4: `stepsM4`/`runM4` reutilizando `GPathB` y la revisión (que no miran la anchura del id, solo la
   igualdad de ids), con `lake build` verde y los `#print axioms` de siempre.

### V2 — exactitud en anchura 3

1. `InWin4`, `WR4`; `var_of_pid_eq4`.
2. `TDec4` (bolsas de 4) y `tdCnf4`; `satisfiable_td4`, `sat_td4_iff`.
3. `phantomAtW4_td4` y `machineExactW4_td4`: el espejo de `ForbidOnBagLines` (truco `BagsFirst`). Es la parte cara
   en ideas: las piezas `sep_three`/`PegF`/H2′ se usaron con ventanas de 3; hay que ver cuáles dependen de 3.

### V3 — cerrar con Freuder

`alive_iff_proj` se reescribe para la máquina de 4 sin ideas nuevas (exactitud + `comp_line`). `ProjCons` y
`reader_proj` no cambian: sus `TDec` se generalizan a bolsas de 4 (el árbol es el mismo). Resultado buscado:

> toda fórmula de anchura de árbol ≤ 3, acolchada, el lector de la máquina de 4 llega sin retroceder a una solución.

## 4. Coste esperado

* Ids por paso: hasta `2^w` historias distintas (en el bin map, dos nodos por paso de variable). Con `w = 4`, el
  doble que con `w = 3` en el peor caso; el 2 → 3 midió +0…+18 % de nodos y +5…+19 % de segundos.
* La revisión trabaja con parejas y tríos de nodos: su coste por paso crece con el cuadrado y el cubo de los nodos
  vivos, no con `w` directamente.
* Lean: V1 es mecánico pero largo (la lista de §1); V2 es donde está el trabajo de verdad.

## 5. Lo que este plan no promete

Que la máquina de 4 sea exacta en anchura 3: eso lo dice V0 midiendo y V2 demostrando. Y nada para anchura no
acotada: cada `k` es una ventana fija.
