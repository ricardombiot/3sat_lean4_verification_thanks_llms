# Caminos pendientes: que el paso k+1 tenga nodos de caminos solución

**Estado: camino 1 cerrado (el lector original decide Horn, dual-Horn y 2-SAT sin hipótesis; es sólido siempre);
2: el lector original decide anchura de árbol ≤ 2 sin acolchado (`readerVerdict_iff_of_tdec`); 5: aparcado (pasos 1–3 hechos; la hoja de un vivo no separa zombis); 3, 4, 6 pendientes.** Creado 2026-12-07, rama `reader-window` (tras `9c310c3`); §1 actualizado tras `f579343`.

## 0. El hueco, en una frase

Se quiere que **todo pin que el review deja válido conserve alguna solución**
([`PinKeeps`](../../lean/improves_bingo/AbsSatBingo/Model/ReaderStuck.lean#L50)); con eso el lector termina
([`readG_isSome_of_pinKeeps`](../../lean/improves_bingo/AbsSatBingo/Model/ReaderStuck.lean#L206)).

Lo que da el review es **consistencia local**: cada nodo y arista tiene apoyo en cada paso, pero los apoyos pueden
venir de caminos distintos. Por eso «válido» no implica «lleva una camarilla». Un estado válido sin camarilla es un
zombi ([`NoZombie`](../../lean/improves_bingo/AbsSatBingo/Model/Reader.lean#L247)), y un atasco es siempre un zombi
([`not_carried_of_stuck`](../../lean/improves_bingo/AbsSatBingo/Model/ReaderStuck.lean#L115)). Hay además un primer
pin que pierde todas las soluciones
([`exists_pinLoss_of_readG_none`](../../lean/improves_bingo/AbsSatBingo/Model/ReaderStuck.lean#L216)).

Hasta hoy el hueco se ha cerrado **por la estructura** de la fórmula: cadenas, árboles acolchados y anchura ≤ 2 con
`tdCnf`, ciclos incluidos
([`machineExactW_td`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnBagLines.lean#L220),
[`reader_winNode_td_free`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnBagLines.lean#L231),
[`reader_machine_td`](../../lean/improves_bingo/AbsSatBingo/Model/MachineProj.lean#L113)). La anchura k sigue ese
mismo eje con ventanas de k+1 ([`ventana_k1.md`](ventana_k1.md)).

Este documento recoge **otras seis formas** de cerrar el paso k → k+1. Todas usan la misma plantilla: idea, por qué
lo cerraría, qué hay ya, primer lema, riesgo, sonda barata y coste. Las sondas siguen las reglas de siempre: 3–6
fórmulas con `clause_mix`, `--heap-size-hint` y corte por `Sys.maxrss`, en el modo `:on`, que es el que modela Lean.

---

## 1. Clases por lenguaje: 2-SAT y Horn

> **Avance (2026-12-07).** Todo en
> [`ForbidOnUnit.lean`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean) (`39e878c`, sin `sorry`,
> axiomas estándar) y sonda `julia/improves_bingo/test_3sat/probe_lang_up.jl` (`f59130c`).
>
> * **(a)+(b) en un solo enunciado**: [`ClassUP`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean#L62)
>   (para todo conjunto de unitarios, si la propagación no llega a un par contrario, hay solución que los cumple).
>   [`classUP_horn`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean#L114) (modelo mínimo) y
>   [`classUP_twoLike`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean#L170) (2-SAT satisfacible; no
>   hizo falta la consistencia de caminos).
> * **Lema 0, en cualquier orden**:
>   [`fixedLit_of_derives`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean#L302) y
>   [`not_upConflict`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean#L341), para estados cerrados con
>   `Coh` (`Snd φ (fun _ => True)`) y `NoProhib`. El riesgo del orden no se materializó.
> * **Cierre**: [`pinKeepsOn_of_class`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean#L489) (en
>   `ClassUP`, todo conjunto de pines que `pinOn` deja válido conserva una solución y el estado la lleva);
>   [`pinKeepsOn_twoLike`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean#L510) **sin hipótesis**;
>   [`pinKeepsOn_horn`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnit.lean#L502) con `Coh` y `NoProhib`
>   como hipótesis.
> * **Medida** (12 ejecuciones: rejilla 2-SAT, ciclo de implicaciones con cuerdas SAT/UNSAT, rejilla Horn SAT/UNSAT,
>   `clause_mix`; orden natural y al revés; pico 473 MB, 513 s): veredictos exactos en las 12, lector por ventanas
>   48/48, 632 estados válidos (100 con un literal fijado, 484 con dos), **0 fallos** de Lema 0, cierre por
>   propagación, `Coh`, `NoProhib` y pines que pierden soluciones. Las 4 insatisfacibles las descarta ya la máquina:
>   no prueban el Lema 0.
> * **Corrección a la versión anterior de este documento**: 2-SAT no estaba vacío; el lector `:on` ya estaba cerrado
>   sin hipótesis por la mayoría
>   ([`reader_on_twoLike`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnRead.lean#L181)). Lo nuevo en 2-SAT es
>   la vía por autorreducción, que es la que sirve para Horn.
>
> **Segunda tanda (2026-12-07): cerrado.**
>
> * **Horn sin hipótesis** ([`ForbidOnUnitFree.lean`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitFree.lean),
>   `68d108f`). No hizo falta el semirretículo: la familia del invariante (`SelE`) solo pide la clave de la entrada,
>   así que es cerrada por mayoría en **cualquier** fórmula, y el «filtro sin víctimas» lo cierra `PairCl` (toda pareja
>   de vecinos tiene un vecino común en cada paso) en lugar de la completitud. Invariante
>   [`EntC`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitFree.lean#L115) por filtro, llegada y unión
>   ([`cInv_steps`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitFree.lean#L554));
>   [`coh_final`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitFree.lean#L611): `Coh` y `NoProhib` en todo
>   estado final de `runM .on`, **para toda fórmula**;
>   [`pinKeepsOn_classUP`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitFree.lean#L624),
>   [`pinKeepsOn_horn_free`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitFree.lean#L630),
>   [`classUP_dualHorn`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitFree.lean#L50).
> * **Lector original** ([`ForbidOnUnitOff.lean`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean),
>   `f579343`). No hay puente directo `:on` → `:off` (la validez no se traslada; `readG` corre sobre `run φ`); en su
>   lugar, el mismo invariante en la máquina `:off`
>   ([`lInvOff_steps`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean#L184)) y en los estados que
>   visita el lector ([`visInv`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean#L283)), y el Lema 0,
>   que no mira el modo.
>   [`noZombie_classUP`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean#L319): en `ClassUP` no hay
>   zombis visitados.
>   [`readerVerdict_sound`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean#L419): **si el lector
>   dice SAT, la fórmula es satisfacible, para toda fórmula**.
>   [`readerVerdict_iff_classUP`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean#L438),
>   [`_horn`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean#L443),
>   [`_dualHorn`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean#L446),
>   [`_twoLike`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnUnitOff.lean#L451): el lector original decide
>   esas clases sin hipótesis. Axiomas: `propext`, `Classical.choice`, `Quot.sound`.
> * **Medida** (parcial al escribir esto): invariante `:on` en 9/16 ejecuciones, 889 entradas, 1306 filtrados (830 sin
>   víctimas), 0 fallos; `:off` pendiente. Pin `:on` frente a `:off`: 249 pines, misma validez en los 249, `:off`
>   nunca deja más vivos.
>
> **Qué cambia para el resto del documento.** Con `readerVerdict_sound` para toda fórmula, **el hueco del lector es
> solo la completitud**: en cualquier clase nueva basta `NoZombie` en los estados visitados, y `ClassUP` la da sin más
> trabajo de máquina (p. ej. Horn renombrable). Los caminos 2–5 pueden apuntar directamente a `NoZombie`/`ClassUP`.
>
> **Abierto aquí:** cifras finales de las sondas `probe_lang_inv.jl` (`:on` y `:off`) y `probe_lang_modes.jl`;
> Horn renombrable como siguiente instancia de `ClassUP`.

**Idea.** Cambiar de eje: en lugar de restringir la forma del grafo, restringir el **tipo de cláusula**. En 2-SAT y en
Horn, la consistencia local ya decide la satisfacibilidad, tenga el grafo la forma que tenga.

**Por qué cerraría el paso.** El argumento es de **autorreducción**, no de invariante paso a paso. Para una clase C:

- (a) en C, «review válido» ⇒ satisfacible;
- (b) C es cerrada bajo pines: fijar un nodo equivale a añadir literales unitarios, y 2-SAT y Horn siguen siendo
  2-SAT y Horn con unitarios.

Con (a) y (b), un pin que deja el estado válido deja una fórmula de C localmente consistente, que es satisfacible. Así
sale `PinKeeps` directamente. Sería la primera clase **sin cota de anchura**.

**Matiz a no perder.** Horn tiene anchura 1 pero **no anchura estricta** (Feder–Vardi): no es cierto que todo lo que
el review guarda se extienda a una solución (la «sensibilidad» de Barto et al., la forma estándar de
[`PhantomAtW`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnWeak.lean#L57)). Por eso, en Horn, el argumento
tiene que pasar por (a)+(b) y no por la exactitud de la máquina. 2-SAT tiene polimorfismo de mayoría (anchura
estricta 2) y vale por las dos vías.
[`arxiv_teoremas_lector.md`](../reference/arxiv_teoremas_lector.md) ya registra que 3-SAT entero no tiene casi-unánime:
este camino trabaja **por debajo** de 3-SAT, clase a clase por lenguaje, igual que el otro eje va clase a clase por
estructura.

**Qué hay ya.** Nada sobre 2-SAT ni Horn en `lean/improves_bingo`. Cuidado con el nombre: en la máquina, «UP» es el
paso de actualización (`topCT_upOn` en `ForbidOnNoPin.lean`; la copia del gpath en cada UP de `sat_machine.jl`), **no**
la propagación unitaria. El lema 0 de abajo es nuevo.

**Primer lema.**

- **Lema 0** (review ⊇ propagación unitaria): si la propagación unitaria de φ fija `x := b`, ningún nodo vivo tras el
  review lleva `x := ¬b`; y si la propagación deriva la cláusula vacía, el estado no es válido. Debe valer **para
  cualquier orden de variables**, porque la máquina prohíbe por ventanas de pasos seguidos en un orden fijado.
- **Lema 1 (Horn)**: Lema 0 + (a) para Horn: estado válido ⇒ la asignación «todo falso salvo lo forzado» es solución.
- **Lema 2 (2-SAT)**: el review contiene la consistencia de caminos de la fórmula (las implicaciones `x ⇒ y ⇒ z`), y
  con eso (a) para 2-SAT.
- **Cierre**: `pinKeeps_of_class` para C ∈ {Horn, 2-SAT}.

**Riesgo.** Que el Lema 0 dependa del orden: si `x` y la cláusula que la fuerza caen lejos en el orden, la ventana de
3 pasos seguidos podría no ver la implicación hasta tarde. Hay que comprobar si el review la propaga o si hace falta
el orden. Si hace falta, el teorema queda «para algún orden», que sigue siendo útil.

**Sonda.** Fórmulas Horn y 2-SAT con ciclos y anchura alta (rejillas, ciclos con cuerdas); en 2-SAT, las 2-cláusulas
escritas como 3-cláusulas con un literal repetido. Medir: atascos del lector por ventanas y veredicto contra fuerza
bruta, en dos órdenes (natural y al revés). No es una búsqueda de contraejemplos: es comprobar el Lema 0 antes de
escribirlo.

**Coste.** Bajo en la parte abstracta (Horn y 2-SAT son pruebas conocidas y cortas); el coste está en el Lema 0, que
toca la máquina.

---

## 2. El review como juego existencial de k piedras

> **Avance (2026-12-07).** Se tomó la versión «resolución» (Atserias–Dalmau): review ⊇ resolución de anchura w.
>
> * **Lean** (`11e9751`, sin `sorry`, axiomas estándar).
>   [`ResWidth.lean`](../../lean/improves_bingo/AbsSatBingo/Model/ResWidth.lean):
>   [`ResW`](../../lean/improves_bingo/AbsSatBingo/Model/ResWidth.lean#L38),
>   [`ClassRes φ w`](../../lean/improves_bingo/AbsSatBingo/Model/ResWidth.lean#L50) (sin refutación de anchura ≤ w de
>   φ ∧ L ⟹ solución que cumple L), `resW_sound`, `classRes_mono`,
>   [`classRes_of_classUP`](../../lean/improves_bingo/AbsSatBingo/Model/ResWidth.lean#L150) (w ≥ 2) y
>   [`classRes_of_tdec`](../../lean/improves_bingo/AbsSatBingo/Model/ResWidth.lean#L435): **toda fórmula con
>   descomposición de bolsas de 3 variables está en `ClassRes φ 3`, sin `tdCnf`**.
>   [`ForbidOnRes.lean`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnRes.lean): `Res2` (anchura 2 sin resolver
>   entre sí dos axiomas de 3 variables: esa es la restricción), el Lema 0 en w = 2
>   ([`resp2_of_res2`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnRes.lean#L319), `not_res2Ref`),
>   `noZombie_classRes2` y
>   [`readerVerdict_iff_classRes2`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnRes.lean#L409).
> * **Medida** (`probe_res_width.jl`, `305341d`; 11 de 12 filas, `tri_td :on` cortada a las 2 h). Noción `pw` (ninguna
>   pareja de vecinos vivos falsea la cláusula con lo que leen sus dos ventanas): 0 fallos en w = 2 y w = 3; en w = 4,
>   6 fallos (chain4_cross `:off`, cláusulas de 4 variables tras fijar dos literales). Noción `clq` (camarillas
>   parciales): falla desde w = 3 **incluso en los axiomas** (13 / 72 / 607), así que no es la noción buena. Ningún
>   estado válido deriva la vacía en ninguna w. El vecino común a tres vivos (`ext3`) falla (clause_mix 90,
>   chain4_cross ~1450): la prueba en w = 3 no puede pasar por él.
> * **Aviso sobre `pw`** (revisado en el código de la sonda, `pw_falsified`): solo comprueba cláusulas cuyas
>   variables leen **enteras** las dos ventanas de una pareja de vecinos. Una cláusula derivada que ninguna pareja
>   lee entera nunca cuenta como fallo, así que «0 fallos en w = 3» puede ser en parte vacío. Falta contar esa
>   cobertura (un `pw_out`, como el `win_out` que ya existe).
>
> **Segunda tanda (2026-12-07): anchura de árbol ≤ 2 sin acolchado, hecho.**
>
> * **Cobertura** (`probe_res_cover.jl`, `6b986fa`; `:off` y `:on` coinciden): `pw_out` = 0 en w = 2 en todas las
>   instancias y 0 para los resolventes de bolsa (chain4_cross, `tri` sin acolchar). En w = 3 sí quedan sin cubrir
>   (chain4_cross 24, de los que 6 falsea una cadena; horn_ring 3618): **w = 3 general no tiene prueba con pareja,
>   camarilla ni cadena**. `pw_viol` = 0 en todas las filas.
> * **No hizo falta w = 3.** `classRes_of_tdec` solo usa cláusulas de bolsa, y lo que deriva tiene ≤ 2 variables (se
>   resuelven dos cláusulas de la bolsa sobre la variable que se elimina). Basta anchura 2 **permitiendo resolver dos
>   axiomas de 3 variables entre sí** (lo que `Res2` excluía): ese paso lo cierra el nodo del tercer paso del primer
>   axioma, que lo lee entero, sin pasar por `ext3`
>   ([`axAx_step`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnRes.lean#L665)).
> * **Lean** (`dfafed1`, sin `sorry`, axiomas estándar; comprobado con `#print axioms` y `lake build` de la librería):
>   `ResBag`, `BagDer`, `classDer_of_tdec` (la prueba por bolsas para todo sistema con `BagDer`),
>   `classResBag_of_tdec`; `Res2A` (= `Res2` + axioma–axioma + debilitamiento), `resp2_of_res2A` (Lema 0),
>   `not_res2ARef`, `noZombie_classRes2A`, `readerVerdict_iff_classRes2A`,
>   [`classRes2A_of_tdec`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnRes.lean#L295), y
>   **[`readerVerdict_iff_of_tdec`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnRes.lean#L769)**:
>   `Bounded φ → TDec φ → (readerVerdict φ = true ↔ Satisfiable φ)`. Es el **lector original** (`run` + `readG`,
>   `:off`) sobre la fórmula **sin acolchar**; `TDec` es una descomposición en árbol cualquiera de anchura ≤ 2 (bolsas
>   de 3 variables, conexión, cobertura), sin condición sobre el orden de las variables.
>
> **Abierto aquí:** anchura 3 (bolsas de 4 variables: la eliminación deja resolventes de 3 variables, justo donde la
> cobertura de `pw` falla); `tri_td :on`; la dirección 2b, sin atacar.

**Idea.** Los vivos tras el review se parecen a una **estrategia ganadora del defensor** en el juego existencial de k
piedras (Kolaitis–Vardi): por cada asignación parcial pequeña que se le pida, el defensor tiene una respuesta
compatible. Atserias–Dalmau: k-consistencia ⇔ el defensor gana con k piedras ⇔ no hay refutación por resolución de
anchura k.

**Por qué cerraría el paso.** Da un lenguaje en el que «zombi» tiene un nombre estándar: *el defensor gana con k
piedras una fórmula insatisfacible*. Toda clase en la que eso sea imposible queda resuelta de una vez: anchura de árbol
< k (lo que ya tenemos, ahora como corolario) y las clases de anchura acotada del camino 1. Además, la observación de
v229, «todo trío fantasma se refuta por UP», pasa a ser un enunciado preciso de anchura de resolución.

**Qué hay ya.** El esquema de Freuder abstracto
([`freuder`](../../lean/improves_bingo/AbsSatBingo/Model/Freuder.lean#L81)), el Helly booleano
([`bool_helly_pairs`](../../lean/improves_bingo/AbsSatBingo/Model/SmallHelly.lean#L81)) y la proyección de las
soluciones sobre lo que lee una ventana
([`alive_iff_proj`](../../lean/improves_bingo/AbsSatBingo/Model/MachineProj.lean#L40)). Atserias–Dalmau está citado en
[`arxiv_teoremas_lector.md`](../reference/arxiv_teoremas_lector.md) §2.

**Primer lema.** Las dos direcciones, como pendientes separados:

- **2a (máquina ⇒ juego)**: de un estado válido tras el review se saca una estrategia del defensor con k piedras
  (¿k = 3, lo que lee una ventana?). Esta es la dirección útil: con ella, «zombi ⇒ no hay refutación de anchura k».
- **2b (juego ⇒ máquina)**: si el defensor gana, el review no mata el estado. Da la caracterización exacta, pero no
  hace falta para el lector.

**Riesgo.** La máquina guarda **caminos** sobre ventanas de pasos seguidos, no asignaciones parciales de variables
cualesquiera. Puede que solo valga 2a, o 2a para un k mayor que 3, o solo en el orden de la máquina. Si solo vale 2a,
basta para el objetivo.

**Sonda.** No hace falta al principio: es un enunciado de traducción. Más adelante, comparar en 3–6 fórmulas lo que
mata el review con lo que mata la 3-consistencia calculada aparte.

**Coste.** Medio: un módulo nuevo con el juego (o con la k-consistencia, que es lo mismo y más fácil en Lean) y el
puente 2a.

---

## 3. Autorreducción dentro de la máquina (cambio del algoritmo)

**Idea.** Cambiar el criterio del lector. Hoy fija `q` si el review deja el estado válido. Propuesta: fijarlo solo si
el **veredicto de la máquina** sobre φ ∧ (literales de q) dice SAT.

**Por qué cerraría el paso.** La corrección del lector pasa a ser un **lema de cierre**: *la clase de fórmulas donde el
veredicto de la máquina es exacto es cerrada bajo añadir literales unitarios*. Ya no hace falta invariante sobre los
estados intermedios: cada pin se decide con una ejecución nueva de la máquina, cuyo veredicto ya sabemos tratar.

**Qué hay ya.** La dirección «sin pérdida de soluciones» del veredicto
([`machineVerdict_of_sat`](../../lean/improves_bingo/AbsSatBingo/Model/Machine.lean#L502)). La otra dirección está
demostrada para la clase acolchada de anchura ≤ 2
([`machineExactW_td`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnBagLines.lean#L220)).

**Primer lema.** `TDec φ ⇒ TDec (φ ∧ unitarios)` con las mismas bolsas, y que `tdCnf` de la fórmula con unitarios siga
en la forma que pide `machineExactW_td`. Añadir unitarios no sube la anchura de árbol, así que es probable que sea
corto; el detalle está en cómo se escriben los unitarios como 3-cláusulas (literal repetido) y en dónde caen en el
orden del acolchado.

**Riesgo.** Es otro lector: el resultado no dice nada del lector actual. Su valor es separar «decidir» de «construir»:
toda clase donde la máquina decide pasa a tener lector gratis.

**Sonda.** El lector autorreducido en Julia sobre los árboles y el triángulo acolchados: tiempo frente al lector por
ventanas.

**Coste.** Bajo en Lean (un lema de cierre por clase). En ejecución: n ejecuciones de la máquina en vez de una; sigue
siendo polinómico, pero el acolchado ya multiplica el tiempo por ~50, así que conviene medir el factor antes de
adoptarlo.

---

## 4. Soportes con nombre (punteros de apoyo)

**Idea.** Hoy el review comprueba que un nodo **tiene** apoyo en cada paso. Propuesta: guardar **cuál** es (un
puntero por nodo y paso), como hace AC-2001 con sus «soportes residuales».

**Por qué cerraría el paso.** Si el grafo de punteros no tiene ciclos, seguir los punteros desde un nodo construye una
camarilla: es Freuder **sobre el estado** de la máquina y no sobre la fórmula. El lema a demostrar cambia de forma:
de «todo pin válido conserva solución» a «**siempre existe** un pin que mantiene acíclico el grafo de punteros». Que
exista un pin bueno es mucho más débil que pedir que lo sean todos, y el lector puede elegirlo.

**Qué hay ya.**

- El grafo de owners por aristas ([`graph_owners.md`](graph_owners.md), F2–F5 hechos) es el sitio natural para
  colgar el puntero: ya tiene una arista por compatibilidad y datos por arista.
- [`carried_of_spine`](../../lean/improves_bingo/AbsSatBingo/Model/SpineZombie.lean#L124): una cadena completa (un
  nodo por paso, vecinos dos a dos, cada uno padre del siguiente) en un estado cerrado es una camarilla. Es la mitad
  «punteros acíclicos ⇒ camarilla» para el caso en que el puntero es el padre.

**Aviso.** `SpineTrio` (la cadena de padres sin revisión nunca se atasca) es **falsa** en `clause_mix`. El puntero no
puede ser simplemente «el padre»: tiene que poder apuntar a un apoyo de cualquier paso anterior y actualizarse en el
review.

**Primer lema.** Definir `SupportPtr g` (puntero por nodo vivo y paso) con su condición de coherencia, y demostrar
`carried_of_acyclicPtr`: punteros coherentes y acíclicos ⇒ camarilla. Generaliza `carried_of_spine`.

**Riesgo.** Que mantener la aciclicidad obligue a retroceder, que es justo lo que se quiere evitar. Si pasa, el camino
sirve igual como diagnóstico: un ciclo de punteros que no se puede romper es la forma del zombi (camino 5).

**Sonda.** En Julia, sobre el grafo de owners: guardar el puntero en el review y contar, por paso, cuántos estados
tienen un grafo de punteros acíclico.

**Coste.** Medio-alto: toca la máquina en Julia y en Lean.

---

## 5. El zombi mínimo

> **Avance (2026-12-07).** Módulos nuevos [`ZombieMin.lean`](../../lean/improves_bingo/AbsSatBingo/Model/ZombieMin.lean) y
> [`SupportGraph.lean`](../../lean/improves_bingo/AbsSatBingo/Model/SupportGraph.lean); sin `sorry`, axiomas estándar; sin sondas.
>
> * **Paso 1**: `ZombieFacts` reúne lo sabido de un zombi visitado (cerrado, `Coh`, `NoProhib`, lema 0, pines del
>   lector, `φ ∧ pines` y `φ ∧ literales fijados` insatisfacibles); `zombieFacts_of_readG_none`.
> * **Paso 2**: quitar un vivo = `dropRev` (las víctimas de `filterRequire` dadas a mano, y review). `DropFam` cierra
>   los zombis visitados bajo `dropRev` y pin; `MinZombie` = medida mínima; `exists_minZombie_of_readG_none`.
>   Local: `MinZombie.drop_invalid` (quitar cualquier vivo y revisar deja el estado inválido) y
>   `MinZombie.pin_invalid` (todo pin en un paso con elección lo deja inválido).
> * **Paso 3**: `SuppG z V a y` = `y` es el único testigo de alguna exigencia del cierre de `a`. `closedOn_erase`,
>   `MinZombie.supp` (ninguna hoja), `MinZombie.cycle` (hay ciclo). Forma contrapositiva: `carried_of_peel`
>   (desmontable por hojas ⟹ camarilla; generaliza `carried_of_spine`) y `carried_of_acyclicOn`. La forma estática
>   «sin ciclos ⟹ camarilla» **no** vale tal cual: una camarilla con un vivo por paso tiene ciclos, y quitar una hoja
>   puede volver único a otro testigo; por eso la hipótesis es hereditaria.
> * **Paso 4 (solo la reducción)**: `readerVerdict_iff_of_famLeaf` / `_famAcyclic` (el lector decide si todo zombi de
>   la familia tiene una hoja / no tiene ciclos); `famLeaf_of_classUP` comprueba que el camino 1 cae dentro.
>   **Abierto**: una condición sobre `φ` (árbol sin acolchar) que dé hojas. Se rompe en que ningún invariante de los
>   estados visitados (`EntC`, `Coh`, `NoProhib`, lema 0) dice cuántos testigos tiene una exigencia, solo que hay uno.
> * **Paso 5**: enunciado como pendiente (`TwistedCycle`, `TwistedObstruction`), sin atacar.
> * **Hojas frente a H2′** (`a721ca6`, `LeafTwoWitness.lean`): `filterAll_eq_dropRev` (fijar = quitar los otros vivos
>   del paso y revisar, si hay alguno). H2′ no sirve para dar hojas: vive en `:on` (lo que mata es la regla de tríos) y
>   sus dos testigos son dos **pasos**, no dos vivos para una exigencia. La tabla de traducción está en el docstring.
> * **Medida de hojas** (`probe_leaf_peel.jl`, `3d2cb50`, `:off`; visitados por `readG` y sus `dropRev` de un vivo;
>   star2, tree3, tree9, deep4, tri, con y sin acolchar donde cupo, y clause_mix): **ningún estado con elección tiene
>   una hoja**, ni en estados con camarilla (el lector termina con solución en todos). SecondWitness y «desmontable por
>   hojas» solo se cumplen en estados con un vivo por paso, sin contenido. El 73–81 % de los testigos únicos son de
>   pareja. `tree9_pad`, `deep4_pad` y `tri_td` no cupieron en memoria.
>
> **Lectura.** La hoja de un vivo es demasiado fina: los estados sanos tienen testigos únicos por todas partes, así
> que «sin hojas» no separa zombis de estados con camarilla. El grano útil es el de un pin (todos los vivos de un id
> de mapa en un paso), y a ese grano el zombi mínimo ya está descrito (`MinZombie.pin_invalid`: todo pin lo deja
> inválido); decir algo más de él es volver al hueco original. **Camino aparcado**; quedan como piezas reutilizables
> `ZombieFacts`, `MinZombie`, `filterAll_eq_dropRev` y `carried_of_peel`.

**Idea.** Partir del primer pin que pierde todas las soluciones
([`exists_pinLoss_of_readG_none`](../../lean/improves_bingo/AbsSatBingo/Model/ReaderStuck.lean#L216),
[`exists_zombie_of_readG_none`](../../lean/improves_bingo/AbsSatBingo/Model/ReaderStuck.lean#L162)), tomar el zombi
con **menos vivos** y estudiar su forma.

**Por qué cerraría el paso.** Objetivo: un **teorema de obstrucción**. *Todo zombi mínimo contiene un ciclo
«retorcido» en su grafo de apoyos (los apoyos no cierran al dar la vuelta) más largo que la ventana.* Con eso, toda
clase sin ciclos retorcidos largos queda libre de zombis. Es la cara negativa del camino 2.

**Qué hay ya.** Atserias–Kolaitis, Lemas 13–14 (construcción `C(H;K)`, tipo Tseitin; en
[`arxiv_teoremas_lector.md`](../reference/arxiv_teoremas_lector.md) §1): todo esquema con ciclos admite una familia
consistente por parejas e inconsistente globalmente. El ciclo retorcido es la forma que toma eso en la máquina. La
medida de v229 apunta en la misma dirección: todos los tríos fantasma se refutan por propagación, y los que necesitan
el segundo testigo de H2′ corresponden a triángulos de variables.

**Primer lema.** En un zombi mínimo, todo vivo es necesario para la validez (quitarlo deja el estado inválido). De ahí,
por minimalidad: el grafo de apoyos no tiene hojas, y por tanto contiene un ciclo.

**Riesgo.** Que el ciclo exista pero no sea «retorcido» en un sentido que se pueda enunciar con la máquina. Regla del
proyecto: **no** convertir esto en una búsqueda de contraejemplos sin pedirlo; es un camino de formalización a partir
de lo que la máquina cumple.

**Sonda.** Ninguna al principio (los lemas de minimalidad son abstractos).

**Coste.** Medio; el primer lema es corto.

---

## 6. Contar en lugar de comprobar (el más arriesgado)

**Idea.** Que cada nodo lleve un peso: el número de soluciones que pasan por él, o ese número módulo p con pesos al
azar. Un zombi tendría peso 0 aunque tuviera apoyo local, y el lector solo fijaría nodos de peso distinto de 0.

**El freno, escrito con honestidad.** Atserias–Kolaitis, Teorema 3: para K-relaciones sobre **semianillos positivos**
(contar es uno), lo local implica lo global **solo** en esquemas acíclicos. Contar no gana nada donde Freuder ya
funciona, y propagar conteos solo es exacto ahí. Lo único nuevo sería la cancelación **módulo p** (un semianillo no
positivo), y no hay ningún resultado a mano que diga que ayude.

**Primer lema (si se abre).** Ninguno todavía: primero, leer si hay versiones de local-a-global para semianillos no
positivos.

**Coste.** Alto e incierto. **Aparcado.**

---

## 7. Resumen y orden recomendado

| camino | cambia la máquina | clase que daría | primer lema | coste | relación |
|---|---|---|---|---|---|
| 1. 2-SAT / Horn | no | 2-SAT, Horn, dual-Horn: **hecho**, lector original sin hipótesis | siguiente: Horn renombrable | — | corolario de 2 |
| 2. juego de k piedras | no | **anchura de árbol ≤ 2 sin acolchar: hecho** (`ClassRes2A`) | siguiente: anchura 3 (resolventes de 3 variables) | medio | generaliza 1 y la anchura de árbol |
| 3. autorreducción | sí (lector) | toda clase donde el veredicto es exacto | `TDec` cerrada bajo unitarios | bajo en Lean, ×n en tiempo | separa decidir de construir |
| 4. punteros de apoyo | sí (review) | — (cambia ∀ pin por ∃ pin) | `carried_of_acyclicPtr` | medio-alto | apoyo de 5 |
| 5. zombi mínimo | no | — (reducción `famLeaf` sin clase que la cumpla) | aparcado: hojas medidas sin contenido | — | cara negativa de 2 |
| 6. contar | sí | — | — | alto | aparcado |

**Orden:** **1** (hecho) → **2** → **3**. Desde `readerVerdict_sound`, cada camino solo tiene que dar completitud. Los caminos
4 y 5 son apoyos que se abren si 1–2 se atascan en un sitio concreto; el 6 queda aparcado.

**Cómo encaja con [`ventana_k1.md`](ventana_k1.md).** Ese plan sigue el eje de la **estructura** (anchura de árbol k
con ventanas de k+1). Los caminos 1–2 abren el eje del **lenguaje** (tipo de cláusula). Son independientes y pueden
avanzar en paralelo; el camino 2 es el punto donde los dos ejes se juntan en un solo enunciado.

## 8. Referencias

Las de [`arxiv_teoremas_lector.md`](../reference/arxiv_teoremas_lector.md) (Zhang–Yap, Atserias–Kolaitis,
Barto–Kozik–Tan–Valeriote, Kong–Li–Sioutis, Freuder, Dechter–Pearl, Atserias–Dalmau, Feder–Vardi). Añadidos aquí,
citados de memoria y sin comprobar la numeración:

- P. G. Kolaitis, M. Y. Vardi, *A game-theoretic approach to constraint satisfaction*, AAAI 2000: juego existencial de
  k piedras ⇔ k-consistencia fuerte.
- T. Feder, M. Y. Vardi, SICOMP 28(1), 1998: anchura y anchura estricta; Horn (anchura 1) y 2-SAT (mayoría).
- C. Bessière, J.-C. Régin, R. Yap, Y. Zhang, *An optimal coarse-grained arc consistency algorithm*, AIJ 165, 2005
  (AC-2001): soportes residuales, la idea del camino 4.
