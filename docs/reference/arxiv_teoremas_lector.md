# Teoremas de la literatura para la corrección del lector (búsqueda en arXiv, 2026-11-28)

Punto de partida: rama `reader-window`, `009caeb`. Demostrado sin hipótesis: máquina exacta
([`machineExactW_td`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnBagLines.lean#L220)) y lector por
ventanas sin atasco ([`reader_winNode_td_free`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnBagLines.lean#L231))
en las fórmulas de anchura de árbol ≤ 2 acolchadas (`tdCnf`, con ciclos). Abierto: anchura ≥ 3 (la bolsa no cabe en
una ventana) y `PhantomAtW` en general.

Pregunta: ¿qué resultados demostrados dicen cuándo la información local (parejas + tríos) basta para elegir sin
retroceso, y cómo crecen al pasar de anchura 2 a anchura k?

## 0. Resumen

Nuestro resultado de anchura ≤ 2 tiene la **forma del teorema de Freuder** (1982): si una red es fuertemente
(w+1)-consistente y el orden tiene anchura w, la búsqueda no retrocede. Anchura 2 ↔ consistencia 3 ↔ los tríos que
guarda la máquina. La literatura dice dos cosas útiles para el paso siguiente:

1. **En dominio booleano los tríos bastan para cada paso** (número de Helly 3): Yap–Zhang, Lema 2 / Corolario 1.
   Una variable nueva solo tiene dos valores, así que la intersección de los conjuntos de extensión es no vacía si lo
   es la de cada trío que contiene al más pequeño.
2. **Lo que crece con la anchura es la consistencia del prefijo**, no la del paso: Freuder, Dechter–Pearl (consistencia
   adaptativa) y Atserias–Kolaitis (lo local implica lo global solo en esquemas acíclicos) coinciden en que para
   anchura k hace falta información de aridad k+1 sobre el prefijo.

De ahí la recomendación (§3): enunciar la versión de anchura k con **ventanas de k+1 ids**, es decir, con un cambio
de la máquina cuyo coste está acotado por la anchura.

## 1. Artículos leídos (arXiv)

| arXiv | autores | enunciado (su numeración) | puente con lo nuestro |
|---|---|---|---|
| [1110.2203](https://arxiv.org/abs/1110.2203) (JAIR 27, 2006) | Zhang, Yap | **Lema 2**: si un conjunto E₁ de la familia tiene ≤ m elementos, ⋂ ≠ ∅ si y solo si E₁ con cualesquiera otros m conjuntos tiene intersección no vacía. **Corolario 1**: número de Helly m+1. **Lema 3**: k-consistencia ⇔ para toda instanciación consistente de k−1 variables y toda variable nueva, la intersección de los conjuntos de extensión es no vacía. **Teorema 7**: con un orden, consistencia «dualmente adaptativa» ⇒ búsqueda sin retroceso. | Booleano: m = 2 ⇒ **Helly de tríos para el paso de una variable**. Es la versión «por valores» de H2′ ([`TwoWitnessF`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnTwoWitness.lean#L122)); la nuestra es «por caminos», por eso Helly4 por id falla y H2′ necesita el segundo testigo. El Lema 3 es el esquema de prueba que ya seguimos: consistencia del prefijo + intersección del paso. |
| [2009.09488](https://arxiv.org/abs/2009.09488) | Atserias, Kolaitis | **Teorema 2** (= BFMY83, Teor. 3.4): acíclico ⇔ árbol de uniones ⇔ propiedad de intersección corrida ⇔ lo local implica lo global para relaciones. **Lema 12**: en un esquema acíclico hay un orden π tal que el join izquierdo iterado testifica la consistencia global. **Teorema 3**: lo mismo para K-relaciones sobre semianillos positivos. **Lemas 13–14** y la construcción `C(H;K)` (sumas módulo d, generaliza Tseitin): todo esquema cíclico admite una familia consistente por parejas y globalmente inconsistente. | Nuestro caso de árboles ([`reader_winNode_tree`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnPadLines.lean#L360)) es el Teorema 2 (d)⇒(f) con orden por ramas; `sep_three` hace el papel del árbol de uniones. Lemas 13–14: con ciclos, **las parejas solas no bastan**; los tríos de la máquina son lo que lo arregla en anchura 2 (las bolsas de `tdCnf` convierten el esquema en acíclico). Pista para la anchura k: el esquema de las bolsas es acíclico; lo que falta es que la máquina guarde relaciones sobre bolsas enteras. |
| [2005.00266](https://arxiv.org/abs/2005.00266) | Barto, Kozik, Tan, Valeriote | **Def. 11**: una instancia es *sensible* si cada tupla de cada restricción se extiende a una solución. **Teorema 5** (Feder–Vardi, Teor. 25): anchura estricta k ⇔ (k,k+1) ⇔ polimorfismo casi-unánime (k+1)-ario. **Teorema 12**: toda (k,k+1)-instancia sobre A² es sensible ⇔ casi-unánime (k+2)-ario. | «Sensible» es la forma estándar de [`PhantomAtW`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnWeak.lean#L57) (lo que la máquina guarda se extiende a una solución; [`machineExactW_iff`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnWeak.lean#L158)). El Teorema 5 dice cuándo vale para **todas** las instancias de un lenguaje: en 3-SAT no hay casi-unánime, así que la sensibilidad tiene que salir de la **estructura** (anchura, separadores), como venimos haciendo clase a clase, y no del lenguaje. |
| [1708.05522](https://arxiv.org/abs/1708.05522) | Kong, Li, Sioutis | **Def. 6** (VEP): toda solución de N−x se extiende a N. **Teorema 1**: VEP ⇔ propiedad de Helly (para relaciones binarias). **Teorema 5**: DPC* decide para clases con VEP débil, en cualquier orden. **Prop. 5**: con clases cerradas por mayoría, DPC* deja una red descomponible respecto del orden (sin retroceso). | El Teorema 1 es el mismo puente que usamos: «eliminar una variable sin perder soluciones» ⇔ Helly en el paso. DPC (Dechter–Pearl) recorre el orden **al revés** y luego elige hacia delante: la misma forma que la máquina (revisión) + lector. |

Mirados y descartados para este paso: [1312.5937](https://arxiv.org/abs/1312.5937) (Atserias–Dawar–Verbitsky: la
k-consistencia de anchura fija no basta para 3-colorear en general; sirve para saber que una cota uniforme de k no es
el camino, de acuerdo con ir clase a clase), [cs/0610174](https://arxiv.org/abs/cs/0610174) (Samer–Szeider:
programación dinámica sobre anchura de incidencia, 4^k por bolsa; es la tabla que guardaría una ventana de k+1),
[2611.12321](https://arxiv.org/abs/2611.12321) (puertas traseras fuertes a bosques: una clase siguiente posible,
árbol + pocas variables ramificadas), [2012.12126](https://arxiv.org/abs/2012.12126) y
[2312.02023](https://arxiv.org/abs/2312.02023) (variantes de Atserias–Kolaitis para bolsas y monoides).

## 2. Clásicos que no están en arXiv (citados de memoria, sin comprobar la numeración)

* E. C. Freuder, *A sufficient condition for backtrack-free search*, JACM 29(1), 1982: anchura del orden < nivel de
  consistencia fuerte ⇒ sin retroceso. Es el enunciado que generaliza el nuestro.
* R. Dechter, J. Pearl, *Network-based heuristics for constraint-satisfaction problems*, AIJ 34, 1987: consistencia
  direccional y adaptativa; la anchura inducida acota la aridad que se crea.
* C. Beeri, R. Fagin, D. Maier, M. Yannakakis, JACM 30(3), 1983: acíclico ⇔ local implica global.
* A. Atserias, V. Dalmau, *A combinatorial characterization of resolution width*, JCSS 74(3), 2008: k-consistencia ⇔
  juego de guijarros ⇔ refutación de anchura k. Útil si se quiere enunciar «todo trío fantasma se refuta por UP»
  (v229) como anchura de resolución.
* T. Feder, M. Vardi, SICOMP 28(1), 1998: anchura estricta.

## 3. Recomendación: el siguiente lema

**Freuder con ventanas de k+1.** Enunciar y demostrar la versión de
[`twoWitnessF_of_bags`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnBagTree.lean#L180) para
[`BagDec`](../../lean/improves_bingo/AbsSatBingo/Model/ForbidOnBagTree.lean#L38) con bolsas de tamaño ≤ k leídas por
una ventana de k+1 ids. La prueba de anchura 2 ya tiene las dos piezas que pide Freuder:

1. **el paso** (una variable nueva, conjuntos de extensión booleanos): Helly de tríos, Corolario 1 de Zhang–Yap
   con m = 2. Es combinatoria pura y no depende de k. **Hecho** en
   [`SmallHelly.lean`](../../lean/improves_bingo/AbsSatBingo/Model/SmallHelly.lean): `small_helly` (Lema 2, por
   contrarrecíproco en vez de inducción), `bool_helly` (E con cada pareja de S: tríos contando E),
   `bool_helly_pairs` (E = todo `Bool`: bastan las parejas) y `bool_helly_needs_E` (sin E en las parejas no basta).
   Axiomas: `propext`, `Classical.choice`, `Quot.sound`;
2. **el prefijo**: el pegado por el separador de la bolsa (`sep_three`/`PegF`), que hoy funciona porque la bolsa cabe
   en una ventana. Con ventanas de k+1, la bolsa vuelve a caber y el argumento se traslada; el coste es el de la
   tabla de una bolsa (2^(k+1) filas, como en Samer–Szeider).

**Enunciado abstracto, hecho** en [`Freuder.lean`](../../lean/improves_bingo/AbsSatBingo/Model/Freuder.lean),
sin la máquina (la ventana de tres está fijada en `PathNodeId`, en la base `improves_bin`): `freuder`
(`Width φ rk w ∧ LocalCons φ (w+1) ⇒ DirExt φ rk`, sin retroceso en el orden `rk`), `sat_of_dirExt` (toda elección
consistente se completa a una solución), `ext_of_pairs` y `localCons_of_pairs` (la extensión en un paso se comprueba
por parejas de cláusulas, vía `bool_helly_pairs`).

**Puente w = 2, mitad estructural, hecho** en
[`FreuderTD.lean`](../../lean/improves_bingo/AbsSatBingo/Model/FreuderTD.lean): `width_two_of_tdec` (la misma
`TDec` de `machineExactW_td` da un orden de anchura 2 de Freuder: por profundidad de la cima de cada variable, una
cláusula que se cierra en `x` está en la bolsa de la cima de `x`) y `freuder_td` (con `LocalCons φ 3`, sin retroceso
en ese orden y toda elección consistente se completa a una solución).

**La otra mitad, con la hipótesis corregida**, en
[`FreuderProj.lean`](../../lean/improves_bingo/AbsSatBingo/Model/FreuderProj.lean). `LocalCons φ 3` pide demasiado
(que toda pareja de variables, aunque sean de bolsas distintas, se extienda); lo que la máquina exacta da es la
**proyección de las soluciones sobre cada bolsa** (`ProjCons`). Demostrado: con `ProjCons` en el prefijo, el lector
en el orden `tdRank` avanza un puesto sin cambiar el prefijo (`projCons_ext`) y llega a una solución
(`reader_proj`); desde el vacío, `ProjCons` es la satisfacibilidad (`projCons_zero`). La prueba **no usa el tamaño de
la bolsa**. La pieza que depende de la ventana está en
[`MachineProj.lean`](../../lean/improves_bingo/AbsSatBingo/Model/MachineProj.lean): `alive_iff_proj` (toda fórmula
con máquina exacta: un trozo de lo que lee la ventana del paso `k` lo lleva un nodo vivo si y solo si lo usa una
solución; exactitud en un sentido, ninguna solución perdida en el otro), `projCons_iff_machine` (`ProjCons` es lo
que lleva la máquina en las ventanas `tdCut t` de la acolchada, sin hipótesis) y `reader_machine_td` (el lector de
Freuder que comprueba cada bolsa contra los nodos vivos de su ventana llega sin retroceder a una solución). **Puente
w = 2 cerrado.** Para anchura `k`, lo único que no se traslada es `alive_iff_proj` aplicado a la bolsa: pide que una
ventana lea la bolsa entera, es decir, ventanas de `k + 1`.

Esto es un **cambio de la máquina** (anchura de la ventana como parámetro), con coste acotado por la anchura. La
alternativa sin cambiar la máquina —que los tríos basten también en anchura 3— no tiene apoyo en lo leído: en la
literatura lo local basta solo cuando el esquema de lo guardado es acíclico (Atserias–Kolaitis, Teor. 3), y con bolsas
de 4 el esquema de tríos no lo es. Merece una sonda pequeña antes de decidir (3–6 fórmulas de anchura 3).

## Búsquedas hechas

API `export.arxiv.org`, campos de resumen: `backtrack-free`; `k-consistency ∧ treewidth`; `local ∧ global
consistency`; `Helly ∧ constraint satisfaction`; `pairwise consistency ∧ acyclic`; `Sherali-Adams ∧ treewidth`;
`beta-acyclic ∧ satisfiability`; `incidence treewidth ∧ SAT`; `bounded width ∧ local consistency`;
`directional (path) consistency`; `strict width`; `near-unanimity ∧ local consistency`; `existential pebble game ∧
treewidth`; `local-to-global ∧ hypergraph`; `verified SAT solver ∧ Lean/Isabelle`. Las combinaciones con
`resolution width` y `Tseitin` no dieron resultados en arXiv: esos resultados están en revistas (§2).
