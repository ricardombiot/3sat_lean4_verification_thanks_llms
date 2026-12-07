#!/usr/bin/env python3
"""Fórmulas 2-SAT y Horn con ciclos y anchura alta (camino 1 de docs/plans/pending_explore_path.md).

Escribe en scripts/cnf/lang/ cada fórmula en dos órdenes: natural (`<nombre>.cnf`) y al revés (`<nombre>_rev.cnf`:
cláusulas en orden inverso y variables renumeradas v ↦ n+1-v). Las 2-cláusulas se escriben como 3-cláusulas con el
último literal repetido; los unitarios, con el literal tres veces. Imprime la verdad por fuerza bruta.

    python3 scripts/lang_formula.py
"""
import itertools
import os

OUT = os.path.join(os.path.dirname(__file__), "cnf", "lang")


def grid(r, c):
    v = lambda i, j: i * c + j + 1
    return v


def sat2_grid():
    """Rejilla 3×3: horizontales x ⇒ y; verticales alternando ¬x∨¬y y x∨y. Ciclos de 4 por todas partes."""
    v = grid(3, 3)
    cls = []
    for i in range(3):
        for j in range(2):
            cls.append([-v(i, j), v(i, j + 1)])
    for i in range(2):
        for j in range(3):
            cls.append([-v(i, j), -v(i + 1, j)] if j % 2 == 0 else [v(i, j), v(i + 1, j)])
    return 9, cls, "rejilla 3x3 2-SAT: horizontales x->y, verticales alternas -x|-y y x|y"


def sat2_cycle(unsat):
    """Ciclo de implicaciones x1 ⇒ … ⇒ x8 ⇒ x1 con dos cuerdas. Con `unsat`, las cuerdas se contradicen."""
    cls = [[-i, i % 8 + 1] for i in range(1, 9)]
    cls.append([-1, -5])
    cls.append([3, 7] if unsat else [-3, -7])
    d = "ciclo de 8 implicaciones con cuerdas -x1|-x5 y " + ("x3|x7 (UNSAT)" if unsat else "-x3|-x7")
    return 8, cls, d


def horn_grid(unsat):
    """Rejilla 3×3 Horn: cada celda se deduce de su izquierda y su arriba (¬u ∨ ¬w ∨ x); un hecho y metas negativas."""
    v = grid(3, 3)
    cls = []
    for i in range(3):
        for j in range(3):
            prem = []
            if j > 0:
                prem.append(v(i, j - 1))
            if i > 0:
                prem.append(v(i - 1, j))
            if prem:
                cls.append([-p for p in prem] + [v(i, j)])
    cls.append([v(0, 0)] if unsat else [v(0, 1)])
    cls.append([-v(0, 2), -v(2, 0)])
    cls.append([-v(2, 2)])
    d = "rejilla 3x3 Horn: (-izq|-arriba|x), hecho " + ("x1 (UNSAT)" if unsat else "x2") + ", metas -x3|-x7, -x9"
    return 9, cls, d


def horn_ring(unsat):
    """Anillo Horn de 10: x_i ⇒ x_{i+1} (con vuelta), cuerdas Horn (¬x_i ∨ ¬x_{i+5} ∨ x_{i+2}), hecho x1 y una meta
    negativa solo con `unsat` (¬x4 ∨ ¬x9, que el anillo fuerza a falso)."""
    n = 11
    cls = [[-i, i % 10 + 1] for i in range(1, 11)]
    cls += [[-1, -6, 3], [-2, -7, 4], [-3, -8, 11]]
    cls.append([1])
    cls.append([-4, -9] if unsat else [-11, -5, 1])
    cls.append([-11, 2, 2])
    d = "anillo Horn de 10 con cuerdas, hecho x1, " + ("meta -x4|-x9 (UNSAT)" if unsat else "sin meta negativa: -x11|-x5|x1")
    return n, cls, d


def as3(c):
    return c + [c[-1]] * (3 - len(c))


def satisfiable(n, cls):
    for bits in itertools.product([False, True], repeat=n):
        if all(any((l > 0) == bits[abs(l) - 1] for l in c) for c in cls):
            return True
    return False


def write(name, n, cls, desc):
    for suffix, cs, ren in (("", cls, lambda l: l),
                            ("_rev", list(reversed(cls)), lambda l: (n + 1 - abs(l)) * (1 if l > 0 else -1))):
        path = os.path.join(OUT, name + suffix + ".cnf")
        with open(path, "w") as f:
            f.write(f"c {desc}" + (" (orden al revés)" if suffix else "") + "\n")
            f.write(f"p cnf {n} {len(cs)}\n")
            for c in cs:
                f.write(" ".join(str(ren(l)) for l in as3(c)) + " 0\n")
    print(name, n, len(cls), "SAT" if satisfiable(n, cls) else "UNSAT")


def main():
    os.makedirs(OUT, exist_ok=True)
    write("sat2_grid", *sat2_grid())
    write("sat2_cyc", *sat2_cycle(False))
    write("sat2_cyc_unsat", *sat2_cycle(True))
    write("horn_grid", *horn_grid(False))
    write("horn_grid_unsat", *horn_grid(True))
    write("horn_ring", *horn_ring(False))
    write("horn_ring_unsat", *horn_ring(True))
    mix = [[-1, -2, -4], [-2, -3, -5], [-1, -3, -6], [4, 5, 6]]
    write("clause_mix_ctrl", 6, mix, "clause_mix (control, 3-SAT general)")


if __name__ == "__main__":
    main()
