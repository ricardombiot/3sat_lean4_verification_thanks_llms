# Lema 0 del camino 1 (docs/plans/pending_explore_path.md §1): ¿el review contiene la propagación unitaria?
# (7-dic-2026, rama reader-window.) Ojo: aquí «UP» es la PROPAGACIÓN UNITARIA de la fórmula, no el paso de
# actualización de la máquina.
#
#   PROBE_MAP=bin PROBE_DIRS=../../lean/improves_bingo/scripts/cnf/lang \
#     PROBE_ONLY=sat2_grid.cnf,sat2_grid_rev.cnf,… \
#     test_3sat/run_capped.sh 3500 3600 julia --heap-size-hint=3G --project=. test_3sat/probe_lang_up.jl <salida.tsv>
#
# Con FORBID = :on (el modo de `runM .on` / `reviewM .on` / `filterAllM .on` en Lean). Instancias de
# scripts/lang_formula.py (2-SAT y Horn, orden natural y al revés).
#
# Por cada estado final de la máquina, el lector de pines (el de `readG`: primer paso con elección, cada vivo `q` de
# ese paso se prueba con un filtro y un review; sigue con el primero que queda válido) y, en CADA estado revisado que
# toca (el de partida y cada pin probado), con `P` = literales fijados por los pines hasta ahí (`litOf` del paso):
#   st            estados revisados mirados (partida + pines probados)
#   st_valid      de ellos, válidos
#   coh_viol      válido, y dos vecinos vivos cuyas ventanas no caben en una misma asignación (falla `Coh`)
#   np_viol       válido, y un vivo con ventana prohibida
#   l0_viol       válido, y la propagación unitaria de φ ∧ P fuerza x := b pero vive un nodo de x con ¬b
#   l0_conf       válido, y la propagación unitaria de φ ∧ P llega a la cláusula vacía
#   clos_viol     válido, y la propagación de φ ∧ F (F = lo fijado por los vivos de los pasos de variable) saca algo fuera de F
#   clos_conf     válido, y φ ∧ F llega a la cláusula vacía
#   pk_fail       válido, y φ ∧ P no tiene solución (fuerza bruta): el pin pierde todas las soluciones (PinKeeps)
#   rd_ok / rd_stuck / rd_bad   lector de pines: termina con solución, se atasca, termina sin solución
#   w_ok / w_stuck / w_bad      lector por ventanas (drafts/path_win_reader.jl), orden natural de cláusulas y primera
#                               elección, más WIN_RND lecturas al azar
# fin_coh_viol / fin_np_viol: lo mismo en el estado final tal cual sale de la máquina (sin revisar), que es donde el
# enunciado Lean (`pinKeepsOn_of_class`) pide las dos hipótesis.
# s1_* / s2_*: lo mismo en el barrido desde el estado de partida, fijando un literal de variable vivo o una pareja
# (pin a pin, cada uno con su filtro y su review).
# `machine` (línea final no vacía) y `reader` (algún estado final que el lector de pines termina) contra `truth`.
using Random
const OUT = abspath(ARGS[1])
include(joinpath(@__DIR__, "..", "src/main.jl"))
include(joinpath(@__DIR__, "probes_lib.jl"))
include(joinpath(@__DIR__, "..", "drafts/path_win_reader.jl"))
const PG = PathOwnersGraph
const C = Dict{Symbol, Int}()
bump(k, n = 1) = (C[k] = get(C, k, 0) + n)
const RAM_MB = parse(Int, get(ENV, "RAM_MB", "3000"))
ram_check() = Sys.maxrss() / 2^20 < RAM_MB || error("RAM: maxrss $(round(Int, Sys.maxrss() / 2^20)) MB > $RAM_MB MB")
const WIN_RND = parse(Int, get(ENV, "WIN_RND", "5"))

function load_cnf(path)
    n = 0; cls = Vector{Vector{Int}}()
    for line in eachline(path)
        s = strip(line); (isempty(s) || s[1] in ('c', '%')) && continue
        if s[1] == 'p'; n = parse(Int, split(s)[3]); continue; end
        l = [parse(Int, t) for t in split(s) if t != "0"]; isempty(l) || push!(cls, l)
    end
    return n, cls
end

"""Propagación unitaria de `cls` desde `lits` (var => valor). Devuelve (asignación cerrada, conflicto)."""
function unit_prop(cls, lits :: Dict{Int, Bool})
    a = copy(lits)
    changed = true
    while changed
        changed = false
        for c in cls
            any(l -> get(a, abs(l), nothing) == (l > 0), c) && continue
            free = unique([l for l in c if !haskey(a, abs(l))])
            isempty(free) && return a, true
            if length(free) == 1
                a[abs(free[1])] = free[1] > 0; changed = true
            end
        end
    end
    return a, false
end

alive_at(h, s) = collect(get(h.og.alive, s, PathNodeId[]))

"""El literal que fija un nodo de mapa del paso `s` (mapa bin, variables y cláusulas desde 1)."""
function lit_of(n, cls, s :: Int, idx :: Int)
    if 1 <= s <= 2n
        v = (s + 1) ÷ 2
        return isodd(s) ? (v => idx == 1) : (v => idx == 0)
    end
    o = s - 2n - 2
    (0 <= o < 3 * length(cls)) || return nothing
    l = cls[o ÷ 3 + 1][o % 3 + 1]
    return abs(l) => ((l > 0) == (idx == 1))
end

"""Lo fijado por los vivos de los pasos de variable."""
function fixed_of(h, n)
    F = Dict{Int, Bool}()
    for v in 1:n
        ix = unique(q.id.index for q in alive_at(h, 2v - 1))
        length(ix) == 1 && (F[v] = ix[1] == 1)
    end
    return F
end

consistent(sol, P) = all(sol[v] == b for (v, b) in P)

"""Lo que dice de las variables un nodo de mapa (paso, índice): var => valor; `false` si es imposible (fusión con
índice ≠ 0); `nothing` si no dice nada (fusión)."""
function node_constraint(n, cls, id)
    s = Int(id.step); i = Int(id.index)
    lit = lit_of(n, cls, s, i)
    lit === nothing && return i == 0 ? nothing : false
    return lit
end

"""Las restricciones de la ventana de un id de camino (id, padre, abuelo); `nothing` si es imposible."""
function window_constraints(n, cls, x)
    C = Dict{Int, Bool}()
    for id in (x.id, x.parent_id, x.gparent_id)
        id === nothing && continue
        c = node_constraint(n, cls, id)
        c === false && return nothing
        c === nothing && continue
        haskey(C, c.first) && C[c.first] != c.second && return nothing
        C[c.first] = c.second
    end
    return C
end

"""`Coh`: las ventanas de dos vecinos vivos caben en una misma asignación (la rama de alguna asignación pasa por los
dos). `Snd φ (fun _ => True)` en Lean."""
function coh_ok(h, n, cls)
    for e in values(h.og.edges)
        (PG.is_alive(h.og, e.a) && PG.is_alive(h.og, e.b)) || continue
        A = window_constraints(n, cls, e.a); B = window_constraints(n, cls, e.b)
        (A === nothing || B === nothing) && return false
        any(v -> haskey(B, v) && B[v] != A[v], collect(keys(A))) && return false
    end
    for (_, ids) in h.og.alive, x in ids
        window_constraints(n, cls, x) === nothing && return false
    end
    return true
end

"""Ningún vivo con la ventana prohibida (tercer paso de una cláusula, los tres literales a 0)."""
function noprohib_ok(h, n, cls)
    m = length(cls)
    for (s, ids) in h.og.alive, x in ids
        o = Int(s) - 2n - 2
        (0 <= o < 3m && o % 3 == 2) || continue
        (x.id.index == 0 && x.parent_id !== nothing && x.parent_id.index == 0 &&
         x.gparent_id !== nothing && x.gparent_id.index == 0) && return false
    end
    return true
end

function check_state!(h, n, cls, P, sols; pre = "")
    K(x) = Symbol(pre, x)
    bump(K(:st))
    a, conf = unit_prop(cls, P)
    h.is_valid || return
    bump(K(:st_valid))
    coh_ok(h, n, cls) || bump(K(:coh_viol))
    noprohib_ok(h, n, cls) || bump(K(:np_viol))
    conf && bump(K(:l0_conf))
    if !conf
        viol = any(v -> any(q -> (q.id.index == 1) != a[v], alive_at(h, 2v - 1)), collect(keys(a)))
        viol && bump(K(:l0_viol))
    end
    F = fixed_of(h, n)
    aF, confF = unit_prop(cls, F)
    confF && bump(K(:clos_conf))
    (!confF && length(aF) > length(F)) && bump(K(:clos_viol))
    any(s -> consistent(s, P), sols) || bump(K(:pk_fail))
end

"""Barrido: desde el estado de partida revisado, fijar cada literal vivo de variable (s1_) y cada pareja (s2_)."""
function sweep!(g0, n, cls, sols)
    h = review_all!(deepcopy(g0))
    h.is_valid || return
    lits = [(v, q.id) for v in 1:n for q in unique(q -> q.id, alive_at(h, 2v - 1))]
    for (i, (v, id)) in enumerate(lits)
        ram_check()
        h1 = deepcopy(h); GraphPath.filter!(h1, SetNodesId([id]))
        P1 = Dict(v => id.index == 1)
        check_state!(h1, n, cls, P1, sols; pre = "s1_")
        h1.is_valid || continue
        for (w, id2) in lits[i+1:end]
            w == v && continue
            any(q -> q.id == id2, alive_at(h1, 2w - 1)) || continue
            h2 = deepcopy(h1); GraphPath.filter!(h2, SetNodesId([id2]))
            check_state!(h2, n, cls, merge(P1, Dict(w => id2.index == 1)), sols; pre = "s2_")
        end
    end
end

review_all!(g) = (g.review_owners = true; GraphPath.make_review_owners!(g); g)

"""Lector de pines (el de `readG`); devuelve :ok, :stuck o :bad."""
function pin_read(g0, n, cls, sols)
    h = review_all!(deepcopy(g0))
    P = Dict{Int, Bool}()
    check_state!(h, n, cls, P, sols)
    h.is_valid || return :stuck
    while true
        ram_check()
        k = nothing
        for s in 0:(h.current_step - 1)
            if length(unique(q -> q.id, alive_at(h, s))) >= 2
                k = s; break
            end
        end
        if k === nothing
            sol = [any(q -> q.id.index == 1, alive_at(h, 2v - 1)) for v in 1:n]
            return all(c -> any(l -> (l > 0) == sol[abs(l)], c), cls) ? :ok : :bad
        end
        next = nothing
        for q in sort(alive_at(h, k), by = string)
            h2 = deepcopy(h)
            GraphPath.filter!(h2, SetNodesId([q.id]))
            P2 = copy(P)
            lq = lit_of(n, cls, k, q.id.index)
            lq === nothing || (P2[lq.first] = lq.second)
            check_state!(h2, n, cls, P2, sols)
            if h2.is_valid && next === nothing
                next = (h2, P2)
            end
        end
        next === nothing && return :stuck
        h, P = next
    end
end

function win_read(g0, n, cls, order, choose)
    sol = try
        PathWinReader.read!(PathWinReader.new(deepcopy(g0), n, order); choose = choose)
    catch e
        e isa ErrorException && occursin("RAM", e.msg) && rethrow()
        return :stuck
    end
    return all(c -> any(l -> (l > 0) == sol[abs(l)], c), cls) ? :ok : :bad
end

function main()
    _, loader, _ = ProbeLib.map_of_env()
    base = [:st, :st_valid, :coh_viol, :np_viol, :l0_viol, :l0_conf, :clos_viol, :clos_conf, :pk_fail]
    cols = [:finals; :fin_coh_viol; :fin_np_viol; base; [Symbol(:s1_, x) for x in base]; [Symbol(:s2_, x) for x in base];
            :rd_ok; :rd_stuck; :rd_bad; :w_ok; :w_stuck; :w_bad]
    header = "instance\ttruth\tmachine\treader\t" * join(string.(cols), "\t") * "\tsecs\tmaxrss_mb"
    ProbeLib.run_instances(OUT, header; files = ProbeLib.corpus()) do path, _
        empty!(C)
        n, cls = load_cnf(path)
        sols = [collect(b) for b in Iterators.product(fill((false, true), n)...)
                if all(c -> any(l -> (l > 0) == b[abs(l)], c), cls)]
        rng = MersenneTwister(1)
        PG.FORBID[] = :on
        machine = SatMachine.new(loader(path))
        reader = false
        t = @elapsed begin
            redirect_stdout(devnull) do
                SatMachine.run!(machine)
            end
            for g0 in SatMachine.get_gpath_solutions(machine)
                ram_check()
                bump(:finals)
                coh_ok(g0, n, cls) || bump(:fin_coh_viol)
                noprohib_ok(g0, n, cls) || bump(:fin_np_viol)
                sweep!(g0, n, cls, sols)
                r = pin_read(g0, n, cls, sols)
                bump(Symbol(:rd_, r)); reader |= r == :ok
                order = collect(1:length(cls))
                bump(Symbol(:w_, win_read(g0, n, cls, order, first)))
                for _ in 1:WIN_RND
                    bump(Symbol(:w_, win_read(g0, n, cls, shuffle(rng, order), ids -> rand(rng, ids))))
                end
            end
        end
        PG.FORBID[] = :off
        return (!isempty(sols), SatMachine.have_solution(machine), reader, (get(C, c, 0) for c in cols)...,
                round(t, digits = 1), round(Int, Sys.maxrss() / 2^20))
    end
end

main()
