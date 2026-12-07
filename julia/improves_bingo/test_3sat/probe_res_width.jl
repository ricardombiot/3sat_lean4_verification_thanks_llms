# Camino 2 (docs/plans/pending_explore_path.md §2): ¿el review contiene la resolución de anchura w?
# (7-dic-2026, rama reader-window.) Generaliza probe_lang_up.jl (Lema 0: review ⊇ propagación unitaria).
#
#   PROBE_MAP=bin PROBE_DIRS=../../lean/improves_bingo/scripts/cnf,../../lean/improves_bingo/scripts/cnf/lang,../../lean/improves_bingo/scripts/cnf/bags \
#     PROBE_ONLY=clause_mix.cnf,chain4_cross.cnf,tri_td.cnf,sat2_cyc.cnf,horn_ring.cnf,sat2_cyc_unsat.cnf \
#     RES_MODES=off,on W_LIST=2,3,4 \
#     test_3sat/run_capped.sh 3500 7200 julia --heap-size-hint=3G --project=. test_3sat/probe_res_width.jl <salida.tsv>
#
# Una fila por (instancia, modo). Modo `off`: máquina, review y pines con FORBID = :off (lo de `readG` sobre `run φ`);
# modo `on`: todo con FORBID = :on (`runM .on`, `pinOn`).
#
# Estados mirados: los de probe_lang_up.jl — el de partida revisado y cada pin que prueba el lector de pines (el de
# `readG`), y el barrido de uno y dos literales de variable desde el de partida. `P` = literales fijados por los pines.
#
# Resolución de anchura ≤ w de φ ∧ P: los axiomas (cláusulas de φ, sin tautologías) y los unitarios de `P` se usan
# siempre; se guardan los resolventes con ≤ w variables. Así w = 2 ya contiene la propagación unitaria.
#
# «El estado respeta D»:
#   clq  no hay vivos en los pasos de variable 2v−1 de las variables de D, adyacentes dos a dos (mismo vivo o arista),
#        que pongan falsos todos los literales de D (generaliza `FixedLit`, que es la camarilla de uno).
#   pw   ninguna pareja de vecinos vivos (de cualquier paso, o un vivo solo) falsea D con lo que leen sus dos
#        ventanas juntas (la noción que usa la prueba del Lema 0: el caso axioma pasa por el vecino común en el
#        tercer paso de la cláusula).
#   win  ningún vivo cuya ventana (id, padre, abuelo) lea todas las variables de D la falsea; `win_out` cuenta las D
#        que ninguna ventana viva lee enteras.
#
# Columnas (por w, sufijo _w): pw_viol (cláusulas derivadas falseadas por una pareja), der (resolventes de anchura ≤ w, sin axiomas ni unitarios de P, sumados por estado
# válido), clq_viol / win_viol / win_out (cláusulas derivadas), empty_valid (se deriva la vacía y el estado es válido:
# falla (ii)), empty_inv (se deriva la vacía y el estado no es válido).
# Sin w: st, st_valid, coh_viol, np_viol (hipótesis del Lema 0 en Lean), ax_clq_viol / ax_pw_viol (axioma de φ falseado
# por una camarilla / por una pareja), ext2_fail / ext3_fail (camarilla de 2 / 3 vivos de paso de variable sin vecino común en algún otro paso de
# variable: el cierre que pide el paso de resolución de la prueba), rd_ok / rd_stuck / rd_bad.
# La forma de cada fallo de `clq` va a <salida>.log.
const OUT = abspath(ARGS[1])
include(joinpath(@__DIR__, "..", "src/main.jl"))
include(joinpath(@__DIR__, "probes_lib.jl"))
const PG = PathOwnersGraph
const C = Dict{Symbol, Int}()
bump(k, n = 1) = (C[k] = get(C, k, 0) + n)
const RAM_MB = parse(Int, get(ENV, "RAM_MB", "3000"))
ram_check() = Sys.maxrss() / 2^20 < RAM_MB || error("RAM: maxrss $(round(Int, Sys.maxrss() / 2^20)) MB > $RAM_MB MB")
const WS = [parse(Int, s) for s in split(get(ENV, "W_LIST", "2,3,4"), ",")]
const MODES = [Symbol(s) for s in split(get(ENV, "RES_MODES", "off,on"), ",")]
const LOG = Ref{IO}(devnull)
const INST = Ref("")
const MODE = Ref(:off)

function load_cnf(path)
    n = 0; cls = Vector{Vector{Int}}()
    for line in eachline(path)
        s = strip(line); (isempty(s) || s[1] in ('c', '%')) && continue
        if s[1] == 'p'; n = parse(Int, split(s)[3]); continue; end
        l = [parse(Int, t) for t in split(s) if t != "0"]; isempty(l) || push!(cls, l)
    end
    return n, cls
end

alive_at(h, s) = collect(get(h.og.alive, s, PathNodeId[]))
adj(og, x, w) = x == w ? PG.is_alive(og, x) : haskey(og.edges, PG.edge_key(x, w))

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

function node_constraint(n, cls, id)
    s = Int(id.step); i = Int(id.index)
    lit = lit_of(n, cls, s, i)
    lit === nothing && return i == 0 ? nothing : false
    return lit
end

function window_constraints(n, cls, x)
    Cw = Dict{Int, Bool}()
    for id in (x.id, x.parent_id, x.gparent_id)
        id === nothing && continue
        c = node_constraint(n, cls, id)
        c === false && return nothing
        c === nothing && continue
        haskey(Cw, c.first) && Cw[c.first] != c.second && return nothing
        Cw[c.first] = c.second
    end
    return Cw
end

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

# ------------------------------------------------------------
# Resolución de anchura ≤ w
# ------------------------------------------------------------

normc(c) = sort(unique(c))
taut(c) = any(l -> -l in c, c)

"""Cierre por resolución de anchura ≤ w de los axiomas `ax` y los unitarios de `P`. Devuelve
(cláusulas derivadas => profundidad, ¿vacía?)."""
function res_closure(ax :: Vector{Vector{Int}}, P :: Dict{Int, Bool}, w :: Int)
    depth = Dict{Vector{Int}, Int}()
    bylit = Dict{Int, Vector{Vector{Int}}}()
    queue = Vector{Vector{Int}}()
    function add!(c, d)
        haskey(depth, c) && return false
        depth[c] = d
        for l in c; push!(get!(bylit, l, Vector{Vector{Int}}()), c); end
        push!(queue, c)
        return isempty(c)
    end
    for c in ax; add!(c, 0) && return depth, true; end
    for (v, b) in P; add!([b ? v : -v], 0) && return depth, true; end
    i = 1
    while i <= length(queue)
        c = queue[i]; i += 1
        for l in c, c2 in copy(get(bylit, -l, Vector{Vector{Int}}()))
            r = normc(vcat(filter(!=(l), c), filter(!=(-l), c2)))
            taut(r) && continue
            length(r) <= w || continue
            add!(r, max(depth[c], depth[c2]) + 1) && return depth, true
        end
    end
    return depth, false
end

const MEMO = Dict{Tuple{Dict{Int, Bool}, Int}, Tuple{Dict{Vector{Int}, Int}, Bool}}()

"""Vivos de paso de variable que ponen el literal `l` a falso."""
falsifiers(h, l) = [q for q in alive_at(h, 2abs(l) - 1) if (q.id.index == 1) != (l > 0)]

"""¿Hay una camarilla de vivos (uno por literal, adyacentes dos a dos) que falsea `D`?"""
function clq_falsifies(h, D)
    cand = [falsifiers(h, l) for l in D]
    any(isempty, cand) && return false
    chosen = PathNodeId[]
    function go(i)
        i > length(D) && return true
        for q in cand[i]
            all(p -> adj(h.og, p, q), chosen) || continue
            push!(chosen, q); go(i + 1) && return true; pop!(chosen)
        end
        return false
    end
    return go(1)
end

function windows_of(h, n, cls)
    W = Vector{Dict{Int, Bool}}()
    for (_, ids) in h.og.alive, x in ids
        Cw = window_constraints(n, cls, x)
        Cw === nothing || push!(W, Cw)
    end
    return W
end

"""Asignaciones conjuntas de las ventanas de cada pareja de vecinos vivos (y de cada vivo solo)."""
function pair_windows(h, n, cls)
    J = Vector{Dict{Int, Bool}}()
    for (_, ids) in h.og.alive, x in ids
        Cw = window_constraints(n, cls, x)
        Cw === nothing || push!(J, Cw)
    end
    for e in values(h.og.edges)
        (PG.is_alive(h.og, e.a) && PG.is_alive(h.og, e.b)) || continue
        A = window_constraints(n, cls, e.a); B = window_constraints(n, cls, e.b)
        (A === nothing || B === nothing) && continue
        any(v -> haskey(B, v) && B[v] != A[v], collect(keys(A))) && continue
        push!(J, merge(A, B))
    end
    return unique(J)
end

"""Las cláusulas de `S` (≤ w variables) que falsea alguna pareja de vecinos (noción `pw`)."""
function pw_falsified(J, S, w)
    out = Set{Vector{Int}}()
    for Jd in J
        vs = sort(collect(keys(Jd)))
        for k in 1:min(w, length(vs)), sub in subsets_k(vs, k)
            D = sort([Jd[v] ? -v : v for v in sub])
            D in S && push!(out, D)
        end
    end
    return out
end

function subsets_k(vs, k)
    k == 0 && return [Int[]]
    isempty(vs) && return Vector{Int}[]
    [[[vs[1]; r] for r in subsets_k(vs[2:end], k - 1)]; subsets_k(vs[2:end], k)]
end

function shape(n, D, d)
    vs = sort(abs.(D)); st = 2 .* vs .- 1
    return "w=$(length(D))\tvars=$(vs)\tspan=$(st[end] - st[1])\tdepth=$d"
end

"""Camarillas de k vivos de paso de variable (k = 2, 3) sin vecino común en algún otro paso de variable."""
function ext_fail(h, n, k)
    V = [(v, q) for v in 1:n for q in alive_at(h, 2v - 1)]
    bad = 0
    function common(qs, s)
        any(r -> all(q -> adj(h.og, q, r), qs), alive_at(h, s))
    end
    for i in eachindex(V), j in i+1:length(V)
        (vi, qi) = V[i]; (vj, qj) = V[j]
        vi == vj && continue
        adj(h.og, qi, qj) || continue
        if k == 2
            any(u -> u != vi && u != vj && !common((qi, qj), 2u - 1), 1:n) && (bad += 1)
            continue
        end
        for t in j+1:length(V)
            (vt, qt) = V[t]
            (vt == vi || vt == vj) && continue
            (adj(h.og, qi, qt) && adj(h.og, qj, qt)) || continue
            any(u -> u != vi && u != vj && u != vt && !common((qi, qj, qt), 2u - 1), 1:n) && (bad += 1)
        end
    end
    return bad
end

function check_state!(h, n, cls, ax, P, kind)
    ram_check()
    bump(:st)
    valid = h.is_valid
    for w in WS
        key = (copy(P), w)
        depth, empty = get!(() -> res_closure(ax, P, w), MEMO, key)
        if empty
            bump(Symbol(valid ? :empty_valid_ : :empty_inv_, w))
            valid && println(LOG[], "$(INST[])\t$(MODE[])\t$kind\tw=$w\tEMPTY_VALID\tP=$(sort(collect(P)))")
        end
    end
    valid || return
    bump(:st_valid)
    coh_ok(h, n, cls) || bump(:coh_viol)
    noprohib_ok(h, n, cls) || bump(:np_viol)
    for c in ax
        clq_falsifies(h, c) && (bump(:ax_clq_viol); println(LOG[], "$(INST[])\t$(MODE[])\t$kind\tAXIOM\t$(c)"))
    end
    bump(:ext2_fail, ext_fail(h, n, 2))
    bump(:ext3_fail, ext_fail(h, n, 3))
    W = windows_of(h, n, cls)
    J = pair_windows(h, n, cls)
    for D in pw_falsified(J, Set(ax), 3)
        bump(:ax_pw_viol); println(LOG[], "$(INST[])\t$(MODE[])\t$kind\tAXIOM_PW\t$(D)")
    end
    for w in WS
        depth, empty = MEMO[(P, w)]
        empty && continue
        S = Set(D for (D, d) in depth if d > 0)
        for D in pw_falsified(J, S, w)
            bump(Symbol(:pw_viol_, w))
            println(LOG[], "$(INST[])\t$(MODE[])\t$kind\tw=$w\tPW\t$(D)\t$(shape(n, D, depth[D]))\tP=$(sort(collect(P)))")
        end
        for (D, d) in depth
            (d == 0) && continue          # axiomas y unitarios de P
            bump(Symbol(:der_, w))
            if clq_falsifies(h, D)
                bump(Symbol(:clq_viol_, w))
                fits = any(Cw -> all(l -> haskey(Cw, abs(l)), D), W)
                println(LOG[], "$(INST[])\t$(MODE[])\t$kind\tw=$w\tCLQ\t$(D)\t$(shape(n, D, d))\tfits_window=$fits\tP=$(sort(collect(P)))")
            end
            rd = [Cw for Cw in W if all(l -> haskey(Cw, abs(l)), D)]
            if isempty(rd)
                bump(Symbol(:win_out_, w))
            elseif any(Cw -> all(l -> Cw[abs(l)] != (l > 0), D), rd)
                bump(Symbol(:win_viol_, w))
            end
        end
    end
end

review_all!(g) = (g.review_owners = true; GraphPath.make_review_owners!(g); g)

function pin(h, id)
    h2 = deepcopy(h); GraphPath.filter!(h2, SetNodesId([id])); return h2
end

"""Barrido: desde el estado de partida revisado, fijar cada literal vivo de variable (s1) y cada pareja (s2)."""
function sweep!(h, n, cls, ax)
    h.is_valid || return
    lits = [(v, q.id) for v in 1:n for q in unique(q -> q.id, alive_at(h, 2v - 1))]
    for (i, (v, id)) in enumerate(lits)
        h1 = pin(h, id)
        P1 = Dict(v => id.index == 1)
        check_state!(h1, n, cls, ax, P1, :s1)
        h1.is_valid || continue
        for (w, id2) in lits[i+1:end]
            w == v && continue
            any(q -> q.id == id2, alive_at(h1, 2w - 1)) || continue
            check_state!(pin(h1, id2), n, cls, ax, merge(P1, Dict(w => id2.index == 1)), :s2)
        end
    end
end

"""Lector de pines (el de `readG`); devuelve :ok, :stuck o :bad."""
function pin_read(h, n, cls, ax)
    P = Dict{Int, Bool}()
    h.is_valid || return :stuck
    while true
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
            h2 = pin(h, q.id)
            P2 = copy(P)
            lq = lit_of(n, cls, k, Int(q.id.index))
            lq === nothing || (P2[lq.first] = lq.second)
            check_state!(h2, n, cls, ax, P2, :rd)
            if h2.is_valid && next === nothing
                next = (h2, P2)
            end
        end
        next === nothing && return :stuck
        h, P = next
    end
end

function main()
    _, loader, _ = ProbeLib.map_of_env()
    perw = [:der, :pw_viol, :clq_viol, :win_viol, :win_out, :empty_valid, :empty_inv]
    cols = [:finals; :st; :st_valid; :coh_viol; :np_viol; :ax_clq_viol; :ax_pw_viol; :ext2_fail; :ext3_fail;
            [Symbol(c, :_, w) for w in WS for c in perw]; :rd_ok; :rd_stuck; :rd_bad]
    header = "instance\tmode\ttruth\tmachine\treader\t" * join(string.(cols), "\t") * "\tsecs\tmaxrss_mb"
    LOG[] = open(replace(OUT, r"\.tsv$" => "") * ".log", "w")
    ProbeLib.run_instances(OUT, header; variants = [(string(m),) for m in MODES]) do path, v
        empty!(C); empty!(MEMO)
        mode = Symbol(v[1]); MODE[] = mode; INST[] = basename(path)
        n, cls = load_cnf(path)
        ax = unique([normc(c) for c in cls if !taut(normc(c))])
        truth = any(b -> all(c -> any(l -> (l > 0) == b[abs(l)], c), cls), Iterators.product(fill((false, true), n)...))
        PG.FORBID[] = mode
        machine = SatMachine.new(loader(path))
        reader = false
        t = @elapsed try
            redirect_stdout(devnull) do
                SatMachine.run!(machine)
            end
            for g0 in SatMachine.get_gpath_solutions(machine)
                bump(:finals)
                h = review_all!(deepcopy(g0))
                check_state!(h, n, cls, ax, Dict{Int, Bool}(), :start)
                sweep!(h, n, cls, ax)
                r = pin_read(h, n, cls, ax)
                bump(Symbol(:rd_, r)); reader |= r == :ok
            end
        finally
            PG.FORBID[] = :off
        end
        flush(LOG[])
        return (truth, SatMachine.have_solution(machine), reader, (get(C, c, 0) for c in cols)...,
                round(t, digits = 1), round(Int, Sys.maxrss() / 2^20))
    end
    close(LOG[])
end

main()
