# Camino 2, Lema 0 en w = 3 (docs/plans/pending_explore_path.md §2): ¿qué resolventes lee la noción `pw`?
# (7-dic-2026, rama reader-window.) Sigue a probe_res_width.jl, que da 0 fallos `pw` en w = 2, 3 pero solo mira las
# cláusulas que alguna pareja de vecinos vivos lee enteras. Aquí se cuenta la cobertura.
#
#   PROBE_MAP=bin PROBE_DIRS=../../lean/improves_bingo/scripts/cnf,../../lean/improves_bingo/scripts/cnf/lang,../../lean/improves_bingo/scripts/cnf/bags \
#     PROBE_ONLY=clause_mix.cnf,chain4_cross.cnf,tri.cnf,sat2_cyc.cnf,horn_ring.cnf,sat2_cyc_unsat.cnf \
#     RES_MODES=off,on test_3sat/run_capped.sh 3500 3600 julia --heap-size-hint=3G --project=. \
#     test_3sat/probe_res_cover.jl <salida.tsv>
#
# Estados: los mismos que probe_res_width.jl (partida revisada, barrido de uno y dos literales, pines del lector).
#
# Cierres (sufijo de columna):
#   _2, _3  resolución de anchura ≤ w de φ ∧ P (axiomas y unitarios siempre; se guardan resolventes de ≤ w variables);
#   _b      resolución de bolsa: se guardan resolventes cuyas variables caben en una bolsa de una descomposición de
#           bolsas de 3 variables de φ (la de eliminar vértices de grado ≤ 2 del grafo primal: si no la hay, la
#           instancia no tiene `TDec` y _b queda en «-»). Es la `ResBag` de ResWidth.lean.
#
# Por estado válido y cierre, sobre los resolventes (profundidad ≥ 1):
#   der        resolventes;
#   pw_viol    los que falsea una pareja de vecinos vivos (o un vivo solo) con sus dos ventanas;
#   pw_out     los que ninguna pareja de vecinos vivos lee enteros;
#   ch_cov     de los pw_out, los que lee entera alguna cadena de vivos adyacentes, uno por paso, del primer al último
#              paso 2v−1 de sus variables, con ventanas compatibles (sobre las variables de la cláusula);
#   ch_viol    de los pw_out, los que falsea alguna de esas cadenas;
#   used       de los pw_out, los que están en alguna refutación que encuentra la saturación (los antepasados de la
#              vacía en algún estado de la instancia y modo, con el mismo cierre).
# La forma de los pw_out (variables, separación de pasos, ¿cadena?, ¿usado?) va agregada a <salida>.log.
const OUT = abspath(ARGS[1])
include(joinpath(@__DIR__, "..", "src/main.jl"))
include(joinpath(@__DIR__, "probes_lib.jl"))
const PG = PathOwnersGraph
const C = Dict{Symbol, Int}()
bump(k, n = 1) = (C[k] = get(C, k, 0) + n)
const RAM_MB = parse(Int, get(ENV, "RAM_MB", "3000"))
ram_check() = Sys.maxrss() / 2^20 < RAM_MB || error("RAM: maxrss $(round(Int, Sys.maxrss() / 2^20)) MB > $RAM_MB MB")
const MODES = [Symbol(s) for s in split(get(ENV, "RES_MODES", "off,on"), ",")]
const LOG = Ref{IO}(devnull)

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

compat(A, B) = all(v -> !haskey(B, v) || B[v] == A[v], keys(A))

# ------------------------------------------------------------
# Bolsas: eliminación de vértices de grado ≤ 2 (exacta para anchura de árbol ≤ 2)
# ------------------------------------------------------------

function bags_of(n, cls)
    N = Dict(v => Set{Int}() for v in 1:n)
    for c in cls, a in c, b in c
        abs(a) != abs(b) && push!(N[abs(a)], abs(b))
    end
    bags = Vector{Set{Int}}()
    left = Set(1:n)
    while !isempty(left)
        v = findfirst(u -> length(N[u]) <= 2, sort(collect(left)))
        v === nothing && return nothing
        v = sort(collect(left))[v]
        nb = collect(N[v])
        push!(bags, Set([v; nb]))
        for a in nb, b in nb
            a != b && push!(N[a], b)
        end
        for a in nb; delete!(N[a], v); end
        delete!(left, v); delete!(N, v)
    end
    return bags
end

# ------------------------------------------------------------
# Cierres
# ------------------------------------------------------------

normc(c) = sort(unique(c))
taut(c) = any(l -> -l in c, c)

"""Cierre por resolución desde los axiomas y los unitarios de `P`, guardando los resolventes que cumplen `keep`.
Devuelve (profundidad, padres, ¿vacía?)."""
function res_closure(ax, P, keep)
    depth = Dict{Vector{Int}, Int}()
    par = Dict{Vector{Int}, Tuple{Vector{Int}, Vector{Int}}}()
    bylit = Dict{Int, Vector{Vector{Int}}}()
    queue = Vector{Vector{Int}}()
    function add!(c, d)
        haskey(depth, c) && return false
        depth[c] = d
        for l in c; push!(get!(bylit, l, Vector{Vector{Int}}()), c); end
        push!(queue, c)
        return isempty(c)
    end
    for c in ax; add!(c, 0) && return depth, par, true; end
    for (v, b) in P; add!([b ? v : -v], 0) && return depth, par, true; end
    i = 1
    while i <= length(queue)
        c = queue[i]; i += 1
        for l in c, c2 in copy(get(bylit, -l, Vector{Vector{Int}}()))
            r = normc(vcat(filter(!=(l), c), filter(!=(-l), c2)))
            (taut(r) || haskey(depth, r) || !keep(r)) && continue
            par[r] = (c, c2)
            add!(r, max(depth[c], depth[c2]) + 1) && return depth, par, true
        end
    end
    return depth, par, false
end

"""Los antepasados de la vacía en la refutación encontrada."""
function ancestors!(U, par)
    st = [Int[]]
    while !isempty(st)
        c = pop!(st)
        c in U && continue
        push!(U, c)
        haskey(par, c) && (push!(st, par[c][1]); push!(st, par[c][2]))
    end
end

# ------------------------------------------------------------
# Cobertura por parejas y por cadenas
# ------------------------------------------------------------

"""Asignaciones conjuntas de las ventanas de cada vivo y de cada pareja de vecinos vivos compatibles."""
function pair_windows(h, WC)
    J = Vector{Dict{Int, Bool}}()
    for (_, Cw) in WC; push!(J, Cw); end
    for e in values(h.og.edges)
        (haskey(WC, e.a) && haskey(WC, e.b)) || continue
        A = WC[e.a]; B = WC[e.b]
        compat(A, B) || continue
        push!(J, merge(A, B))
    end
    return unique(J)
end

function subsets_k(vs, k)
    k == 0 && return [Int[]]
    isempty(vs) && return Vector{Int}[]
    [[[vs[1]; r] for r in subsets_k(vs[2:end], k - 1)]; subsets_k(vs[2:end], k)]
end

"""Conjuntos de ≤ 3 variables que lee alguna pareja, y cláusulas (con signo) que falsea alguna pareja."""
function pair_cover(J)
    cov = Set{Vector{Int}}(); fals = Set{Vector{Int}}()
    for Jd in J
        vs = sort(collect(keys(Jd)))
        for k in 1:min(3, length(vs)), sub in subsets_k(vs, k)
            push!(cov, sub)
            push!(fals, sort([Jd[v] ? -v : v for v in sub]))
        end
    end
    return cov, fals
end

"""Asignaciones de las variables `vs` que leen las cadenas de vivos adyacentes, uno por paso, del paso 2v−1 menor al
mayor, con ventanas compatibles entre vecinos de la cadena y con lo leído."""
function chain_assigns(h, WC, vs)
    steps = 2 .* vs .- 1
    s0, s1 = minimum(steps), maximum(steps)
    restrict(Cw) = Tuple(get(Cw, v, missing) for v in vs)
    function merge_t(a, b)
        out = Any[]
        for (x, y) in zip(a, b)
            if x === missing; push!(out, y)
            elseif y === missing || x == y; push!(out, x)
            else return nothing end
        end
        return Tuple(out)
    end
    cur = Dict{Any, Set{Any}}()
    for x in alive_at(h, s0)
        haskey(WC, x) || continue
        push!(get!(cur, x, Set{Any}()), restrict(WC[x]))
    end
    for s in s0+1:s1
        nxt = Dict{Any, Set{Any}}()
        ys = [y for y in alive_at(h, s) if haskey(WC, y)]
        for (x, as) in cur, y in ys
            adj(h.og, x, y) || continue
            compat(WC[x], WC[y]) || continue
            ry = restrict(WC[y])
            for a in as
                m = merge_t(a, ry)
                m === nothing || push!(get!(nxt, y, Set{Any}()), m)
            end
        end
        cur = nxt
        isempty(cur) && break
    end
    res = Set{Any}()
    for (_, as) in cur, a in as
        any(ismissing, a) || push!(res, a)
    end
    return res
end

# ------------------------------------------------------------
# Estado
# ------------------------------------------------------------

const MEMO = Dict{Tuple{Dict{Int, Bool}, Symbol}, Any}()
const KEEP = Dict{Symbol, Function}()
const USED = Dict{Symbol, Set{Vector{Int}}}()
const OUTREC = Vector{Tuple{Symbol, Vector{Int}, Int, Bool, Bool}}()  # (cierre, D, separación, ch_cov, ch_viol)

function closure!(ax, P, k)
    get!(MEMO, (copy(P), k)) do
        depth, par, empty = res_closure(ax, P, KEEP[k])
        empty && ancestors!(get!(USED, k, Set{Vector{Int}}()), par)
        (depth, empty)
    end
end

function check_state!(h, n, cls, ax, P)
    ram_check()
    bump(:st)
    valid = h.is_valid
    for k in keys(KEEP)
        _, empty = closure!(ax, P, k)
        empty && bump(Symbol(valid ? :empty_valid_ : :empty_inv_, k))
    end
    valid || return
    bump(:st_valid)
    WC = Dict{Any, Dict{Int, Bool}}()
    for (_, ids) in h.og.alive, x in ids
        Cw = window_constraints(n, cls, x)
        Cw === nothing || (WC[x] = Cw)
    end
    cov, fals = pair_cover(pair_windows(h, WC))
    chmemo = Dict{Vector{Int}, Set{Any}}()
    for k in keys(KEEP)
        depth, empty = MEMO[(P, k)]
        empty && continue
        for (D, d) in depth
            d == 0 && continue
            bump(Symbol(:der_, k))
            D in fals && bump(Symbol(:pw_viol_, k))
            vs = sort(abs.(D))
            vs in cov && continue
            bump(Symbol(:pw_out_, k))
            A = get!(() -> chain_assigns(h, WC, vs), chmemo, vs)
            chc = !isempty(A)
            chv = any(a -> all(i -> a[i] != (D[findfirst(l -> abs(l) == vs[i], D)] > 0), eachindex(vs)), A)
            chc && bump(Symbol(:ch_cov_, k))
            chv && bump(Symbol(:ch_viol_, k))
            st = 2 .* vs .- 1
            push!(OUTREC, (k, D, st[end] - st[1], chc, chv))
        end
    end
end

review_all!(g) = (g.review_owners = true; GraphPath.make_review_owners!(g); g)
pin(h, id) = (h2 = deepcopy(h); GraphPath.filter!(h2, SetNodesId([id])); h2)

function sweep!(h, n, cls, ax)
    h.is_valid || return
    lits = [(v, q.id) for v in 1:n for q in unique(q -> q.id, alive_at(h, 2v - 1))]
    for (i, (v, id)) in enumerate(lits)
        h1 = pin(h, id)
        P1 = Dict(v => id.index == 1)
        check_state!(h1, n, cls, ax, P1)
        h1.is_valid || continue
        for (w, id2) in lits[i+1:end]
            w == v && continue
            any(q -> q.id == id2, alive_at(h1, 2w - 1)) || continue
            check_state!(pin(h1, id2), n, cls, ax, merge(P1, Dict(w => id2.index == 1)))
        end
    end
end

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
            check_state!(h2, n, cls, ax, P2)
            h2.is_valid && next === nothing && (next = (h2, P2))
        end
        next === nothing && return :stuck
        h, P = next
    end
end

function main()
    _, loader, _ = ProbeLib.map_of_env()
    ks = [Symbol(2), Symbol(3), :b]
    perk = [:der, :pw_viol, :pw_out, :ch_cov, :ch_viol, :used, :empty_valid, :empty_inv]
    cols = [:bags; :finals; :st; :st_valid; [Symbol(c, :_, k) for k in ks for c in perk]; :rd_ok; :rd_stuck; :rd_bad]
    header = "instance\tmode\ttruth\tmachine\t" * join(string.(cols), "\t") * "\tsecs\tmaxrss_mb"
    LOG[] = open(replace(OUT, r"\.tsv$" => "") * ".log", "w")
    ProbeLib.run_instances(OUT, header; variants = [(string(m),) for m in MODES]) do path, v
        empty!(C); empty!(MEMO); empty!(KEEP); empty!(USED); empty!(OUTREC)
        mode = Symbol(v[1]); inst = basename(path)
        n, cls = load_cnf(path)
        ax = unique([normc(c) for c in cls if !taut(normc(c))])
        bags = bags_of(n, cls)
        KEEP[Symbol(2)] = r -> length(r) <= 2
        KEEP[Symbol(3)] = r -> length(r) <= 3
        bags === nothing || (KEEP[:b] = r -> any(B -> all(l -> abs(l) in B, r), bags))
        truth = any(b -> all(c -> any(l -> (l > 0) == b[abs(l)], c), cls), Iterators.product(fill((false, true), n)...))
        PG.FORBID[] = mode
        machine = SatMachine.new(loader(path))
        t = @elapsed try
            redirect_stdout(devnull) do
                SatMachine.run!(machine)
            end
            for g0 in SatMachine.get_gpath_solutions(machine)
                bump(:finals)
                h = review_all!(deepcopy(g0))
                check_state!(h, n, cls, ax, Dict{Int, Bool}())
                sweep!(h, n, cls, ax)
                bump(Symbol(:rd_, pin_read(h, n, cls, ax)))
            end
        finally
            PG.FORBID[] = :off
        end
        # forma de los pw_out, agregada; «usado» se decide al final (refutaciones de todos los estados)
        agg = Dict{Tuple, Int}(); ex = Dict{Tuple, Vector{Int}}()
        for (k, D, sp, chc, chv) in OUTREC
            u = D in get(USED, k, Set{Vector{Int}}())
            u && bump(Symbol(:used_, k))
            key = (k, length(D), sp, chc, chv, u)
            agg[key] = get(agg, key, 0) + 1; get!(ex, key, D)
        end
        bstr = bags === nothing ? "-" : join([join(sort(collect(B)), ",") for B in bags], ";")
        println(LOG[], "# $inst\t$mode\tbolsas=$bstr")
        for key in sort(collect(keys(agg)), by = string)
            (k, w, sp, chc, chv, u) = key
            println(LOG[], "$inst\t$mode\tcierre=$k\tvars=$w\tspan=$sp\tcadena=$chc\tcadena_falsea=$chv\tusado=$u\tn=$(agg[key])\tej=$(ex[key])")
        end
        flush(LOG[])
        val(c) = (bags === nothing && endswith(string(c), "_b")) ? "-" : get(C, c, 0)
        return (truth, SatMachine.have_solution(machine), bstr == "-" ? "-" : length(bags),
                (val(c) for c in cols[2:end])..., round(t, digits = 1), round(Int, Sys.maxrss() / 2^20))
    end
    close(LOG[])
end

main()
