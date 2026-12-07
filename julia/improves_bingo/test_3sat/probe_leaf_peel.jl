# Hojas del grafo de apoyos (camino 5 de docs/plans/pending_explore_path.md; 7-dic-2026, rama reader-window).
# Espejo de lean/improves_bingo/AbsSatBingo/Model/SupportGraph.lean (`SuppG`, `Peel`) y ZombieMin.lean (`dropRev`).
#
#   PROBE_MAP=bin PROBE_DIRS=../../lean/improves_bingo/scripts/cnf/tree,../../lean/improves_bingo/scripts/cnf/bags \
#     PROBE_ONLY=tree3.cnf,tree3_pad.cnf,… RAM_MB=3000 \
#     test_3sat/run_capped.sh 3500 3600 julia --heap-size-hint=3G --project=. test_3sat/probe_leaf_peel.jl <salida.tsv>
#
# Modo :off en todo (máquina, review, pines): el de `run φ` / `readG` / `filterAll` en Lean.
#
# Poblaciones:
#   (i)  `Visited`: el estado final revisado entero y cada pin válido que prueba el lector (el de `readG`: primer paso
#        con elección, cada vivo de ese paso con un filtro y un review; sigue por el primero válido).
#   (ii) `dropRev` de un vivo: para cada estado de (i) y cada vivo `y`, quitar `y` del grafo de owners y revisar; solo
#        los que quedan válidos.
#
# Exigencias del cierre (las cinco de `SecStruct`, sobre V = vivos y las aristas entre ellos), con su paso de testigo:
#   pair (a, b, l): vecino común en el paso l;  nodeP / nodeS: padre / hijo de documento poseído;
#   par / son (a, b): padre / hijo de documento de a poseído por a y por b (a ≠ b).
# Solo cuentan las de pasos de testigo «con elección» (≥ 2 vivos, a nivel de PathNodeId, como `PinnedFrom`).
#   req1 / req2 / req0   exigencias con 1 testigo / ≥ 2 / ninguno (req0 > 0 sería un estado no cerrado); las parejas
#                        con el testigo en el paso de a o de b no cuentan (su testigo es a o b)
#   u_<tipo>             de las req1, cuántas de cada tipo (pair, nodeP, nodeS, par, son)
#   sw                   estados en que toda exigencia con elección tiene ≥ 2 testigos (SecondWitness)
#   leaf                 estados con alguna hoja de SuppG (vivo sin aristas de entrada)
#   peel / nopeel        quitando hojas una a una (la primera en orden fijo) se llega / no se llega a un vivo por paso
#   stuck                histograma «paso más bajo con ≥ 2 vivos cuando se acaban las hojas» (paso:veces)
#   pw0                  durante el desmontaje, alguna exigencia sin testigo (no debe pasar: `closedOn_erase`)
include(joinpath(@__DIR__, "..", "src/main.jl"))
include(joinpath(@__DIR__, "probes_lib.jl"))
const OUT = abspath(ARGS[1])
const PG = PathOwnersGraph
const C = Dict{Symbol, Int}()
const STUCK = Dict{String, Dict{Int, Int}}()
bump(k, n = 1) = (C[k] = get(C, k, 0) + n)
const RAM_MB = parse(Int, get(ENV, "RAM_MB", "3000"))
ram_check() = Sys.maxrss() / 2^20 < RAM_MB || error("RAM: maxrss $(round(Int, Sys.maxrss() / 2^20)) MB > $RAM_MB MB")

alive_at(h, s) = collect(get(h.og.alive, s, PathNodeId[]))
alive_all(h) = Set(x for s in values(h.og.alive) for x in s)
adj(h, x, w) = PG.has_edge(h.og, x, w)
docnode(h, x) = PathCollectionLines.get_node(h.table_lines, x)
review_all!(g) = (g.review_owners = true; GraphPath.make_review_owners!(g); g)

"""Las exigencias del cierre de V: (a, b, paso del testigo, testigos)."""
function requirements(h, V :: Set{PathNodeId})
    cs = h.current_step
    byst = Dict{Int, Vector{PathNodeId}}()
    for x in V; push!(get!(byst, x.id.step, PathNodeId[]), x); end
    reqs = Tuple{PathNodeId, PathNodeId, Int, Vector{PathNodeId}, Symbol}[]
    for a in V
        nbrs = [b for b in V if adj(h, a, b)]           # incluye a (reflexiva)
        for b in nbrs, l in 0:(cs - 1)
            node_ord_ok = a == b || PG.node_ord(a) < PG.node_ord(b)   # cada pareja una vez
            node_ord_ok || continue
            push!(reqs, (a, b, l, [r for r in get(byst, l, PathNodeId[]) if adj(h, a, r) && adj(h, b, r)], :pair))
        end
        n = docnode(h, a)
        n === nothing && continue
        ps = [p for p in n.parents if p in V && adj(h, a, p)]
        ss = [s for s in n.sons if s in V && adj(h, a, s)]
        a.parent_id === nothing || push!(reqs, (a, a, a.id.step - 1, ps, :nodeP))
        a.id.step != cs - 1 && push!(reqs, (a, a, a.id.step + 1, ss, :nodeS))
        for b in nbrs
            b == a && continue
            a.id.step >= 1 && push!(reqs, (a, b, a.id.step - 1, [p for p in ps if adj(h, p, b)], :par))
            a.id.step + 1 < cs && push!(reqs, (a, b, a.id.step + 1, [s for s in ss if adj(h, s, b)], :son))
        end
    end
    return reqs, byst
end

"""Las aristas de entrada de SuppG: y con alguna exigencia de otro (a, b ≠ y) de testigo único y."""
function in_edges(reqs)
    has_in = Set{PathNodeId}()
    for (a, b, _, w, _) in reqs
        length(w) == 1 || continue
        y = w[1]
        (y != a && y != b) && push!(has_in, y)
    end
    return has_in
end

"""(ok, paso de atasco, alguna exigencia sin testigo)."""
function peel(h, V0 :: Set{PathNodeId})
    V = copy(V0); w0 = false
    while true
        ram_check()
        reqs, byst = requirements(h, V)
        any(r -> isempty(r[4]), reqs) && (w0 = true)
        multi = sort([s for (s, xs) in byst if length(xs) >= 2])
        isempty(multi) && return (true, -1, w0)
        has_in = in_edges(reqs)
        leaves = sort([y for y in V if !(y in has_in)], by = string)
        isempty(leaves) && return (false, first(multi), w0)
        delete!(V, first(leaves))
    end
end

function measure!(h, pre :: String)
    V = alive_all(h)
    reqs, byst = requirements(h, V)
    bump(Symbol(pre, :st))
    sw = true
    for (a, b, l, w, kind) in reqs
        length(get(byst, l, PathNodeId[])) >= 2 || continue
        (kind == :pair && (l == a.id.step || l == b.id.step)) && continue   # el testigo es a o b
        k = length(w)
        bump(Symbol(pre, k == 0 ? :req0 : k == 1 ? :req1 : :req2))
        k == 1 && bump(Symbol(pre, :u_, kind))
        k == 1 && (sw = false)
    end
    sw && bump(Symbol(pre, :sw))
    has_in = in_edges(reqs)
    any(y -> !(y in has_in), V) && bump(Symbol(pre, :leaf))
    ok, st, w0 = peel(h, V)
    bump(Symbol(pre, ok ? :peel : :nopeel))
    w0 && bump(Symbol(pre, :pw0))
    if !ok
        d = get!(STUCK, pre, Dict{Int, Int}())
        d[st] = get(d, st, 0) + 1
    end
end

"""Los estados de `Visited` que toca el lector, y su resultado."""
function reader_states(g0)
    h = review_all!(deepcopy(g0))
    h.is_valid || return GraphPath.GPath[], :invalid
    out = [h]
    while true
        ram_check()
        k = nothing
        for s in 0:(h.current_step - 1)
            if length(unique(q -> q.id, alive_at(h, s))) >= 2
                k = s; break
            end
        end
        k === nothing && return out, :ok
        next = nothing
        for q in sort(alive_at(h, k), by = string)
            h2 = deepcopy(h)
            GraphPath.filter!(h2, SetNodesId([q.id]))
            if h2.is_valid
                push!(out, h2)
                next === nothing && (next = h2)
            end
        end
        next === nothing && return out, :stuck
        h = next
    end
end

function drop_rev(h, y)
    h2 = deepcopy(h)
    GraphPath.remove_node_owner!(h2, y; rule = :require)
    h2.review_owners = true
    GraphPath.make_review_owners!(h2)
    return h2
end

function main()
    _, loader, _ = ProbeLib.map_of_env()
    base = [:st, :req1, :req2, :req0, :u_pair, :u_nodeP, :u_nodeS, :u_par, :u_son, :sw, :leaf, :peel, :nopeel, :pw0]
    cols = [:finals; :rd_ok; :rd_stuck; [Symbol(:i_, x) for x in base]; [Symbol(:ii_, x) for x in base]]
    header = "instance\t" * join(string.(cols), "\t") * "\ti_stuck\tii_stuck\tsecs\tmaxrss_mb"
    ProbeLib.run_instances(OUT, header; files = ProbeLib.corpus()) do path, _
        empty!(C); empty!(STUCK)
        PG.FORBID[] = :off
        machine = SatMachine.new(loader(path))
        t = @elapsed begin
            redirect_stdout(devnull) do
                SatMachine.run!(machine)
            end
            for g0 in SatMachine.get_gpath_solutions(machine)
                bump(:finals)
                sts, r = reader_states(g0)
                r == :invalid || bump(Symbol(:rd_, r))
                for h in sts
                    measure!(h, "i_")
                    for y in sort(collect(alive_all(h)), by = string)
                        h2 = drop_rev(h, y)
                        h2.is_valid && measure!(h2, "ii_")
                    end
                end
            end
        end
        hist(p) = join(("$k:$v" for (k, v) in sort(collect(get(STUCK, p, Dict{Int, Int}())))), ",")
        return ((get(C, c, 0) for c in cols)..., isempty(hist("i_")) ? "-" : hist("i_"),
                isempty(hist("ii_")) ? "-" : hist("ii_"), round(t, digits = 1), round(Int, Sys.maxrss() / 2^20))
    end
end

main()
