# ¿El pin :off es más permisivo que el :on? (8-dic-2026, rama reader-window; camino 1, objetivo B.)
#
#   PROBE_MAP=bin PROBE_DIRS=../../lean/improves_bingo/scripts/cnf/lang PROBE_ONLY=… \
#     test_3sat/run_capped.sh 3500 3600 julia --heap-size-hint=3G --project=. test_3sat/probe_lang_modes.jl <salida.tsv>
#
# Desde cada estado final de la máquina `:on` (revisado entero), cada vivo `q` de cada paso de variable, y cada pareja
# de esos pines (el segundo sobre el estado del primero, en el mismo modo), se fija con un filtro y un review en los dos
# modos (Lean `pinOn` con `FORBID = :on`, `filterAll` con `FORBID = :off`):
#   pins          pines probados (sueltos y en pareja)
#   on_valid / off_valid   válidos en cada modo
#   off_only      válidos en :off e inválidos en :on (el :off es más permisivo)
#   on_only       válidos en :on e inválidos en :off
#   off_alive_gt  pines válidos en los dos en que el :off deja más vivos
include(joinpath(@__DIR__, "..", "src/main.jl"))
include(joinpath(@__DIR__, "probes_lib.jl"))
const OUT = abspath(ARGS[1])
const PG = PathOwnersGraph
const C = Dict{Symbol, Int}()
bump(k, n = 1) = (C[k] = get(C, k, 0) + n)
const RAM_MB = parse(Int, get(ENV, "RAM_MB", "3000"))
ram_check() = Sys.maxrss() / 2^20 < RAM_MB || error("RAM: maxrss $(round(Int, Sys.maxrss() / 2^20)) MB > $RAM_MB MB")

nalive(h) = sum(length, values(h.og.alive))
alive_at(h, s) = collect(get(h.og.alive, s, PathNodeId[]))

function pin(h, id, mode)
    PG.FORBID[] = mode
    h2 = deepcopy(h)
    GraphPath.filter!(h2, SetNodesId([id]))
    PG.FORBID[] = :on
    return h2
end

function compare!(hon, hoff, id)
    a = pin(hon, id, :on); b = pin(hoff, id, :off)
    bump(:pins)
    a.is_valid && bump(:on_valid)
    b.is_valid && bump(:off_valid)
    (b.is_valid && !a.is_valid) && bump(:off_only)
    (a.is_valid && !b.is_valid) && bump(:on_only)
    (a.is_valid && b.is_valid && nalive(b) > nalive(a)) && bump(:off_alive_gt)
    return a, b
end

function main()
    _, loader, _ = ProbeLib.map_of_env()
    cols = [:finals, :pins, :on_valid, :off_valid, :off_only, :on_only, :off_alive_gt]
    header = "instance\t" * join(string.(cols), "\t") * "\tsecs\tmaxrss_mb"
    ProbeLib.run_instances(OUT, header; files = ProbeLib.corpus()) do path, _
        empty!(C)
        n = parse(Int, split(first(l for l in eachline(path) if startswith(l, "p")))[3])
        PG.FORBID[] = :on
        machine = SatMachine.new(loader(path))
        t = @elapsed begin
            redirect_stdout(devnull) do
                SatMachine.run!(machine)
            end
            for g0 in SatMachine.get_gpath_solutions(machine)
                bump(:finals)
                g = deepcopy(g0); g.review_owners = true; GraphPath.make_review_owners!(g)
                g.is_valid || continue
                ids = [q.id for v in 1:n for q in unique(q -> q.id, alive_at(g, 2v - 1))]
                for (i, id) in enumerate(ids)
                    ram_check()
                    a, b = compare!(g, g, id)
                    for id2 in ids[i+1:end]
                        id2.step == id.step && continue
                        (a.is_valid && b.is_valid) || continue
                        compare!(a, b, id2)
                    end
                end
            end
        end
        PG.FORBID[] = :off
        return ((get(C, c, 0) for c in cols)..., round(t, digits = 1), round(Int, Sys.maxrss() / 2^20))
    end
end

main()
