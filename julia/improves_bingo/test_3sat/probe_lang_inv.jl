# El invariante de línea para «Coh sin hipótesis» (8-dic-2026, rama reader-window; camino 1, objetivo A).
#
#   PROBE_MAP=bin PROBE_DIRS=../../lean/improves_bingo/scripts/cnf/lang PROBE_ONLY=… \
#     test_3sat/run_capped.sh 3500 3600 julia --heap-size-hint=3G --project=. test_3sat/probe_lang_inv.jl <salida.tsv>
#
# Con FORBID = MODE (por defecto :on, el de `runM .on`). En CADA entrada de CADA línea de la máquina (antes de mandarla
# al paso siguiente), y en cada remitente filtrado por el requisito de cada destino (`flt`, Lean `filterAllOn`):
#   ent / flt                 estados mirados
#   *_sel_viol   alguna pareja de vecinos (o vivo solo) cuyas ventanas, con la clave de la entrada, no caben en una
#                asignación (Lean `Snd φ (fun a => selOfAssign φ a (T-1) = key)`); en `flt` también con el requisito
#   *_pair_viol  alguna pareja de vecinos sin vecino común en algún paso (Lean `PairCl`)
#   *_np_viol    algún vivo con la ventana prohibida (Lean `NoProhib`)
#   flt_novict   filtros que no mataron a nadie (el caso de `snd_filter` que usaba la completitud)
using Random
const OUT = abspath(ARGS[1])
include(joinpath(@__DIR__, "..", "src/main.jl"))
include(joinpath(@__DIR__, "probes_lib.jl"))
const PG = PathOwnersGraph
const C = Dict{Symbol, Int}()
bump(k, n = 1) = (C[k] = get(C, k, 0) + n)
const RAM_MB = parse(Int, get(ENV, "RAM_MB", "3000"))
ram_check() = Sys.maxrss() / 2^20 < RAM_MB || error("RAM: maxrss $(round(Int, Sys.maxrss() / 2^20)) MB > $RAM_MB MB")
const MODE = Symbol(get(ENV, "MODE", "on"))

function load_cnf(path)
    n = 0; cls = Vector{Vector{Int}}()
    for line in eachline(path)
        s = strip(line); (isempty(s) || s[1] in ('c', '%')) && continue
        if s[1] == 'p'; n = parse(Int, split(s)[3]); continue; end
        l = [parse(Int, t) for t in split(s) if t != "0"]; isempty(l) || push!(cls, l)
    end
    return n, cls
end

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

"""Añade a `C` lo que dice el nodo de mapa `id`; false si choca."""
function add_node!(Cs, n, cls, id)
    id === nothing && return true
    lit = lit_of(n, cls, Int(id.step), Int(id.index))
    lit === nothing && return id.index == 0
    haskey(Cs, lit.first) && Cs[lit.first] != lit.second && return false
    Cs[lit.first] = lit.second
    return true
end

fits(n, cls, ids) = (Cs = Dict{Int, Bool}(); all(id -> add_node!(Cs, n, cls, id), ids))
win(x) = (x.id, x.parent_id, x.gparent_id)

adj(og, x, w) = x == w ? PG.is_alive(og, x) : haskey(og.edges, PG.edge_key(x, w))

function check!(pre, h, n, cls, extra)
    K(x) = Symbol(pre, x)
    bump(K(:st))
    og = h.og
    alive = [x for (_, ids) in og.alive for x in ids]
    pairs = [(x, x) for x in alive]
    for e in values(og.edges)
        (PG.is_alive(og, e.a) && PG.is_alive(og, e.b)) && push!(pairs, (e.a, e.b))
    end
    any(p -> !fits(n, cls, [win(p[1])..., win(p[2])..., extra...]), pairs) && bump(K(:sel_viol))
    steps = sort(collect(keys(og.alive)))
    bad = false
    for (x, w) in pairs, l in steps
        l < h.current_step || continue
        any(s -> adj(og, x, s) && adj(og, w, s), og.alive[l]) || (bad = true; break)
    end
    bad && bump(K(:pair_viol))
    m = length(cls)
    np = any(x -> begin
        o = Int(x.id.step) - 2n - 2
        0 <= o < 3m && o % 3 == 2 && x.id.index == 0 && x.parent_id !== nothing && x.parent_id.index == 0 &&
            x.gparent_id !== nothing && x.gparent_id.index == 0
    end, alive)
    np && bump(K(:np_viol))
end

function main()
    _, loader, _ = ProbeLib.map_of_env()
    cols = [:ent_st, :ent_sel_viol, :ent_pair_viol, :ent_np_viol, :flt_st, :flt_novict, :flt_sel_viol,
            :flt_pair_viol, :flt_np_viol]
    header = "instance\tmode\ttruth\tmachine\t" * join(string.(cols), "\t") * "\tsecs\tmaxrss_mb"
    ProbeLib.run_instances(OUT, header; files = ProbeLib.corpus()) do path, _
        empty!(C)
        n, cls = load_cnf(path)
        truth = any(b -> all(c -> any(l -> (l > 0) == b[abs(l)], c), cls), Iterators.product(fill((false, true), n)...))
        PG.FORBID[] = MODE
        gmap = loader(path)
        machine = SatMachine.new(gmap)
        t = @elapsed begin
            redirect_stdout(devnull) do
                SatMachine.init!(machine)
                while !SatMachine.is_finished(machine) && SatMachine.have_gpaths_step(machine)
                    ram_check()
                    CollectionTimeline.for_each_gpath(machine.timeline, machine.current_step, function (g)
                        key = g.map_parent_id
                        check!(:ent_, g, n, cls, (key,))
                        mnode = SatMachine.map_get_node(machine.gmap, key)
                        for d in mnode.sons
                            reqs = SatMachine.map_get_node(machine.gmap, d).requires
                            h = deepcopy(g)
                            before = sum(length, values(h.og.alive))
                            GraphPath.filter!(h, reqs)
                            h.is_valid || continue
                            sum(length, values(h.og.alive)) == before && bump(:flt_novict)
                            check!(:flt_, h, n, cls, (key, reqs...))
                        end
                    end)
                    SatMachine.make_step!(machine)
                end
                if SatMachine.have_gpaths_step(machine)
                    CollectionTimeline.for_each_gpath(machine.timeline, machine.current_step, g ->
                        check!(:ent_, g, n, cls, (g.map_parent_id,)))
                end
            end
        end
        res = (MODE, truth, SatMachine.have_solution(machine), (get(C, c, 0) for c in cols)...,
               round(t, digits = 1), round(Int, Sys.maxrss() / 2^20))
        PG.FORBID[] = :off
        return res
    end
end

main()
