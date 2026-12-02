"""Worst local configuration for the random-order entropy bound when the matching digraph D may contain directed
3-cycles (bipartite B of girth >= 6, i.e. G of girth >= 5), but no 2-cycles and no K_{2,2} (two vertices with two common
out-neighbours, which would be a 4-cycle of B).
At the reveal of v: alternates j=1,2 via arcs v->w_j.  Necessary condition C_j: w_j unrevealed, some out-neighbour of w_j
unrevealed, some in-neighbour of v unrevealed.  E[log2(1 + #C_j)] with all other vertices independently unrevealed with
probability p, integrated over p in [0,1].  Compare the maximum with 2/3 (and with J = 0.62628 for girth >= 7)."""
import itertools, math
from fractions import Fraction

def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): out[i + j] += x * y
    return out
def integrate(poly): return sum(c / (k + 1) for k, c in enumerate(poly))

def expectation(cfg):
    """cfg: dict with lists in_v (2 names), out_w1 (2 names), out_w2 (2 names); names are strings; 'w1','w2' special."""
    names = sorted(set(cfg["in_v"]) | set(cfg["out_w1"]) | set(cfg["out_w2"]) | {"w1", "w2"})
    total = [0.0] * (len(names) + 1)       # polynomial in p, coefficients
    for bits in itertools.product((0, 1), repeat=len(names)):
        un = dict(zip(names, bits))
        I = any(un[u] for u in cfg["in_v"])
        C1 = un["w1"] and any(un[x] for x in cfg["out_w1"]) and I
        C2 = un["w2"] and any(un[x] for x in cfg["out_w2"]) and I
        val = math.log2(1 + C1 + C2)
        if val == 0: continue
        k = sum(bits)
        # probability p^k (1-p)^(m-k)
        poly = [1.0]
        for _ in range(k): poly = poly_mul(poly, [0.0, 1.0])
        for _ in range(len(names) - k): poly = poly_mul(poly, [1.0, -1.0])
        for i, c in enumerate(poly): total[i] += val * c
    return integrate(total)

def valid(cfg):
    out = {"v": ["w1", "w2"], "w1": cfg["out_w1"], "w2": cfg["out_w2"]}
    for u in cfg["in_v"]: out.setdefault(u, [])
    # u -> v arcs
    arcs = set()
    for x, ys in out.items():
        for y in ys: arcs.add((x, y))
    for u in cfg["in_v"]: arcs.add((u, "v"))
    # no loops, no 2-cycles
    for (x, y) in arcs:
        if x == y or (y, x) in arcs: return False
    # out-degree <= 2 (by construction), in-degree <= 2
    indeg = {}
    for (x, y) in arcs: indeg[y] = indeg.get(y, 0) + 1
    if any(d > 2 for d in indeg.values()): return False
    # no K_{2,2}: two distinct vertices with >= 2 common out-neighbours
    outs = {}
    for (x, y) in arcs: outs.setdefault(x, set()).add(y)
    for a, b in itertools.combinations(outs, 2):
        if len(outs[a] & outs[b]) >= 2: return False
    # distinct out-neighbours / in-neighbours
    if len(set(cfg["in_v"])) < len(cfg["in_v"]) or len(set(cfg["out_w1"])) < 2 or len(set(cfg["out_w2"])) < 2: return False
    if "v" in cfg["out_w1"] or "v" in cfg["out_w2"]: return False
    if "w1" in cfg["in_v"] or "w2" in cfg["in_v"]: return False
    return True

best = (0, None); results = []
pool = ["u1", "u2", "w1", "w2", "a", "b", "c", "d"]
for o1 in itertools.permutations(pool, 2):
    for o2 in itertools.permutations(pool, 2):
        if o1[0] > o1[1] or o2[0] > o2[1]: continue
        cfg = {"in_v": ["u1", "u2"], "out_w1": list(o1), "out_w2": list(o2)}
        if "w1" in o1 or "w2" in o2: continue
        if not valid(cfg): continue
        val = expectation(cfg)
        results.append((val, cfg))
        if val > best[0]: best = (val, cfg)
results.sort(key=lambda t: -t[0])
print("number of configurations:", len(results))
for val, cfg in results[:8]: print(f"  {val:.5f}  {cfg}")
gfree = [v for v, c in results if not (set(c['out_w1']) & {'u1','u2'}) and not (set(c['out_w2']) & {'u1','u2'}) and 'w1' not in c['out_w2'] and 'w2' not in c['out_w1'] and not (set(c['out_w1']) & set(c['out_w2']))]
print("girth>=7-type configuration (all distinct):", max(gfree) if gfree else None, " (README J = 0.62628)")
print("worst =", best[0], "vs 2/3 =", 2/3)
