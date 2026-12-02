"""Recursive upper bound for f(H) = alpha^{-(e - v/2)} pm(H), H C4-free (triangle-free), max degree <= 3, to test
whether the following argument proves  (B*): f(H) <= alpha^{-1} for connected H with a vertex of degree <= 2, H not in
{K2, C6, J}.

Rules (each is an exact identity for pm, combined with ABW(a) / Alon-Friedland: f <= 1 for every C4-free graph):
  COMP  f multiplies over components.
  NODEF a component with min degree 3: f <= 1.
  DEG1  degree-1 vertex z with neighbour w: f(H) = alpha^{-(d(w)-1)} f(H - z - w).
  CONTR degree-2 vertex x (neighbours y1, y2) on no 6-cycle: pm(H) = pm(H/(y1 x y2)), e - v/2 drops by 1, the
        contraction is C4-free, so f(H) <= alpha^{-1}.
  PATH  adjacent degree-2 vertices x, x' (outer neighbours y, y') not on a common 6-cycle with y ~/~ y': replace by edge
        yy': f(H) = alpha^{-1} f(H'') <= alpha^{-1}.
  EXP   expand at a degree-2 vertex x:  f(H) = sum_i alpha^{-d(y_i)} f(H - x - y_i).
  BASE  exact value for small components (<= 10 vertices) or K2/C6/J.
"""
import sys, itertools, collections, functools
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count
ALPHA = 2 ** (1 / 3)

def fexact(H):
    return pm_count(H) * ALPHA ** (-(H.number_of_edges() - H.number_of_nodes() / 2))

def on_6cycle(H, x):
    """does vertex x lie on a 6-cycle x - y1 - a - b - c - y2 - x of H?"""
    for y1, y2 in itertools.combinations(list(H[x]), 2):
        for a in H[y1]:
            if a in (x, y2): continue
            for b in H[a]:
                if b in (x, y1, y2): continue
                for c in H[b]:
                    if c in (x, y1, a): continue
                    if c != y2 and H.has_edge(c, y2): return True
    return False

def path_on_6cycle(H, x, xp):
    y = next(w for w in H[x] if w != xp); yp = next(w for w in H[xp] if w != x)
    # 6-cycle through x, x': y - x - x' - y' - a - b - y  (path of length 3 from y' to y avoiding x, x')
    for a in H[yp]:
        if a in (x, xp, y): continue
        for b in H[a]:
            if b in (x, xp, yp): continue
            if H.has_edge(b, y): return True
    return False

STATS = collections.Counter()

def bound(H, depth=0):
    if H.number_of_nodes() == 0: return 1.0
    comps = list(nx.connected_components(H))
    if len(comps) > 1:
        STATS["COMP"] += 1
        r = 1.0
        for c in comps: r *= bound(H.subgraph(c).copy(), depth + 1)
        return r
    degs = dict(H.degree())
    if min(degs.values()) == 0: return 0.0
    if H.number_of_nodes() % 2 == 1: return 0.0
    if min(degs.values()) >= 3: STATS["NODEF"] += 1; return 1.0
    if H.number_of_nodes() <= 10: STATS["BASE"] += 1; return fexact(H)
    # DEG1
    for z, d in degs.items():
        if d == 1:
            w = next(iter(H[z])); dw = degs[w]
            STATS["DEG1"] += 1
            H2 = H.copy(); H2.remove_nodes_from([z, w])
            return ALPHA ** (-(dw - 1)) * bound(H2, depth + 1)
    deg2 = [x for x, d in degs.items() if d == 2]
    # CONTR
    for x in deg2:
        if not on_6cycle(H, x):
            STATS["CONTR"] += 1; return ALPHA ** -1
    # PATH
    for x in deg2:
        for xp in H[x]:
            if degs[xp] == 2:
                y = next(w for w in H[x] if w != xp); yp = next(w for w in H[xp] if w != x)
                if y != yp and not H.has_edge(y, yp) and not path_on_6cycle(H, x, xp):
                    STATS["PATH"] += 1; return ALPHA ** -1
    # EXP at a Type I vertex if possible
    typeI = [x for x in deg2 if all(degs[y] == 3 for y in H[x])]
    x = typeI[0] if typeI else deg2[0]
    STATS["EXP" + ("I" if typeI else "II")] += 1
    tot = 0.0
    for y in list(H[x]):
        H2 = H.copy(); H2.remove_nodes_from([x, y])
        tot += ALPHA ** (-degs[y]) * bound(H2, depth + 1)
    return tot

if __name__ == "__main__":
    import random
    rng = random.Random(4)
    graphs = {"heawood": nx.heawood_graph(), "pappus": nx.pappus_graph(), "desargues": nx.desargues_graph(),
              "MK": nx.LCF_graph(16, [5, -5], 8), "F26A": nx.LCF_graph(26, [-7, 7], 13), "dodecahedron": nx.dodecahedral_graph(),
              "petersen": nx.petersen_graph(), "nauru": nx.LCF_graph(24, [5, -9, 7, -7, 9, -5], 4), "mcgee": nx.LCF_graph(24, [12, 7, -7], 8)}
    for n in (14, 20, 26):
        c = 0
        while c < 10:
            G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
            if nx.is_connected(G) and nx.girth(G) >= 5: graphs[f"r{n}_{c}"] = G; c += 1
    worst = []
    for name, G in graphs.items():
        G = nx.convert_node_labels_to_integers(nx.Graph(G))
        for e in list(G.edges())[:4]:
            H = G.copy(); H.remove_edge(*e)
            if any((set(H[b]) & set(H[d])) - {a} for a in H for b, d in itertools.combinations(list(H[a]), 2)): continue
            STATS.clear()
            b = bound(H)
            fx = fexact(H) if H.number_of_nodes() <= 26 else None
            worst.append((b, name, fx, dict(STATS)))
    worst.sort(reverse=True, key=lambda t: t[0])
    print("alpha^-1 =", ALPHA ** -1)
    for b, name, fx, st in worst[:12]:
        print(f"  {name:12s} recursive bound {b:.4f}  exact f {fx if fx is None else round(fx, 4)}  rules {st}")
    print("violations (bound > alpha^-1 + 1e-9):", sum(1 for t in worst if t[0] > ALPHA ** -1 + 1e-9), "of", len(worst))
