"""Ladder gadgets L_k (2 x (k+1) grid, k squares) with 4 legs at the corners.  For each k compute the pattern counts and
the cheapest dominating replacement multiset using allowed replacements:
  pairings LR (left ports together, right ports together), TB (top pair, bottom pair), CR (crossing), each removing all
  2(k+1) vertices (weight 2^{-2(k+1)/3});
  dumbbells (2 new adjacent vertices, each joined to two ports) in the 3 orientations, weight 2^{(2-2(k+1))/3}.
Integer program solved by brute force over small multiplicities."""
import sys, itertools, math
sys.path.insert(0, "runs")
import gadgets as g

def ladder(k):
    adj = {}
    T = [f"t{j}" for j in range(k + 1)]; B = [f"b{j}" for j in range(k + 1)]
    for v in T + B: adj[v] = []
    def add(u, v): adj[u].append(v); adj[v].append(u)
    for j in range(k + 1):
        add(T[j], B[j])
        if j < k: add(T[j], T[j + 1]); add(B[j], B[j + 1])
    legs = [(T[0], "P0"), (B[0], "P1"), (T[k], "P2"), (B[k], "P3")]   # 0 top-left, 1 bottom-left, 2 top-right, 3 bottom-right
    for p in ("P0", "P1", "P2", "P3"): adj[p] = []
    for x, p in legs: adj[x].append(p)
    return adj, set(T + B), legs

def dumbbell_patterns(sideA, sideB):
    """p ~ ports sideA (2 legs), q ~ ports sideB, p ~ q.  Singles through pq: (i,j) i in A, j in B.  Double: A-pair & B-pair."""
    out = {}
    for i in sideA:
        for j in sideB: out[frozenset([frozenset((i, j))])] = 1
    out[frozenset([frozenset(sideA), frozenset(sideB)])] = 1
    return out

REPL = {
    "LR": (g.matching_gadget_patterns([(0, 1), (2, 3)], 4), 0),
    "TB": (g.matching_gadget_patterns([(0, 2), (1, 3)], 4), 0),
    "CR": (g.matching_gadget_patterns([(0, 3), (1, 2)], 4), 0),
    "dLR": (dumbbell_patterns((0, 1), (2, 3)), 2),
    "dTB": (dumbbell_patterns((0, 2), (1, 3)), 2),
    "dCR": (dumbbell_patterns((0, 3), (1, 2)), 2),
}
fmt = lambda pat: tuple(sorted(tuple(sorted(p)) for p in pat))

def best_cover(cX, nX, allowed, maxmult=6):
    names = [r for r in allowed]
    best = None
    for mult in itertools.product(range(maxmult + 1), repeat=len(names)):
        w = sum(m * 2 ** ((REPL[r][1] - nX) / 3) for m, r in zip(mult, names))
        if best is not None and w >= best[0]: continue
        ok = all(c <= sum(m * REPL[r][0].get(pi, 0) for m, r in zip(mult, names)) for pi, c in cX.items())
        if ok: best = (w, dict((r, m) for r, m in zip(names, mult) if m))
    return best

if __name__ == "__main__":
    for k in range(1, 8):
        adj, X, legs = ladder(k)
        cX = g.path_families(adj, X, legs)
        nX = len(X)
        print(f"k={k} (n_X={nX}): patterns {dict((fmt(p), c) for p, c in sorted(cX.items(), key=lambda t: fmt(t[0])))}")
        for allowed in (["LR", "TB", "CR"], ["LR"], ["LR", "TB"], ["LR", "CR"], ["LR", "dTB", "dCR"], ["LR", "dLR", "dTB", "dCR"],
                        ["dLR", "dTB", "dCR"]):
            b = best_cover(cX, nX, allowed, maxmult=4 if len(allowed) > 3 else 6)
            print(f"     allowed {allowed}: {'none' if b is None else f'weight {b[0]:.3f} {b[1]}'}")
