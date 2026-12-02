"""Check of the (B*) induction step.  For each connected graph H (girth >= 5, max deg <= 3, min deg <= 2, not K2/C6/J)
determine the case of the proof and verify the case inequality using ONLY:
   Lemma A: f(X) <= 1 for every graph X without 4-cycles  (Araujo-Balogh-Wang 6(a) + Alon-Friedland);
   IH:      f(K) <= alpha^{-1} for every connected component K of a child that is in the class and not exceptional;
   exact f for exceptional components (K2, C6: 1;  J: 3 alpha^{-5}).
If the abstract bound exceeds alpha^{-1}, the instance must belong to one of the finite families checked separately;
we then confirm the exact f(H) <= alpha^{-1}.  Reports how often each case occurs and any genuine failure."""
import sys, itertools, collections, random
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count
from bstar import on_6cycle
from bstar_families import is_exceptional, girth_ge5
ALPHA = 2 ** (1 / 3)
USE_C2 = False     # the proof no longer uses the contraction case

def fexact(H):
    H = nx.convert_node_labels_to_integers(H)
    return pm_count(H) * ALPHA ** (-(H.number_of_edges() - H.number_of_nodes() / 2))

def child_bound(X):
    """bound on f(X) for a child X using IH / exact values for exceptional components / 0 for odd or K1 components"""
    b = 1.0
    for c in nx.connected_components(X):
        K = X.subgraph(c)
        if K.number_of_nodes() % 2 == 1: return 0.0
        if is_exceptional(K): b *= fexact(K)
        elif min(d for _, d in K.degree()) <= 2: b *= ALPHA ** -1
        else: raise AssertionError("child component with min degree 3 cannot occur (H connected)")
    return b

def case_bound(H):
    degs = dict(H.degree())
    if H.number_of_nodes() % 2: return "odd", 0.0
    for z, d in degs.items():
        if d == 1:
            w = next(iter(H[z])); return "C1", ALPHA ** (-(degs[w] - 1))
    deg2 = [x for x, d in degs.items() if d == 2]
    if USE_C2:
        for x in deg2:
            if not on_6cycle(H, x): return "C2", ALPHA ** -1
    if all(d == 2 for d in degs.values()):          # H is a cycle C_m (m even >= 8 here): phi = 2 alpha^{-m/2}
        return "CYC", 2 * ALPHA ** (-H.number_of_nodes() / 2)
    typeI = [x for x in deg2 if all(degs[y] == 3 for y in H[x])]
    best = None
    for x in typeI:      # Case 3: any Type I vertex may be used; take the best
        tot = 0.0
        for y in H[x]:
            X = H.copy(); X.remove_nodes_from([x, y]); tot += ALPHA ** -3 * child_bound(X)
        best = tot if best is None else min(best, tot)
    if best is not None: return "C3", best
    # Case 4: maximal paths of degree-2 vertices
    seen = set(); bestb = None; label = None
    for x in deg2:
        if x in seen: continue
        # walk to the path ends
        path = [x]; seen.add(x)
        for direction in (0, 1):
            cur = x; prev = None
            while True:
                nb = [w for w in H[cur] if w != prev and w not in path]
                nxt = [w for w in nb if degs[w] == 2 and w not in seen]
                if not nxt: break
                prev, cur = cur, nxt[0]
                seen.add(cur)
                if direction == 0: path.append(cur)
                else: path.insert(0, cur)
        t = len(path)
        ends = [w for w in H[path[0]] if w not in path] , [w for w in H[path[-1]] if w not in path]
        if not ends[0] or not ends[1]: continue
        y, z = ends[0][0], ends[1][0]
        if t == 2:
            x1, x2 = path
            X1 = H.copy(); X1.remove_nodes_from([x1, x2])
            X2 = H.copy(); X2.remove_nodes_from([x1, x2, y, z])
            b = ALPHA ** -2 * child_bound(X1) + ALPHA ** (-(degs[y] + degs[z] - 1)) * child_bound(X2); lab = "C4a"
        elif t == 3:
            b = ALPHA ** -4 * 2; lab = "C4b3"
        else:
            x1, x2, x3, x4 = path[:4]
            A = H.copy(); A.remove_nodes_from([x1, x2, x3, x4])
            B = H.copy(); B.remove_nodes_from([y, x1, x2, x3])
            b = ALPHA ** -3 * child_bound(A) + ALPHA ** -4 * child_bound(B); lab = "C4b4"
        if bestb is None or b < bestb: bestb, label = b, lab
    return (label or "C4?"), (bestb if bestb is not None else float("inf"))

if __name__ == "__main__":
    import io, contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        import exceptions as EXm   # noqa  (not used; keep generator separate)
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    # regenerate the exhaustive list (same generator as exceptions.py)
    from exceptions import girth_ok_after
    level = {1: [nx.empty_graph(1)]}
    for m in range(1, N):
        buckets = collections.defaultdict(list)
        for G in level[m]:
            avail = [u for u in G if G.degree(u) < 3]
            for r in (1, 2, 3):
                for S in itertools.combinations(avail, r):
                    Hh = G.copy(); Hh.add_node(m); Hh.add_edges_from((m, u) for u in S)
                    if not girth_ok_after(Hh, m): continue
                    key = nx.weisfeiler_lehman_graph_hash(Hh, iterations=4)
                    if any(nx.is_isomorphic(Hh, X) for X in buckets[key]): continue
                    buckets[key].append(Hh)
        level[m + 1] = [G for l in buckets.values() for G in l]
    stats = collections.Counter(); fails = []
    for m in range(2, N + 1):
        for H in level[m]:
            if min(d for _, d in H.degree()) > 2 or is_exceptional(H): continue
            lab, b = case_bound(H)
            stats[lab] += 1
            if b > ALPHA ** -1 + 1e-9:
                fe = fexact(H)
                stats["needs finite family"] += 1
                if fe > ALPHA ** -1 + 1e-9: fails.append((m, lab, b, fe))
    print(dict(stats)); print("genuine failures (exact f > alpha^-1):", fails[:5], len(fails))
