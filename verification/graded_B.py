"""Graded Theorem B test: connected subcubic girth>=5 graphs with no degree-1 vertex and exactly D degree-2 vertices.
Report max phi = pm * alpha^-(e - v/2) per (n, D) and every graph with phi > alpha^-(D/2)."""
import sys, itertools, collections, time
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count
from exceptions import girth_ok_after
ALPHA = 2 ** (1 / 3)
N = int(sys.argv[1])
cur = [nx.empty_graph(1)]; t0 = time.time(); worst = collections.defaultdict(float); viol = []
for m in range(1, N):
    buckets = collections.defaultdict(list)
    for G in cur:
        avail = [u for u in G if G.degree(u) < 3]
        for r in (1, 2, 3):
            for S in itertools.combinations(avail, r):
                H = G.copy(); H.add_node(m); H.add_edges_from((m, u) for u in S)
                if not girth_ok_after(H, m): continue
                key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                if any(nx.is_isomorphic(H, X) for X in buckets[key]): continue
                buckets[key].append(H)
    cur = [G for l in buckets.values() for G in l]; del buckets
    n = m + 1
    if n % 2 == 0:
        for G in cur:
            degs = [d for _, d in G.degree()]
            if min(degs) < 2: continue
            D = degs.count(2)
            if D not in (2, 4, 6): continue
            pm = pm_count(G)
            f = pm * ALPHA ** (-(G.number_of_edges() - n / 2))
            worst[(n, D)] = max(worst[(n, D)], f)
            if f > ALPHA ** (-D / 2) + 1e-9: viol.append((n, D, pm, round(f, 4), sorted(G.edges())))
        print(f"n={n}: max phi by D: " + ", ".join(f"D={D}:{worst[(n, D)]:.4f}" for D in (2, 4, 6) if (n, D) in worst)
              + f" | bound a^-D/2: D=2:{ALPHA**-1:.4f} D=4:{ALPHA**-2:.4f} D=6:{ALPHA**-3:.4f} | violations so far {len(viol)} ({time.time()-t0:.0f}s)", flush=True)
for v in viol[:12]: print("  violation n=%d D=%d pm=%d phi=%.4f" % v[:4], v[4] if v[0] <= 12 else "")
