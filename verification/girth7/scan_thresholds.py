"""Count connected subcubic girth>=G graphs with a vertex of degree <= 2 and phi above several thresholds, by order."""
import sys, itertools, collections, time
import networkx as nx
from g7_families_lib import pm, girth
ALPHA = 2 ** (1 / 3)
N = int(sys.argv[1]); GIRTH = int(sys.argv[2]); TH = [0.529, ALPHA ** -2 - 1e-9, ALPHA ** -2 + 1e-9, 0.672]
cur = [nx.empty_graph(1)]; t0 = time.time(); keep = collections.defaultdict(list)
for m in range(1, N):
    buckets = collections.defaultdict(list)
    for G in cur:
        avail = [u for u in G if G.degree(u) < 3]
        for r in (1, 2, 3):
            for S in itertools.combinations(avail, r):
                H = G.copy(); H.add_node(m); H.add_edges_from((m, u) for u in S)
                if girth(H) < GIRTH: continue
                key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                if any(nx.is_isomorphic(H, X) for X in buckets[key]): continue
                buckets[key].append(H)
    cur = [G for l in buckets.values() for G in l]
    n = m + 1
    if n % 2 == 0:
        c = [0] * len(TH)
        for G in cur:
            if min(d for _, d in G.degree()) > 2: continue
            f = pm(G) * ALPHA ** (-(G.number_of_edges() - n / 2))
            for i, t in enumerate(TH):
                if f > t: c[i] += 1
            if f > ALPHA ** -2 + 1e-9: keep[n].append((round(f, 4), G.number_of_edges(), sorted(d for _, d in G.degree()).count(2), sorted(d for _, d in G.degree()).count(1)))
        print(f"girth>={GIRTH} n={n}: {len(cur)} graphs | phi>0.529: {c[0]} | phi>=a^-2: {c[1]} | phi>a^-2: {c[2]} | phi>0.672: {c[3]} ({time.time()-t0:.0f}s)", flush=True)
for n in sorted(keep):
    print(n, sorted(keep[n], reverse=True)[:15])
