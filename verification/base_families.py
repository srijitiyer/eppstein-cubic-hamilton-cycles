"""Pinned-edge Hamilton cycle counts in prisms C_m x K2 and Moebius ladders (n = 2m vertices)."""
import sys
sys.path.insert(0, "runs")
import networkx as nx
from census_gen import ham_counts
for m in range(3, 13):
    for name, G in (("prism", nx.circular_ladder_graph(m)), ("moebius", nx.LCF_graph(2 * m, [m], m) if m >= 2 else None)):
        if G is None: continue
        G = nx.Graph(G)
        if any(d != 3 for _, d in G.degree()) or nx.number_of_selfloops(G): continue
        n = G.number_of_nodes()
        hc, tot = ham_counts(G)
        mx = max(hc.values()) if hc else 0
        flag = "" if mx <= 2 ** (n // 3) else "  <-- exceeds 2^floor(n/3)"
        if m <= 10 or m % 5 == 0 or flag:
            print(f"{name:8s} m={m:2d} n={n:2d}: total HC={tot:4d}, max h(G,e)={mx:4d}, 2^floor(n/3)={2**(n//3)}{flag}", flush=True)
