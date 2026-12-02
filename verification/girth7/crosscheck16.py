"""Independent cross-check of Theorem B*'s exceptional set at order 16: exhaustive generation of all connected
subcubic girth>=5 graphs on 16 vertices with a vertex of degree <= 2; list those with phi > alpha^-2 (exact test)
and compare (up to isomorphism) with the order-16 members of Estar_g5.pkl."""
import itertools, collections, pickle, time
import networkx as nx
from g7_families_lib import pm, girth
def exc(G):
    p = pm(G); e = G.number_of_edges(); v = G.number_of_nodes(); k = e - v // 2
    return v % 2 == 0 and 4 * p ** 3 > 2 ** k
cur = [nx.empty_graph(1)]; t0 = time.time()
for m in range(1, 16):
    buckets = collections.defaultdict(list)
    for G in cur:
        avail = [u for u in G if G.degree(u) < 3]
        for r in (1, 2, 3):
            for S in itertools.combinations(avail, r):
                H = G.copy(); H.add_node(m); H.add_edges_from((m, u) for u in S)
                if girth(H) < 5: continue
                key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                if any(nx.is_isomorphic(H, X) for X in buckets[key]): continue
                buckets[key].append(H)
    cur = [G for l in buckets.values() for G in l]
    print(f"order {m+1}: {len(cur)} graphs ({time.time()-t0:.0f}s)", flush=True)
found = [G for G in cur if min(d for _, d in G.degree()) <= 2 and exc(G)]
E = [X for X in pickle.load(open("Estar_g5.pkl", "rb")) if X.number_of_nodes() == 16]
match = sum(1 for G in found if any(nx.is_isomorphic(G, X) for X in E))
back = sum(1 for X in E if any(nx.is_isomorphic(G, X) for G in found))
print(f"exhaustive order-16 exceptions: {len(found)}; closure order-16 members: {len(E)}; matched {match}/{len(found)} and {back}/{len(E)}")
