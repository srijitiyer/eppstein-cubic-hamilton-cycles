"""Eppstein's pinned-edge conjecture h(G,e) <= 2^floor(n/3) on small simple cubic graphs.
Graphs: random sampling of 3-regular simple graphs + isomorphism de-duplication (aims at the full census for small n).
h(G,e): exact count of Hamilton cycles through e by DFS."""
import sys, random, collections, time
import networkx as nx

def ham_through(G, e):
    a, b = e
    n = G.number_of_nodes()
    adj = {v: list(G[v]) for v in G}
    # count Hamilton paths from b to a that avoid edge (a,b) as first step, covering all vertices; each HC through e
    # corresponds to exactly one such path a-b-...-a (direction fixed by starting a->b)
    cnt = 0
    visited = {a, b}
    path_len = 2
    def dfs(v, k):
        nonlocal cnt
        if k == n:
            if a in adj[v]: cnt += 1
            return
        for w in adj[v]:
            if w not in visited:
                # prune: a must keep an unvisited neighbour unless it's the last step
                visited.add(w)
                if any((x not in visited) or x == w for x in adj[a] if x != b) or k + 1 == n:
                    dfs(w, k + 1)
                visited.discard(w)
    dfs(b, 2)
    return cnt

def census(n, samples, rng):
    seen = {}
    for _ in range(samples):
        G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        if not nx.is_connected(G): continue
        h = nx.weisfeiler_lehman_graph_hash(G, iterations=4)
        lst = seen.setdefault(h, [])
        if any(nx.is_isomorphic(G, H) for H in lst): continue
        lst.append(G)
    return [G for lst in seen.values() for G in lst]

if __name__ == "__main__":
    rng = random.Random(1)
    for n, samples in ((4, 50), (6, 200), (8, 2000), (10, 20000), (12, 60000), (14, 200000)):
        t0 = time.time()
        gs = census(n, samples, rng)
        best = (-1, None, None); hist = collections.Counter()
        for G in gs:
            for e in G.edges():
                h = ham_through(G, e)
                if h > best[0]: best = (h, G, e)
        bound = 2 ** (n // 3)
        G = best[1]
        print(f"n={n}: {len(gs)} graphs; max h(G,e) = {best[0]}  bound 2^floor(n/3) = {bound}  "
              f"girth of extremal = {nx.girth(G)}  ({time.time()-t0:.0f}s)", flush=True)
