"""Exhaustive census of connected simple cubic graphs up to n vertices by edge insertion (subdivide two distinct edges and
join the new vertices), starting from K4 and K_{3,3}; de-duplicated by isomorphism.  Then the pinned-edge Hamilton count
h(G,e) is computed for all edges and compared with 2^floor(n/3)."""
import sys, itertools, collections, time, pickle
import networkx as nx

def insertions(G):
    E = list(G.edges())
    m = max(G.nodes()) + 1
    for (u1, v1), (u2, v2) in itertools.combinations(E, 2):
        H = G.copy()
        a, b = m, m + 1
        H.remove_edge(u1, v1); H.add_edge(u1, a); H.add_edge(a, v1)
        H.remove_edge(u2, v2); H.add_edge(u2, b); H.add_edge(b, v2)
        H.add_edge(a, b)
        yield H

def canon_key(G):
    return nx.weisfeiler_lehman_graph_hash(G, iterations=5)

def next_level(graphs):
    buckets = collections.defaultdict(list)
    for G in graphs:
        for H in insertions(G):
            H = nx.convert_node_labels_to_integers(H)
            k = canon_key(H)
            if any(nx.is_isomorphic(H, X) for X in buckets[k]): continue
            buckets[k].append(H)
    return [G for lst in buckets.values() for G in lst]

def ham_counts(G):
    """h(G,e) for every edge e, via enumerating Hamilton cycles once (DFS from vertex 0)."""
    n = G.number_of_nodes(); adj = {v: list(G[v]) for v in G}
    cnt = collections.Counter(); start = 0
    path = [start]; onpath = [False] * n; onpath[start] = True
    total = [0]
    def dfs(v):
        if len(path) == n:
            if start in adj[v]:
                cyc = path + [start]
                # each undirected cycle is found twice (two directions); count edges with weight 1/2
                for i in range(n):
                    e = (min(cyc[i], cyc[i + 1]), max(cyc[i], cyc[i + 1])); cnt[e] += 1
                total[0] += 1
            return
        for w in adj[v]:
            if not onpath[w]:
                onpath[w] = True; path.append(w); dfs(w); path.pop(); onpath[w] = False
    dfs(start)
    return {e: c // 2 for e, c in cnt.items()}, total[0] // 2

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    levels = {4: [nx.complete_graph(4)], 6: [nx.complete_bipartite_graph(3, 3), nx.circular_ladder_graph(3)]}
    levels[6] = [nx.convert_node_labels_to_integers(g) for g in levels[6]]
    # make level 6 complete via insertion from K4 too
    lv6 = next_level(levels[4])
    allk = levels[6] + lv6
    b = collections.defaultdict(list)
    for G in allk:
        k = canon_key(G)
        if not any(nx.is_isomorphic(G, X) for X in b[k]): b[k].append(G)
    levels[6] = [G for l in b.values() for G in l]
    for n in range(8, N + 1, 2):
        t0 = time.time(); levels[n] = next_level(levels[n - 2])
        print(f"n={n}: {len(levels[n])} connected cubic graphs ({time.time()-t0:.0f}s)", flush=True)
    pickle.dump(levels, open("runs/census.pkl", "wb"))
    for n in sorted(levels):
        best = (-1, None); besttot = (-1, None); viol = 0
        for G in levels[n]:
            hc, tot = ham_counts(G)
            m = max(hc.values()) if hc else 0
            if m > best[0]: best = (m, G)
            if tot > besttot[0]: besttot = (tot, G)
            if m > 2 ** (n // 3): viol += 1
        G = best[1]
        print(f"n={n}: max h(G,e)={best[0]} vs 2^floor(n/3)={2**(n//3)}; violations {viol}; "
              f"extremal girth {nx.girth(G) if G is not None else '-'}; max total HC={besttot[0]} (2^(n/3)={2**(n/3):.1f})", flush=True)
