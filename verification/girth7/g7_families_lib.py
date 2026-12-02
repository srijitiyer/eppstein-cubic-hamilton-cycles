import itertools, collections
import networkx as nx
ALPHA = 2 ** (1 / 3)
def pm(H):
    nodes = list(H.nodes()); idx = {v: i for i, v in enumerate(nodes)}; nb = [0] * len(nodes)
    for u, v in H.edges(): nb[idx[u]] |= 1 << idx[v]; nb[idx[v]] |= 1 << idx[u]
    memo = {}
    def rec(mask):
        if mask == 0: return 1
        r = memo.get(mask)
        if r is not None: return r
        best = None; bc = 99; mm = mask
        while mm:
            i = (mm & -mm).bit_length() - 1; mm &= mm - 1
            c = bin(nb[i] & mask).count("1")
            if c < bc: bc = c; best = i
            if c <= 1: break
        if bc == 0: memo[mask] = 0; return 0
        rest = mask & ~(1 << best); cand = nb[best] & rest; tot = 0
        while cand:
            j = (cand & -cand).bit_length() - 1; cand &= cand - 1
            tot += rec(rest & ~(1 << j))
        memo[mask] = tot; return tot
    return rec((1 << len(nodes)) - 1) if nodes else 1
def phi(H): return pm(H) * ALPHA ** (-(H.number_of_edges() - H.number_of_nodes() / 2))
def girth(H):
    g = 10 ** 9
    for s in H:
        dist = {s: 0}; par = {s: None}; q = collections.deque([s])
        while q:
            x = q.popleft()
            for y in H[x]:
                if y not in dist: dist[y] = dist[x] + 1; par[y] = x; q.append(y)
                elif par[x] != y: g = min(g, dist[x] + dist[y] + 1)
    return g
def grow(N, BETA, GIRTH):
    cur = [nx.empty_graph(1)]; out = []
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
        if (m + 1) % 2 == 0:
            for G in cur:
                if min(d for _, d in G.degree()) <= 2 and phi(G) > BETA + 1e-12: out.append(nx.convert_node_labels_to_integers(G))
    return out
