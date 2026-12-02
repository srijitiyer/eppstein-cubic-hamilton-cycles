# Independent brute-force check of the C counter: plain DFS, no pruning, explicit edge ids (multigraph-safe).
import sys, itertools, collections
def matchings(vs):
    if not vs: yield []; return
    a = vs[0]
    for i in range(1, len(vs)):
        for rest in matchings(vs[1:i] + vs[i+1:]): yield [(a, vs[i])] + rest
def h_edge(nv, edges, e0):
    # edges: list of (u,v); count Hamilton cycles (as edge sets) containing edge index e0, by enumerating edge subsets
    # of size nv that form a single spanning cycle -- completely different method from DFS.
    cnt = 0
    others = [i for i in range(len(edges)) if i != e0]
    for S in itertools.combinations(others, nv - 1):
        E = [edges[i] for i in S] + [edges[e0]]
        deg = collections.Counter()
        for u, v in E: deg[u] += 1; deg[v] += 1
        if any(deg[v] != 2 for v in range(nv)): continue
        # connectivity
        adj = collections.defaultdict(list)
        for u, v in E: adj[u].append(v); adj[v].append(u)
        seen = {0}; st = [0]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen: seen.add(y); st.append(y)
        if len(seen) == nv: cnt += 1
    return cnt
n = int(sys.argv[1]); multi = sys.argv[2] == "multi"
hist = collections.Counter()
for M in matchings(list(range(n))):
    if not multi and any((b - a) % n in (1, n - 1) for a, b in M): continue
    edges = [(i, (i + 1) % n) for i in range(n)] + M
    hist[h_edge(n, edges, 0)] += 1
print("brute", n, "multi" if multi else "simple", "diagrams", sum(hist.values()), "hist", sorted(hist.items()))
