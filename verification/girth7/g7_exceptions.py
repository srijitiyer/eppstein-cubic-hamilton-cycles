"""All connected graphs with max degree <= 3 and girth >= G (default 7) up to N vertices, grown vertex by vertex
(isomorphism-reduced per level).  For each even order, list the graphs with a vertex of degree <= 2 and
phi = pm * alpha^-(e - v/2) above the thresholds 0.529 and 0.5."""
import sys, itertools, collections, time
sys.path.insert(0, "..")
import networkx as nx
from pm_residual import pm_count
ALPHA = 2 ** (1 / 3)
N = int(sys.argv[1]); GIRTH = int(sys.argv[2]) if len(sys.argv) > 2 else 7
def girth_ok_after(H, v):
    # no cycle of length < GIRTH through v: BFS from v, two different first steps meeting early
    dist = {v: 0}; first = {v: None}; q = collections.deque([v])
    while q:
        x = q.popleft()
        if 2 * dist[x] + 1 >= GIRTH: break
        for y in H[x]:
            if y not in dist:
                dist[y] = dist[x] + 1; first[y] = y if x == v else first[x]; q.append(y)
            elif y != v and first[y] != first[x] and x != v and dist[x] + dist[y] + 1 < GIRTH:
                return False
            elif x == v and False: pass
    return True
cur = [nx.empty_graph(1)]; t0 = time.time(); found = collections.defaultdict(list)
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
        mx = 0
        for G in cur:
            if min(d for _, d in G.degree()) > 2: continue
            pm = pm_count(G); f = pm * ALPHA ** (-(G.number_of_edges() - n / 2)); mx = max(mx, f)
            if f > 0.5 + 1e-9: found[n].append((round(f, 4), pm, G.number_of_edges(), sorted(d for _, d in G.degree())))
        print(f"n={n}: {len(cur)} graphs; max phi {mx:.4f}; #phi>0.529: {sum(1 for x in found[n] if x[0] > 0.529)}, #phi>0.5: {len(found[n])} ({time.time()-t0:.0f}s)", flush=True)
for n in sorted(found):
    for x in sorted(found[n], reverse=True)[:12]: print("  n=%d phi=%.4f pm=%d e=%d degs=%s" % (n, x[0], x[1], x[2], x[3]))
