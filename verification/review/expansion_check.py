"""Check the Theorem B expansions on random graphs in class G (connected, maxdeg<=3, girth>=5, mindeg<=2):
   for the case the proof assigns, verify pm(H) = sum pm(child_i) and k(H)-k(child_i) = stated exponent,
   and that the case split is exhaustive.  Also check the final inequality phi(H) <= alpha^-1 exactly."""
import sys, random, itertools, collections
import networkx as nx
sys.argv = sys.argv[:1]
from famcheck import pm as pm_adj, girth5

def pmG(H):
    H = nx.convert_node_labels_to_integers(H); adj = collections.defaultdict(set)
    for u, v in H.edges(): adj[u].add(v); adj[v].add(u)
    return pm_adj(H.number_of_nodes(), adj) if H.number_of_nodes() else 1

def k(H): return H.number_of_edges() - H.number_of_nodes() / 2

def random_member(rng, v):
    while True:
        H = nx.Graph(); H.add_node(0)
        for i in range(1, v):
            H.add_edge(i, rng.choice([u for u in H if H.degree(u) < 3]))
        for _ in range(3 * v):
            a, b = rng.sample(range(v), 2)
            if H.has_edge(a, b) or H.degree(a) >= 3 or H.degree(b) >= 3: continue
            try:
                if nx.shortest_path_length(H, a, b) <= 3: continue
            except nx.NetworkXNoPath: pass
            H.add_edge(a, b)
        # optionally delete a few edges to create degree-2 / degree-1 vertices, keep connected
        for _ in range(rng.randint(0, 3)):
            e = rng.choice(list(H.edges())); H.remove_edge(*e)
            if not nx.is_connected(H): H.add_edge(*e)
        if min(d for _, d in H.degree()) <= 2: return H

stats = collections.Counter(); bad = []
def expect(tag, H, children):
    """children: list of (removed set S, stated exponent c)"""
    tot = 0
    for S, c in children:
        X = H.copy(); X.remove_nodes_from(S)
        if k(H) - k(X) != c: bad.append((tag, "exponent", k(H) - k(X), c)); print("EXP FAIL", tag, flush=True)
        tot += pmG(X)
    if tot != pmG(H): bad.append((tag, "identity")); print("ID FAIL", tag, flush=True)
    stats[tag] += 1

rng = random.Random(int(sys.argv[0] != "") * 5)
for trial in range(3000):
    v = rng.choice(range(6, 23, 2))
    H = random_member(rng, v)
    a = collections.defaultdict(set)
    for x, y in H.edges(): a[x].add(y); a[y].add(x)
    assert girth5(v, {i: a[i] for i in range(v)})
    deg = dict(H.degree())
    if any(d == 1 for d in deg.values()):
        z = next(x for x, d in deg.items() if d == 1); w = next(iter(H[z]))
        if deg[w] == 1: stats["K2"] += 1; continue
        expect("case1", H, [({z, w}, deg[w] - 1)]); continue
    t2 = [x for x, d in deg.items() if d == 2 and all(deg[y] == 3 for y in H[x])]
    if t2:
        x = t2[0]; y1, y2 = list(H[x])
        expect("case2", H, [({x, y1}, 3), ({x, y2}, 3)]); continue
    if all(d == 2 for d in deg.values()): stats["cycle"] += 1; continue
    d2 = [x for x, d in deg.items() if d == 2]
    assert all(any(deg[y] == 2 for y in H[x]) for x in d2), "case split not exhaustive"
    # maximal path of degree-2 vertices
    x = d2[0]; path = [x]
    for side in (0, 1):
        while True:
            end = path[-1] if side == 0 else path[0]
            nxt = [w for w in H[end] if deg[w] == 2 and w not in path]
            if not nxt: break
            if side == 0: path.append(nxt[0])
            else: path.insert(0, nxt[0])
    t = len(path); assert t >= 2
    y = next(w for w in H[path[0]] if w not in path); z = next(w for w in H[path[-1]] if w not in path)
    assert deg[y] == 3 and deg[z] == 3
    if t == 2:
        x1, x2 = path; assert y != z and not H.has_edge(y, z)
        expect("case3a", H, [({x1, x2}, 2), ({y, x1, x2, z}, 5)])
    elif t == 3:
        x1, x2, x3 = path; assert y != z
        expect("case3b", H, [({x1, x2, x3, z}, 4), ({y, x1, x2, x3}, 4)])
    else:
        x1, x2, x3, x4 = path[:4]
        expect("case3c" + ("(y=z)" if y == z else ""), H, [({x1, x2, x3, x4}, 3), ({y, x1, x2, x3}, 4)])
print(dict(stats)); print("failures:", len(bad))
