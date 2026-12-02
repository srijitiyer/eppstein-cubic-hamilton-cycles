import sys, random, collections, networkx as nx
sys.argv = sys.argv[:1]
import expansion_check as X   # runs the first batch too (harmless)
rng = random.Random(77)
X.stats.clear(); X.bad.clear()
cnt = 0
while cnt < 4000:
    v = rng.choice(range(4, 17, 2))
    H = X.random_member(rng, v)
    # subdivide 1-3 random edges into paths of 2..5 internal vertices
    m = max(H.nodes()) + 1
    for _ in range(rng.randint(1, 3)):
        a, b = rng.choice(list(H.edges())); t = rng.choice([2, 3, 4, 5]); H.remove_edge(a, b)
        prev = a
        for i in range(t): H.add_edge(prev, m); prev = m; m += 1
        H.add_edge(prev, b)
    # sometimes add a pendant cycle through a degree<=1... (y = z case): attach a cycle of length >=5 at a deg-1 vertex
    if rng.random() < 0.2:
        cand = [x for x in H if H.degree(x) == 1]
        if cand:
            y = cand[0]; L = rng.choice([4, 5, 6]); prev = y
            for i in range(L): H.add_edge(prev, m); prev = m; m += 1
            H.add_edge(prev, y)
    H = nx.convert_node_labels_to_integers(H)
    if H.number_of_nodes() % 2 or H.number_of_nodes() > 26: continue
    deg = dict(H.degree())
    if max(deg.values()) > 3: continue
    a = collections.defaultdict(set)
    for p, q in H.edges(): a[p].add(q); a[q].add(p)
    if not X.girth5(H.number_of_nodes(), {i: a[i] for i in range(H.number_of_nodes())}): continue
    if any(d == 1 for d in deg.values()): continue
    if any(d == 2 and all(deg[y] == 3 for y in H[x]) for x, d in deg.items()): continue
    if all(d == 2 for d in deg.values()): continue
    cnt += 1
    d2 = [x for x, d in deg.items() if d == 2]
    x = d2[0]; path = [x]
    for side in (0, 1):
        while True:
            end = path[-1] if side == 0 else path[0]
            nxt = [w for w in H[end] if deg[w] == 2 and w not in path]
            if not nxt: break
            if side == 0: path.append(nxt[0])
            else: path.insert(0, nxt[0])
    t = len(path); y = next(w for w in H[path[0]] if w not in path); z = next(w for w in H[path[-1]] if w not in path)
    assert t >= 2 and deg[y] == 3 and deg[z] == 3
    if t == 2:
        x1, x2 = path; assert y != z and not H.has_edge(y, z)
        X.expect("case3a", H, [({x1, x2}, 2), ({y, x1, x2, z}, 5)])
    elif t == 3:
        x1, x2, x3 = path; assert y != z
        X.expect("case3b", H, [({x1, x2, x3, z}, 4), ({y, x1, x2, x3}, 4)])
    else:
        x1, x2, x3, x4 = path[:4]
        X.expect("case3c" + ("(y=z)" if y == z else ""), H, [({x1, x2, x3, x4}, 3), ({y, x1, x2, x3}, 4)])
print(dict(X.stats)); print("failures:", len(X.bad))
