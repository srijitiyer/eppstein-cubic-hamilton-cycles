"""Independent check of Theorem M: for every loopless cubic multigraph with parallel classes of size <= 2
(all on n <= 8 vertices; random ones for n = 10..14), and every edge e, h(G,e) <= 2^floor((n+p)/3)."""
import itertools, random, sys, collections
def all_multigraphs(n):
    pairs = list(itertools.combinations(range(n), 2)); out = []
    deg = [0] * n; mult = {}
    def rec(i):
        if i == len(pairs):
            if all(d == 3 for d in deg): out.append(dict(mult))
            return
        a, b = pairs[i]
        # prune: vertex a's last pair is (a, n-1); if after this a can't reach degree 3, stop
        for m in (0, 1, 2):
            if deg[a] + m > 3 or deg[b] + m > 3: break
            deg[a] += m; deg[b] += m
            if m: mult[(a, b)] = m
            # vertex a has no more pairs after (a, n-1)
            if not (b == n - 1 and deg[a] != 3):
                rec(i + 1)
            deg[a] -= m; deg[b] -= m
            mult.pop((a, b), None)
    rec(0); return out
def hc_through(n, mult, e_pair, e_copy):
    """count Hamilton cycles (as edge sets, parallel edges distinct) through edge copy e_copy of pair e_pair"""
    adj = collections.defaultdict(list)
    for (a, b), m in mult.items():
        for k in range(m): adj[a].append((b, (a, b, k))); adj[b].append((a, (a, b, k)))
    a0, b0 = e_pair; eid = (a0, b0, e_copy)
    cnt = 0; visited = [False] * n; visited[a0] = visited[b0] = True
    # path from b0 ... back to a0, starting with edge eid (a0 -> b0)
    def dfs(v, depth, used_last):
        nonlocal cnt
        if depth == n:
            for w, ed in adj[v]:
                if w == a0 and ed != eid: cnt += 1
            return
        for w, ed in adj[v]:
            if not visited[w]:
                visited[w] = True; dfs(w, depth + 1, ed); visited[w] = False
    if n == 2:
        return mult[e_pair] - 1 if mult[e_pair] >= 2 else 0
    dfs(b0, 2, eid)
    return cnt
viol = 0; tot = 0; tight = collections.Counter()
for n in (2, 4, 6, 8):
    gs = all_multigraphs(n)
    for mult in gs:
        p = sum(1 for m in mult.values() if m == 2); B = 2 ** ((n + p) // 3)
        for (pair, m) in mult.items():
            for k in range(m):
                h = hc_through(n, mult, pair, k); tot += 1
                if h > B: viol += 1; print("VIOLATION", n, mult, pair, k, h, B)
                elif h == B: tight[n] += 1
    print(f"n={n}: {len(gs)} labelled multigraphs checked", flush=True)
rng = random.Random(5)
for n in (10, 12, 14):
    done = 0
    while done < 300:
        # random multigraph: configuration model, reject loops / triple edges / disconnected
        stubs = [v for v in range(n) for _ in range(3)]; rng.shuffle(stubs)
        mult = collections.Counter()
        ok = True
        for i in range(0, 3 * n, 2):
            a, b = stubs[i], stubs[i + 1]
            if a == b: ok = False; break
            mult[(min(a, b), max(a, b))] += 1
        if not ok or any(m > 2 for m in mult.values()): continue
        # connectivity
        seen = {0}; st = [0]
        while st:
            v = st.pop()
            for (a, b) in mult:
                for w in ((b,) if a == v else (a,) if b == v else ()):
                    if w not in seen: seen.add(w); st.append(w)
        if len(seen) < n: continue
        p = sum(1 for m in mult.values() if m == 2); B = 2 ** ((n + p) // 3)
        for (pair, m) in mult.items():
            for k in range(m):
                h = hc_through(n, dict(mult), pair, k); tot += 1
                if h > B: viol += 1; print("VIOLATION", n, dict(mult), pair, k, h, B)
        done += 1
    print(f"n={n}: 300 random connected multigraphs checked", flush=True)
print("total (graph, edge) checks:", tot, "violations:", viol, "tight by n:", dict(tight))
