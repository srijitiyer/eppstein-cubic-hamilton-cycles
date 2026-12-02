"""Bad-child verification (faster version).  Same frames and component multisets as glue_bad.py; gluings enumerated
with plain adjacency sets and incremental girth pruning; all glued cubic graphs (duplicates allowed) are written in
batch format and counted by hcount_batch.  Checks h(G) <= 2^((n-2)/3) for every one."""
import sys, itertools, collections, pickle, subprocess, time
import networkx as nx
from g7_families_lib import girth
from glue_bad import frames, E   # reuse frame definitions and E*
BATCH = "./hcount_batch"
def components_info():
    return [(i, X.number_of_nodes(), 3 * X.number_of_nodes() - 2 * X.number_of_edges(), girth(X)) for i, X in enumerate(E)]
def glue_lists(F, stubs, comps, g):
    """yield adjacency dicts of all gluings"""
    adj = collections.defaultdict(set)
    for a, b in F.edges(): adj[("F", a)].add(("F", b)); adj[("F", b)].add(("F", a))
    for v in F.nodes(): adj[("F", v)]
    slots = []
    for ci, X in enumerate(comps):
        for a, b in X.edges(): adj[(ci, a)].add((ci, b)); adj[(ci, b)].add((ci, a))
        for v in X:
            adj[(ci, v)]
            for _ in range(3 - X.degree(v)): slots.append((ci, v))
    st = [("F", s) for s, c in stubs.items() for _ in range(c)]
    if len(st) != len(slots): return
    used = [False] * len(slots); last = {}
    def far(a, b):
        if b in adj[a]: return False
        seen = {a}; frontier = [a]
        for d in range(g - 2):
            nxt = []
            for x in frontier:
                for y in adj[x]:
                    if y == b: return False
                    if y not in seen: seen.add(y); nxt.append(y)
            frontier = nxt
        return True
    def rec(i):
        if i == len(st):
            yield adj; return
        s = st[i]; tried = set()
        for j, sl in enumerate(slots):
            if used[j] or sl in tried: continue
            if i > 0 and st[i - 1] == s and j < last.get(i - 1, -1): continue
            tried.add(sl)
            if not far(s, sl): continue
            used[j] = True; last[i] = j; adj[s].add(sl); adj[sl].add(s)
            yield from rec(i + 1)
            adj[s].discard(sl); adj[sl].discard(s); used[j] = False
    yield from rec(0)
info = components_info(); t0 = time.time(); total = 0; worst = (0, None, None, None); viol = []
def _J():
    G = nx.Graph()
    for i in range(3): G.add_edges_from([('a', f'x{i}'), (f'x{i}', f'y{i}'), (f'y{i}', 'b')])
    return G
SMALLRICH = {i for i, X in enumerate(E) if any(nx.is_isomorphic(X, Y) for Y in (nx.path_graph(2), nx.cycle_graph(6), _J()))}
print('small rich components (K2, C6, J) in E*:', sorted(SMALLRICH), flush=True)
for name, F, stubs, g in frames():
    nst = sum(stubs.values()); fsize = F.number_of_nodes(); frame_total = 0
    for r in (1, 2):
        for combo in itertools.combinations_with_replacement(range(len(E)), r):
            D = sum(info[c][2] for c in combo); size = fsize + sum(info[c][1] for c in combo)
            if D != nst or size < 26 or size % 6 != 2: continue
            if any(info[c][2] < 4 for c in combo): continue
            if g == 6 and any(info[c][3] < 6 for c in combo): continue
            if r == 2 and not any(c in SMALLRICH for c in combo): continue   # two components, neither K2/C6/J: B* bound holds
            tc = time.time(); lines = []; cnt = 0; seenkeys = set()
            for adj in glue_lists(F, stubs, [E[c] for c in combo], g):
                if any(len(nb) != 3 for nb in adj.values()): continue
                idx = {v: i for i, v in enumerate(adj)}
                # cheap duplicate filter: sorted degree-free invariant = sorted multiset of (sorted neighbour index tuples) is
                # label-dependent, so just keep everything; the counter is fast
                G = nx.Graph(); G.add_edges_from((idx[a], idx[b]) for a in adj for b in adj[a] if idx[a] < idx[b])
                if not nx.is_connected(G) or girth(G) < g: continue
                n = G.number_of_nodes()
                lines.append(f"{n}\n" + "\n".join(" ".join(map(str, sorted(G[v]))) for v in range(n)))
                cnt += 1
            if cnt:
                out = subprocess.run([BATCH], input="\n".join(lines) + "\n", capture_output=True, text=True).stdout.split()
                hs = list(map(int, out)); assert len(hs) == cnt
                n = size; bound = 2 ** ((n - 2) // 3); mx = max(hs)
                if mx / bound > worst[0]: worst = (mx / bound, name, combo, n)
                if mx > bound: viol.append((name, combo, n, mx))
                print(f"  {name} combo={combo} n={n}: {cnt} glued graphs, max h={mx} (bound {bound}) ({time.time()-tc:.0f}s)", flush=True)
            frame_total += cnt
    total += frame_total
    print(f"{name}: {frame_total} glued graphs ({time.time()-t0:.0f}s)", flush=True)
print(f"TOTAL glued graphs {total}; worst ratio {worst}; violations {viol}")
