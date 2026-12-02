"""Adversarial search against Theorem B (v2).  State: connected graph, max degree <= 3, girth >= 5, min degree <= 2,
even order v.  Moves (each evaluated): double-edge switch, edge deletion, edge insertion; simulated annealing on
phi(H) = alpha^{-(e - v/2)} pm(H).  Start: random cubic girth>=5 graph minus a random edge."""
import sys, random, math, time
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count
ALPHA = 2 ** (1 / 3)
seed, v, evals = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
def girth5_local(H, edges):
    for a, b in edges:              # new edge ab must not close a cycle of length <= 4
        H.remove_edge(a, b)
        try: d = nx.shortest_path_length(H, a, b)
        except nx.NetworkXNoPath: d = 99
        H.add_edge(a, b)
        if d <= 3: return False
    return True
def valid(H):
    return nx.is_connected(H) and min(d for _, d in H.degree()) <= 2 and max(d for _, d in H.degree()) <= 3
def phi(H): return pm_count(H) * ALPHA ** (-(H.number_of_edges() - v / 2))
while True:
    G = nx.random_regular_graph(3, v, seed=rng.randrange(10**9))
    if nx.is_connected(G) and nx.girth(G) >= 5: break
H = G.copy(); H.remove_edge(*rng.choice(list(H.edges())))
cur = phi(H); best = (cur, sorted(H.edges())); T0 = 0.08; t0 = time.time(); done = 0; tries = 0
while done < evals and tries < 50 * evals:
    tries += 1
    H2 = H.copy(); r = rng.random()
    if r < 0.5:     # double-edge switch ab, cd -> ac, bd
        (a, b), (c, d) = rng.sample(list(H2.edges()), 2)
        if len({a, b, c, d}) < 4 or H2.has_edge(a, c) or H2.has_edge(b, d): continue
        H2.remove_edges_from([(a, b), (c, d)]); H2.add_edges_from([(a, c), (b, d)])
        if not girth5_local(H2, [(a, c), (b, d)]): continue
    elif r < 0.75:
        H2.remove_edge(*rng.choice(list(H2.edges())))
    else:
        cand = [u for u in H2 if H2.degree(u) < 3]
        if len(cand) < 2: continue
        a, b = rng.sample(cand, 2)
        if H2.has_edge(a, b): continue
        H2.add_edge(a, b)
        if not girth5_local(H2, [(a, b)]): continue
    if not valid(H2): continue
    f = phi(H2); done += 1
    T = max(0.003, T0 * (1 - done / evals))
    if f >= cur or rng.random() < math.exp((f - cur) / T):
        H, cur = H2, f
        if cur > best[0]: best = (cur, sorted(H.edges()))
flag = "VIOLATION" if best[0] > ALPHA ** -1 + 1e-9 else "ok"
print(f"seed {seed} v={v}: evaluated {done}, best phi {best[0]:.4f} (alpha^-1 = {ALPHA**-1:.4f}) {flag} ({time.time()-t0:.0f}s)")
if flag != "ok": print(best[1])
