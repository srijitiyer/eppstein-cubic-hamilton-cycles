"""Adversarial search against Theorem B: simulated annealing on connected graphs with max degree <= 3, girth >= 5,
min degree <= 2, even order v, maximizing phi(H) = alpha^{-(e - v/2)} pm(H)."""
import sys, random, math, itertools, time
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count
ALPHA = 2 ** (1 / 3)
seed, v, iters = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
def ok_edge(H, a, b):
    if a == b or H.has_edge(a, b) or H.degree(a) >= 3 or H.degree(b) >= 3: return False
    # adding ab creates a cycle of length <= 4 iff dist(a, b) <= 3
    try: return nx.shortest_path_length(H, a, b) > 3
    except nx.NetworkXNoPath: return True
def phi(H):
    if not nx.is_connected(H) or min(d for _, d in H.degree()) > 2: return -1
    return pm_count(nx.convert_node_labels_to_integers(H)) * ALPHA ** (-(H.number_of_edges() - v / 2))
# start: random spanning tree of max degree 3, then random edges
def start():
    while True:
        H = nx.Graph(); H.add_node(0)
        for i in range(1, v):
            cand = [u for u in H if H.degree(u) < 3]; H.add_edge(i, rng.choice(cand))
        for _ in range(v):
            a, b = rng.sample(range(v), 2)
            if ok_edge(H, a, b): H.add_edge(a, b)
        if phi(H) >= 0: return H
H = start(); cur = phi(H); best = (cur, None); T = 0.05; t0 = time.time()
for it in range(iters):
    H2 = H.copy(); r = rng.random()
    if r < 0.4:
        a, b = rng.sample(range(v), 2)
        if not ok_edge(H2, a, b): continue
        H2.add_edge(a, b)
    elif r < 0.7:
        e = rng.choice(list(H2.edges())); H2.remove_edge(*e)
    else:
        e = rng.choice(list(H2.edges())); H2.remove_edge(*e)
        a, b = rng.sample(range(v), 2)
        if not ok_edge(H2, a, b): continue
        H2.add_edge(a, b)
    f = phi(H2)
    if f < 0: continue
    if f >= cur or rng.random() < math.exp((f - cur) / T):
        H, cur = H2, f
        if cur > best[0]: best = (cur, sorted(H.edges()))
    T = max(0.002, T * 0.9995)
print(f"seed {seed} v={v}: best phi {best[0]:.4f} (alpha^-1 = {ALPHA**-1:.4f}) {'VIOLATION' if best[0] > ALPHA**-1 + 1e-9 else 'ok'}  ({time.time()-t0:.0f}s)")
if best[0] > ALPHA ** -1 + 1e-9: print(best[1])
