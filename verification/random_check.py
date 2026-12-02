"""Direct checks: (1) h(G,e) <= 2^floor(n/3) on random simple cubic graphs rich in 4-cycles (exact conjecture);
(2) h(G,e) <= 2^{(n+p)/3} on random cubic multigraphs with digons (statement M used in the induction)."""
import sys, random, collections, time, math
sys.path.insert(0, "runs")
import networkx as nx
import proof_rules as P
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import stress
    from stress2 import gadget_insert, K33e, CUBEe
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
worst_exact = (0, None); worst_real = (0, None); worst_M = (0, None); viol = 0; t0 = time.time(); cnt = 0
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
    base_n = rng.choice([4, 6, 8, 10, 12, 14])
    G0 = nx.random_regular_graph(3, base_n, seed=rng.randrange(10**9)) if base_n > 4 else nx.complete_graph(4)
    for _ in range(rng.randint(0, 3)):
        r = rng.random()
        if r < 0.5: G0 = stress.square_insert(G0, rng)
        elif r < 0.8: G0 = gadget_insert(G0, rng, K33e)
        else: G0 = gadget_insert(G0, rng, CUBEe)
    G0 = nx.convert_node_labels_to_integers(G0)
    if G0.number_of_nodes() > 24 or not nx.is_connected(G0): continue
    G = nx.MultiGraph(G0)
    # optionally add digons by subdividing edges x-y into x - u = v - y
    nd = rng.choice([0, 0, 1, 2])
    for _ in range(nd):
        x, y, k = rng.choice(list(G.edges(keys=True)))
        m = max(G.nodes()) + 1; u, v = m, m + 1
        G.remove_edge(x, y, k); G.add_edges_from([(x, u), (u, v), (u, v), (v, y)])
    n = G.number_of_nodes(); p = P.nparallel_pairs(G)
    if n > 24: continue
    for e in rng.sample(list(G.edges(keys=True)), min(4, G.number_of_edges())):
        h = P.h_pinned(G, e); cnt += 1
        rM = h / 2 ** ((n + p) / 3)
        if rM > worst_M[0]: worst_M = (rM, (n, p, h))
        if p == 0:
            re = h / 2 ** (n // 3); rr = h / 2 ** (n / 3)
            if re > worst_exact[0]: worst_exact = (re, (n, h))
            if rr > worst_real[0]: worst_real = (rr, (n, h))
            if h > 2 ** (n // 3): viol += 1
print(f"{cnt} (G,e) checked in {time.time()-t0:.0f}s")
print("max h/2^floor(n/3) (simple):", worst_exact, " violations of exact conjecture:", viol)
print("max h/2^(n/3) (simple):", worst_real)
print("max h/2^((n+p)/3) (multigraphs):", worst_M)
