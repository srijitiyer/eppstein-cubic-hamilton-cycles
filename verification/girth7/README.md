# Computer-assisted steps for the exact maximum E(n) = 2^⌊n/3⌋, n ≥ 16

The proof is in the manuscript, Section 7. These programs are the computational part. All of them run on a laptop with one core, from inside this folder.

## Environment

- **Python.** Python 3 with `networkx`.
- **C counters.** These are included here; compile them with `cc -O2 -o hcount hcount.c` and `cc -O2 -o hcount_batch hcount_batch.c`:
  - `hcount.c` counts the Hamilton cycles of one cubic graph by DFS with dead-end pruning;
  - `hcount_batch.c` is the same counter, run over many graphs.
- **Validation of the counter.** It agreed with brute-force cycle enumeration on 300 random chord diagrams. The batch version gives K4 → 3 and K3,3 → 6.

## Steps

| step | program | output | result |
|---|---|---|---|
| Theorem B at girth ≥ 7, β = 0.529 (Theorem D5) | `g7_exceptions.py 16 7`, `g7_fast.py 0.529 7` | `g6_scan16.out` (girth-6 counts, for comparison) | 8 exceptional graphs; family check has no new exceptions |
| Validation of the family checker | `g7_fast.py 0.7937005259840998 5`, `g7_fast_dropTheta.py` | – | reproduces Theorem B at girth 5; rediscovers a deliberately removed exception |
| Theorem B\*: girth ≥ 5, β = 2^{-2/3}, exact test 4·pm³ > 2^k | `closure_fast.py 5 14` | `closure_g5.out`, `Estar_g5.pkl` | 26 seeds (≤ 14 vertices, exhaustive); round 1 adds 17 graphs (16, 18, 20 vertices); round 2 adds 0. Exceptional set has 43 graphs |
| Expansion factors | `expansion_factor.py`, `local_check.py`, `theta_worst.py` | – | C5: 15/16. C6: 1. θ: ≤ 1 for all 64 adjacency patterns except the closed-up Heawood pattern (1.0063) |
| Excess ("bad child") configurations | `glue_excess.py` (frames from `glue_bad.py`) | `glue_excess.out` | 67 frames, 228 component combinations, 661,764 glued graphs; max h / 2^{(n−2)/3} = 0.75; no violation. The proof uses the expansion sums of these graphs instead of h; they are computed by `../lean_support/e6_mirror.py` (max ratio also 0.75), and the n = 20 check is `../lean_support/glue_n20.py` |
| Superset run (also non-excess combinations, partial) | `glue_bad2.py` | `glue_bad2.out` | the frames that finished were all far below the bound |
| Sanity: expansion inequality on known graphs | `sanity_expansion.py` | – | dodecahedron, Desargues, F26A and the two-Heawood−v graph: h ≤ Σ pm(children), and every good child obeys the B\* bound |
| Sanity: random components | `random_Bstar.py` | – | 1,602 components of random girth-5 cubic graphs minus random sets: no violation of B\* |
| Independent check of the order-16 exceptions | `crosscheck16.py` | `crosscheck16.out` | exhaustive generation (343,179 graphs at order 16) gives exactly 10 exceptions, matching the closure's 10 (10/10 both ways) |

## Definitions used by the programs

- **The potential.** φ(H) = pm(H) · 2^{−(e(H) − v(H)/2)/3}. The exceptions are the graphs in the class with φ > 2^{−2/3}; equality, for example C10, is not an exception.
- **Configurations.** A configuration of a local structure S is a matching μ of G[S] and a choice of one leaving edge at each vertex of L = S ∖ V(μ), such that G[S] − μ is a forest.
- **The factor.** A configuration contributes α^{e(S) − 2.5|S| − 1.5|L| + e(W)}, where α = 2^{1/3} and W is the set of far ends.
- **Excess configurations.** A configuration is excess when the child G − S − W is either a single graph of E\*, or two graphs of E\* of which one is K2, C6 or θ(3,3,3). In every other case the child obeys the bound, by Theorem B\* or by Theorem B (φ ≤ 2^{−1/3} for every non-exceptional graph).
