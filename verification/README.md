# Ancillary files

These are the verification programs and the Lean formalization for "Every edge of a cubic graph lies in at most 2^{floor(n/3)} Hamilton cycles". Theorem numbers refer to the arXiv version of the paper.

## Requirements
- Python 3 with `networkx`.
- A C compiler, for `review/` and for `girth7/hcount.c`, `girth7/hcount_batch.c`.
- Lean 4.19.0 with Mathlib v4.19.0, only for `lean/`.

## What the proofs use
Four steps of the proofs use a computer:
- Lemma 7, the families in the proof of Theorem 5;
- Proposition 15 (girth seven);
- Proposition 16 (the 43 graphs of E\*);
- the gluing checks in the proof of Theorem 18, for n ≥ 26 and for n = 20.

All four are also verified in `lean/`, together with the rest of the proofs of Theorems 2, 4, 5 and 18. No step enumerates all cubic graphs of some order. Everything else in this folder is an independent cross-check.

## Layout

| Paper | Files | Role |
|---|---|---|
| Section 8: formal verification of Theorems 2, 4, 5, 18 and Corollary 3 | `lean/` (see below and `lean/SUMMARY.md`) | the formal proofs |
| Python mirrors of the Lean finite checks | `lean_support/` (see below) | reproduce the Lean counts index for index |
| Theorem 5 and Lemma 7 (families) | `bstar_families2.py` (output `bstar_families2_fullcheck.out`) and, independently, `review/famcheck.py` (exact integers, output `review/famcheck.out`); also `exceptions*.py`, `base_families.py`, `gadgets.py`, `verify_lemmas.py`, `small_census.py`, `census_gen.py` | Lemma 7: proof; the rest: cross-checks |
| Theorem 8 (cubic multigraphs) and stress tests of its reductions | `reducer.py`, `proof_rules.py`, `proof_stress.py`, `stress*.py`, `multigraph_small_check.py` (all multigraphs with at most 8 vertices), `ladders_check.py` (prisms and Möbius ladders) | cross-checks; the proof needs only the six small graphs of Section 3 |
| Theorem 2 directly for n ≤ 20, and Theorem 8 for n ≤ 18 | `review/chords.c`, `review/chords_norefl.c`, `review/pmB.c` (chord-diagram enumeration in C) | cross-check |
| Proposition 15 and Section 7.1 (Propositions 15, 16, the expansion factors, the gluing checks) | the `girth7/` folder (see `girth7/README.md`): `g7_*.py`, `closure_fast.py`, `expansion_factor.py`, `theta_worst.py`, `glue_excess.py`, `crosscheck16.py`, the C counters `hcount.c`, `hcount_batch.c` | proof, and cross-checks |
| The n = 20 gluing check of Theorem 18 | `lean_support/glue_n20.py` (output `lean_support/glue_n20_out.txt`) | proof (Python version) |
| E(n) for n ≤ 22 | `review/hc_exhaustive.c`, `review/run_hc_exhaustive.sh`, `review/base_cases_audit.py`; outputs in `review/hc_exhaustive_runs.txt` | independent cross-check |

The `girth7/` folder also includes saved outputs as `.out` files. Run the scripts of `girth7/` from inside that folder, after compiling the two counters there.

## `lean/`: the formalization

`lean/` is a standalone Lake package (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`) with one library, `EppsteinHC`: 80 modules, 29,420 lines. See `lean/SUMMARY.md` for the module list and the axiom audit. (`SUMMARY.md` gives build commands for the author's workspace; in this package, use the commands below.)
- **Build.** Run `lake exe cache get` (this fetches Mathlib's prebuilt files), then `lake build`, from inside `lean/`. Checking the library takes about 14 minutes of CPU time beyond Mathlib, of which about 9 minutes are the `native_decide` checks. Lake checks independent files in parallel: a clean build of this package, offline, took 3 minutes 47 seconds on a 12-core laptop (Apple M2 Max).
- **Definitions** (`EppsteinDefs.lean`):
  - `IsCubic G` says every vertex has exactly three neighbours.
  - `IsHamCycle G C` says the edge set `C ⊆ E(G)` meets every vertex exactly twice and is connected.
  - `hcThrough G e` and `hcCount G` count these edge sets.
  - `EppsteinWalk.lean` proves that they are exactly the edge sets of Mathlib's `Walk.IsHamiltonianCycle`.
- **Main theorems**, all without hypotheses:

  | Lean | Paper | File |
  |---|---|---|
  | `Eppstein.eppsteinConjecture : EppsteinConjecture` | Theorem 2 | `EppsteinMain.lean` |
  | `Eppstein.totalCountBound : TotalCountBound` | Theorem 4 | `EppsteinTotalMain.lean` |
  | `Eppstein.totalCountCorollary`, `Eppstein.smallMaxima` | Corollary 3; E(4), …, E(14) = 3, 6, 6, 12, 16, 24 | `EppsteinTotalMain.lean` |
  | `Eppstein.perfectMatchingBound : PerfectMatchingBound` | Theorem 5 | `EppsteinTheoremB.lean` |
  | `Eppstein.theoremM : TheoremM` | Theorem 8 (cubic multigraphs, given by edge multiplicities) | `EppsteinMain.lean` |
  | `Eppstein.exactMaximum : ExactMaximum` | Theorem 18 | `EppsteinExactMain.lean` |
  | `Eppstein.eppstein_main`, `Eppstein.eppstein_all`, `Eppstein.theoremE` and the `*_walk` forms | the results above together, E(n) for every even n ≥ 4, and the statements with Mathlib's Hamiltonian cycles | `EppsteinFinal.lean` |

  Some docstrings in `lean/` use the numbering of the author's working notes. There, "Theorem 1" is Theorem 2 of the paper, "Corollary 2" is Corollary 3, "Theorem 2" or "Theorem B" is Theorem 5, "Theorem 3" or "Theorem C" is Theorem 4, and "Theorem E" is Theorem 18. The table above uses the paper's numbering.
- **Axioms.** There is no `sorry`. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. The last comes only from 24 `native_decide` checks:

  | File | Checks | Paper |
  |---|---:|---|
  | `EppsteinClosureB` | 6 | Theorem 5 (the families of Lemma 7) |
  | `EppsteinClosureD5` | 9 | Proposition 15 |
  | `EppsteinClosureBStar1`–`5` | 5 | Proposition 16 |
  | `EppsteinClosureN20`, `EppsteinClosureE6a`–`c` | 4 | the gluing checks of Theorem 18 |

  `EppsteinCheckSmall` also has `native_decide` sanity checks. No main theorem uses them.
- **Base cases.** The formal proofs need no exhaustive enumeration. Theorem 8 meets six small graphs, which are checked by kernel `decide`. The cases 16 ≤ n ≤ 22 of Theorem 18 are proved as in the paper: n = 16 by Proposition 16 and GP(8,3) (`EppsteinBase16.lean`), n = 18, 20 and 22 by ordinary induction steps.

## `lean_support/`: Python mirrors of the Lean checks

The four mirrors (`closure_mirror.py`, `e6_mirror.py`, `base16_mirror.py`, `expansion_frames_mirror.py`) enumerate exactly what the corresponding Lean checks enumerate, in the same order. Saved outputs are next to the scripts. Run the scripts from inside `lean_support/`.
- **`closure_mirror.py B|D5|Bstar`.** The closures of Lemma 7, Proposition 15 and Proposition 16, through interface vectors. They have 934, 16,692 and 5,684,667 combinations, and no violation. Outputs: `closure_mirror_B_out.txt`, `closure_mirror_D5_out.txt`, `closure_mirror_Bstar_out.txt`. Each run takes under half a minute.
- **`e6_mirror.py E6|N20`.** The gluing checks of Theorem 18, as in the Lean design.
  - It enumerates 101 frames (orbit representatives, with every set of edges inside W): 137,638 gluings for n ∈ {26, 32, 38} and 7,432 for n = 20.
  - It computes the right-hand side of Lemma 17 with exact children. The worst ratios to 2^{(n−2)/3} are 3/4 and 1 (that is, 64 at n = 20).
  - With `--full-theta --allowed-A`, it reproduces the enumerations of `girth7/glue_excess.py` (661,764 graphs) and `glue_n20.py` (13,576 graphs), with the same worst ratios.
  - It reads `members_estar_lean.txt`, the 43 members of E\* in the order of `lean/EppsteinMembersEStar.lean`.
  - Outputs: `e6_mirror_E6_out.txt`, `e6_mirror_N20_out.txt`, `e6_mirror_E6_glue_excess_out.txt`, `e6_mirror_N20_glue_n20_out.txt`.
- **`base16_mirror.py`.** Every number used in the case n = 16 of Theorem 18, from the Lean member list:
  - the B\* bounds 20 and 10;
  - the members with 16 vertices and 23 edges, and with 14 vertices and 19 edges;
  - the distances 1, 3, 5 between degree-2 vertices;
  - GP(8,3): pm = 33, h = 6, and the spoke matching.

  Output: `base16_mirror_out.txt`.
- **`expansion_frames_mirror.py`.** The configurations of the pentagon, hexagon and θ frames, and the expansion factors 15/16, 1 and at most 0.97174. The Heawood pattern gives 1.00634. Output: `expansion_frames_mirror_out.txt`.
- **`glue_n20.py`.** The n = 20 gluing check, written in the style of `girth7/glue_excess.py`. It also counts Hamilton cycles: the maximum h is 48 and the maximum expansion sum is 64. It needs `girth7/hcount_batch`. Output: `glue_n20_out.txt`.
- **`axiom_audit.lean`.** The axiom audit of `lean/SUMMARY.md` §6. For each main theorem it lists the axioms and every declaration that uses `Lean.ofReduceBool`. Run `lake env lean ../lean_support/axiom_audit.lean` from inside `lean/` after building; it takes about 1.5 minutes. Output: `axiom_audit_out.txt`.

## `review/`: exhaustive values of E(n), an independent cross-check

The proofs do not use these values.
- `review/hc_exhaustive.c` was written by a referee, independently of the other programs. It enumerates the chord diagrams on n vertices: a Hamilton cycle 0, …, n−1 plus a perfect matching of chords, no chord between cycle neighbours. It works up to rotation and reflection, keeping the lexicographically least diagram of each dihedral orbit and computing its stabiliser.
- **Completeness.** The orbit sizes 2n/|Stab| add up to A003436, the number of perfect matchings of K_n avoiding the n cycle edges: 222,304,897 for n = 20 and 4,704,612,119 for n = 22. `review/base_cases_audit.py` computes these numbers independently, by inclusion–exclusion and a transfer recursion. It also checks that the number of kept diagrams equals the Burnside count of dihedral orbits.
- **Two counts.** With `check = 1` the program counts Hamilton cycles in two independent ways: (A) perfect matchings with connected complement, and (B) depth-first search over Hamilton paths. Both counts were run on every diagram for n ≤ 20 and agree. The n = 22 run used count (A).
- **Results.** The maxima are 32, 64, 64, 128 for n = 16, 18, 20, 22, as Theorem 18 says. `sh review/run_hc_exhaustive.sh small|20|22` reruns them on one core (about 10 s, 5 min and 10 min). `review/hc_exhaustive_runs.txt` lists the job outputs and their totals.

Exact arithmetic is used throughout, in Fractions and in Q(2^{1/3}).
