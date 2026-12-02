# Lean formalization of the Eppstein results: summary

> **Note for the arXiv ancillary files.** This summary was written in the author's Lean workspace, where the library lived in `general/eppstein-cubic-hamilton-count/lean/` and the supporting files in `../runs/lean_support/`. In the ancillary files the library is the standalone Lake package in this folder, and the supporting files are in `../lean_support/`. Build with `lake exe cache get` and `lake build` from inside this folder, and run the audit with `lake env lean ../lean_support/axiom_audit.lean`. The remarks on the paper's text in §2.3 refer to the previous version of the paper; the version that accompanies these files already follows the formal proof, and its base cases use no enumeration.

**Status (1 Dec 2026, Milestone 10).** The paper's main theorems are formalized in Lean 4 with Mathlib, with no hypotheses and no `sorry`:
- Eppstein's conjecture (paper Theorem `thm:main`);
- the total count: Corollary `cor:total` and Theorem `thm:total`;
- the perfect matching bound (Theorem `thm:pm`);
- the exact maximum `E(n) = 2^⌊n/3⌋` for every even `n ≥ 16` (Theorem `thm:exact`). Together with the small values this is the whole of `proof.md`'s Theorem E.

**The library.** `EppsteinHC` has 80 modules and 29,420 lines, in `general/eppstein-cubic-hamilton-count/lean/`. It uses Lean 4.19.0 and Mathlib `v4.19.0`.

**Axioms.** Every main theorem uses `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`.
- `Lean.ofReduceBool` comes only from 24 `native_decide` checks in 11 closure files (§6).
- The library declares no axiom and contains no `sorry`.

**The definitions are checked against Mathlib** (§3). `hcCount` counts exactly Mathlib's Hamiltonian cycles (`SimpleGraph.Walk.IsHamiltonianCycle`), and `pmCount` counts Mathlib's perfect matchings. These checks use only the three standard axioms.

Paper references are by label, with the numbers of the 1 Dec 2026 build of `paper/main.tex`. That build numbers the conjecture 1, so Theorem `thm:main` is Theorem 2.

---

## 1. Main theorems

| Lean theorem | statement | paper | module |
|---|---|---|---|
| `Eppstein.eppsteinConjecture` | `EppsteinConjecture` | Theorem `thm:main` (2) | `EppsteinMain` |
| `Eppstein.totalCountCorollary` | `TotalCountCorollary` | Corollary `cor:total` (3), the bound | `EppsteinTotalMain` |
| `Eppstein.corollaryTotal` | `CorollaryTotal` | Corollary `cor:total` (3), all of it | `EppsteinFinal` |
| `Eppstein.totalCountBound` | `TotalCountBound` | Theorem `thm:total` (4) | `EppsteinTotalMain` |
| `Eppstein.perfectMatchingBound` | `PerfectMatchingBound` | Theorem `thm:pm` (5) | `EppsteinTheoremB` |
| `Eppstein.smallMaxima` | `SmallMaxima` | `E(4), …, E(14)` | `EppsteinTotalMain` |
| `Eppstein.exactMaximum` | `ExactMaximum` | Theorem `thm:exact` (18) | `EppsteinExactMain` |
| `Eppstein.theoremE` | `TheoremE` | `proof.md` Theorem E: `E(n)` for every even `n ≥ 4` | `EppsteinFinal` |
| `Eppstein.eppstein_main` | `EppsteinConjecture ∧ TotalCountBound ∧ SmallMaxima ∧ ExactMaximum` | | `EppsteinFinal` |
| `Eppstein.eppstein_all` | the above with `TotalCountCorollary` and `PerfectMatchingBound` | | `EppsteinFinal` |

**Restatements with Mathlib's notions** (`EppsteinFinal`, §3):
- `eppsteinConjecture_walk`, `totalCountCorollary_walk`, `totalCountBound_walk`, `smallMaxima_walk`, `exactMaximum_walk`, `theoremE_walk` and `eppstein_main_walk`;
- `eppsteinConjecture_mathlib`, `hcCount_le_exact_mathlib` and `perfectMatchingBound_mathlib`.

**Internal results that correspond to paper statements:**

| paper | Lean | module |
|---|---|---|
| Lemma `lem:families` (7) | the closure checks `Cl.checkB_*` and `fam*_of_check` | `EppsteinClosureB`, `EppsteinFamilies` |
| Theorem `thm:multi` (8), cubic multigraphs | `theoremM : TheoremM` | `EppsteinMain` |
| Lemmas `lem:5c` (9) and `lem:5b` (10), exact forms | `Sq5cHyp.hcE_add_two`, `Sq5bHyp.hcE_eq_outside` | `EppsteinSquare5c`, `EppsteinSquare5b` |
| Proposition `prop:lower` (12) | `necklace_exists` | `EppsteinNecklace` |
| Lemma `lem:edge` (13) | `D2Hyp.hcTot_le` | `EppsteinEdgeRed` |
| Theorem `thm:reduction` (14) | the D3 induction `estep`, `theoremEInt_of_excess` | `EppsteinExact` |
| Proposition `prop:girth7` (15) | `thmD5`, `pm_le_girth7` | `EppsteinTheoremD5`, `EppsteinGirth7` |
| Proposition `prop:Bstar` (16) | `thmBStar` | `EppsteinTheoremBStar` |
| Lemma `lem:expansion` (17) | `hcTot_le_expansion` | `EppsteinExpansion` |
| the upper bound of Theorem 18 for each graph | `hcCount_le_exact` (`n ≥ 16 → h(G) ≤ 2^⌊n/3⌋`) | `EppsteinExactMain` |
| Corollary `cor:alg` (11), the listing algorithm | not formalized; its counting content is Theorem M | — |

---

## 2. The statements

Graphs are Mathlib `SimpleGraph V` on a `Fintype V`, so they are simple, and `n = Fintype.card V`. Edges are unordered pairs `Sym2 V`, and `s(u, v)` is the pair `{u, v}`. Natural-number division is the floor, so `2 ^ (n / 3)` is `2^⌊n/3⌋`.

### 2.1 Definitions (`EppsteinDefs`, verbatim; `variable {V : Type*}`)

```lean
/-- `G` is **cubic**: every vertex has exactly three neighbours. -/
def IsCubic (G : SimpleGraph V) : Prop :=
  ∀ v : V, Nat.card (G.neighborSet v) = 3

/-- `C` is (the edge set of) a **Hamilton cycle** of `G`: every element of `C` is an edge of `G`,
every vertex lies on exactly two edges of `C`, and the spanning subgraph with edge set `C` is
connected. -/
def IsHamCycle (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  (C : Set (Sym2 V)) ⊆ G.edgeSet ∧ (∀ v : V, Nat.card {u : V // s(v, u) ∈ C} = 2) ∧
    (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Connected

/-- `h(G, e)`: the number of Hamilton cycles of `G` that contain the edge `e`. -/
noncomputable def hcThrough (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Nat.card {C : Finset (Sym2 V) // IsHamCycle G C ∧ e ∈ C}

/-- `h(G)`: the number of Hamilton cycles of `G`. -/
noncomputable def hcCount (G : SimpleGraph V) : ℕ :=
  Nat.card {C : Finset (Sym2 V) // IsHamCycle G C}

/-- `M` is (the edge set of) a **perfect matching** of `G`: every element of `M` is an edge of `G`
and every vertex lies on exactly one edge of `M`. -/
def IsPerfectMatchingSet (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (M : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ v : V, Nat.card {u : V // s(v, u) ∈ M} = 1

/-- `pm(G)`: the number of perfect matchings of `G`. -/
noncomputable def pmCount (G : SimpleGraph V) : ℕ :=
  Nat.card {M : Finset (Sym2 V) // IsPerfectMatchingSet G M}

/-- The maximum number of Hamilton cycles of a simple cubic graph on `n` vertices is `m`: every
such graph has at most `m`, and some graph on `Fin n` has exactly `m`. -/
def IsMaxHC (n m : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G → Fintype.card V = n →
      hcCount G ≤ m) ∧
    ∃ G : SimpleGraph (Fin n), IsCubic G ∧ hcCount G = m

/-- `K₂`, a single edge. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

/-- The cycle `C₆`. -/
abbrev C6 : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6

/-- `J = θ(3,3,3)`: two vertices `0` and `7` joined by the three internally disjoint paths
`0-1-2-7`, `0-3-4-7` and `0-5-6-7`. -/
def thetaJ : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(2, 7), s(0, 3), s(3, 4), s(4, 7), s(0, 5), s(5, 6), s(6, 7)}
```

**What the definitions say.**
- **A Hamilton cycle is a set of edges**, as in the paper. Every vertex lies on exactly two of its edges, and the edges connect all vertices. Since `C ⊆ G.edgeSet` contains no loops, `Nat.card {u // s(v, u) ∈ C}` is the degree of `v` in `C`.
- **`h(G, e)` and `h(G)`** count such edge sets, so each cycle is counted once, whatever its start vertex and direction. The same holds for perfect matchings.
- **No decidability instances are needed.** All counts are `Nat.card` of subtypes of the finite type `Finset (Sym2 V)`.
- **`IsMaxHC n m`** says that `m` is the maximum of `h` over simple cubic graphs on `n` vertices, and that it is attained.

### 2.2 The statement predicates (verbatim)

From `EppsteinDefs`:

```lean
/-- Eppstein's conjecture (paper Theorem `thm:main`). -/
def EppsteinConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G →
    ∀ e ∈ G.edgeSet, hcThrough G e ≤ 2 ^ (Fintype.card V / 3)

/-- Corollary `cor:total`, the bound: `h(G) ≤ (3/2)·2^⌊n/3⌋`. -/
def TotalCountCorollary : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G →
    2 * hcCount G ≤ 3 * 2 ^ (Fintype.card V / 3)

/-- Theorem `thm:total`. -/
def TotalCountBound : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G →
      Fintype.card V ≠ 4 → Fintype.card V ≠ 6 → Fintype.card V ≠ 10 →
      hcCount G ^ 3 ≤ 2 ^ Fintype.card V) ∧
    IsMaxHC 4 3 ∧ IsMaxHC 6 6 ∧ IsMaxHC 10 12 ∧
    ∀ n : ℕ, 12 ≤ n → 6 ∣ n → ∃ G : SimpleGraph (Fin n), IsCubic G ∧ hcCount G ^ 3 = 2 ^ n

/-- Theorem `thm:exact`. -/
def ExactMaximum : Prop :=
  ∀ n : ℕ, 16 ≤ n → Even n → IsMaxHC n (2 ^ (n / 3))

/-- `E(4), …, E(14) = 3, 6, 6, 12, 16, 24`. -/
def SmallMaxima : Prop :=
  IsMaxHC 4 3 ∧ IsMaxHC 6 6 ∧ IsMaxHC 8 6 ∧ IsMaxHC 10 12 ∧ IsMaxHC 12 16 ∧ IsMaxHC 14 24

/-- Theorem `thm:pm`. -/
def PerfectMatchingBound : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    (∀ v, Nat.card (H.neighborSet v) ≤ 3) → 5 ≤ H.egirth →
    (∃ v, Nat.card (H.neighborSet v) ≤ 2) →
    IsEmpty (H ≃g K2) → IsEmpty (H ≃g C6) → IsEmpty (H ≃g thetaJ) →
    (pmCount H : ℝ) ≤
      (2 : ℝ) ^ (((Nat.card H.edgeSet : ℝ) - (Fintype.card V : ℝ) / 2 - 1) / 3)
```

From `EppsteinFinal`:

```lean
def maxHC (n : ℕ) : ℕ :=
  if n = 4 then 3 else if n = 6 then 6 else if n = 8 then 6 else if n = 10 then 12
  else if n = 12 then 16 else if n = 14 then 24 else 2 ^ (n / 3)

/-- `proof.md` Theorem E: `E(n)` for every even `n ≥ 4`. -/
def TheoremE : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → IsMaxHC n (maxHC n)

/-- Corollary `cor:total` in full. -/
def CorollaryTotal : Prop :=
  TotalCountCorollary ∧
    ∀ n : ℕ, 6 ≤ n → 6 ∣ n → ∃ G : SimpleGraph (Fin n), IsCubic G ∧ 2 ^ (n / 3) ≤ hcCount G
```

**What the statements say.**
- **`EppsteinConjecture`.** In every simple cubic graph on `n` vertices, every edge lies in at most `2^⌊n/3⌋` Hamilton cycles.
- **`TotalCountCorollary`.** Every simple cubic graph has `h(G) ≤ (3/2)·2^⌊n/3⌋`.
- **`CorollaryTotal`.** That bound, and for every `n ≡ 0 (mod 6)` with `n ≥ 6`, a cubic graph with at least `2^{n/3}` Hamilton cycles. So for these `n` the maximum lies in `[2^{n/3}, (3/2)·2^{n/3}]`.
- **`TotalCountBound`.** `h(G) ≤ 2^{n/3}`, written `h³ ≤ 2^n`, unless `n ∈ {4, 6, 10}`. At those orders the maxima are `3, 6, 12`. For every `n ≡ 0 (mod 6)` with `n ≥ 12` the bound is attained.
  - `totalCount_real_iff` and `pow_three_le_two_pow_iff` prove the cube form equivalent to the real form `(h : ℝ) ≤ 2^{(n : ℝ)/3}`.
  - `pow_three_eq_two_pow_iff` does the same for the equality clause.
- **`SmallMaxima`.** The maxima for `n = 4, 6, …, 14` are `3, 6, 6, 12, 16, 24`.
- **`ExactMaximum`.** For every even `n ≥ 16` the maximum is exactly `2^⌊n/3⌋`. No cubic graph has an odd number of vertices, so the maximum exists only for even `n`.
- **`TheoremE`.** `E(n)` for every even `n ≥ 4`: the small values, then `2^⌊n/3⌋`.
- **`PerfectMatchingBound`.** Let `H` be connected, with maximum degree at most 3 and girth at least 5 (Mathlib's `egirth`, which is `⊤` for forests), and with a vertex of degree at most 2. If `H` is not isomorphic to `K₂`, `C₆` or `θ(3,3,3)`, then `pm(H) ≤ 2^{(e(H) − v(H)/2 − 1)/3}`.

**Internal statements** (proof layer `(w : Sym2 V → ℕ, S : Finset V)`, multigraphs inside an ambient type):
- **`TheoremM`** (`EppsteinGraph`): for every cubic multigraph and every edge, `hcW w S e ≤ 2 ^ (bigN w S / 3)`, where `N` is `n` plus the number of digons (paper Theorem `thm:multi`).
- **`ConsequenceB'`** (`EppsteinStep4`): `pm(G − e)³ ≤ 2^{n−2}` when `G − e` is connected with no 3- or 4-cycle.
- **`TheoremC`** (`EppsteinTotal`): the first clause of `TotalCountBound`.
- **`TheoremEInt`, `ExcessBound`** (`EppsteinExact`): `h ≤ 2^⌊n/3⌋` for simple cubic multigraphs with `n ≥ 16`, and the excess case of Part E.

The bridges `hcW_wOf`, `hcTot_wOf` and `pm_wOf` identify the internal counts with `hcThrough`, `hcCount` and `pmCount`.

### 2.3 Check against the paper

`paper/main.tex` (1 Dec 2026) was compared statement by statement with the definitions above.

| paper | Lean | result |
|---|---|---|
| Theorem `thm:main` (2): simple cubic `G`, edge `e`, `h(G,e) ≤ 2^⌊n/3⌋` | `EppsteinConjecture` | matches |
| Corollary `cor:total` (3), first sentence: `h(G) ≤ (3/2)·2^⌊n/3⌋` | `TotalCountCorollary` | matches |
| Corollary `cor:total` (3), "consequently, the maximum lies between `2^{n/3}` and `(3/2)·2^{n/3}` for all `n ≡ 0 (mod 6)`" | not in `TotalCountCorollary` | added as `CorollaryTotal` (`n ≥ 6`), proved |
| Theorem `thm:total` (4) | `TotalCountBound` | matches. The specific attaining graphs (`K₄`, `K₃,₃`, the 10-vertex graph, Eppstein's necklaces) are given as `∃ G`; the proofs use exactly those graphs |
| Theorem `thm:pm` (5): `H ∉ {K₂, C₆, J}` | `IsEmpty (H ≃g ·)` for the three graphs | matches ("not isomorphic to"); `J = θ(3,3,3)` checked against the paper's description |
| Theorem `thm:exact` (18): "for every `n ≥ 16`" | `ExactMaximum` with `Even n` | matches on the `n` where a maximum exists (no odd cubic graphs); the paper could say "every even `n ≥ 16`" |
| `proof.md` Theorem E: `E(4), …, E(14) = 3, 6, 6, 12, 16, 24` and `2^⌊n/3⌋` from 16 | `TheoremE` | matches |

**No mathematical mismatch was found.** Three remarks:
1. **Theorem numbers in docstrings.** The docstrings of `EppsteinDefs`, `EppsteinMain`, `EppsteinMFinal`, `EppsteinTheoremB`, `EppsteinTotal`, `EppsteinTotalFinal` and `EppsteinTotalMain` say:
   - "paper Theorem 1" for `EppsteinConjecture`;
   - "Corollary 2" for `TotalCountCorollary`;
   - "Theorem 3" for `TotalCountBound`;
   - "Theorem 2" for `PerfectMatchingBound`.

   The current build numbers them 2, 3, 4 and 5, since the conjecture takes number 1. "Theorem 2" for the perfect matching bound fits no numbering with a shared counter.

   `EppsteinExactMain` and `EppsteinExact` ("Theorem 18", "Theorems 14 and 18") match the current build. Existing modules were not edited (milestone rule). `EppsteinFinal` cites labels.
2. **Universe.** The statements quantify over `V : Type`. Every finite graph is isomorphic to one on `Fin n`, so nothing is lost.
3. **The paper text on base cases.** §7, the proof of Theorem 14 and the proof of Theorem 18 still describe the base cases `16 ≤ n ≤ 22` as an exhaustive enumeration that is part of the proof. The formal proof does not need it (§8). Another agent maintains the paper.

---

## 3. The definitions against Mathlib (`EppsteinWalk`) and the restatements (`EppsteinFinal`)

**Hamilton cycles** (`EppsteinWalk`, `variable {V : Type*} [DecidableEq V] [Fintype V]`):

```lean
theorem isHamCycle_iff_walk (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    IsHamCycle G C ↔
      ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = C

theorem hcCount_eq_walkHcCount (G : SimpleGraph V) : hcCount G = walkHcCount G
theorem hcThrough_eq_walkHcThrough (G : SimpleGraph V) (e : Sym2 V) :
    hcThrough G e = walkHcThrough G e
theorem setOf_isHamCycle_eq_range (G : SimpleGraph V) :
    {C : Finset (Sym2 V) | IsHamCycle G C} =
      Set.range fun x : (Σ u : V, {p : G.Walk u u // p.IsHamiltonianCycle}) =>
        x.2.1.edges.toFinset
theorem IsHamCycle.three_le_card (hC : IsHamCycle G C) : 3 ≤ Fintype.card V
```

`walkHcCount G` is `Nat.card {C // ∃ u (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = C}`, and `walkHcThrough` adds `e ∈ p.edges`.

**The `n ≥ 3` hypothesis is not needed.** For `n ≤ 2` both sides of the iff are false.

**The proof.**
- **`←`.** The neighbours of `v` along `C` are its neighbours in `p.toSubgraph`, and there are two (`IsCycle.ncard_neighborSet_toSubgraph_eq_two`). Every vertex is reached along an initial segment of `p`.
- **`→`.** `fromEdgeSet C` is connected and 2-regular. By Mathlib's `IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp` it carries a cycle `p` through all vertices.
  - `p` is Hamiltonian: the tail of its support has no duplicates and contains every vertex.
  - `p` uses every edge of `C`, because both `C`-neighbours of each vertex are its cycle neighbours (`IsCycle.adj_toSubgraph_iff_of_isCycles`).
  - Finally `p` is transferred to `G`.

**Perfect matchings and regularity.**
- **Perfect matchings.** `pmCount_eq_card_isPerfectMatching : pmCount G = Nat.card {M : G.Subgraph // M.IsPerfectMatching}`. The map is `M ↦ M.edgeSet`, with inverse `pmSubgraph`.
- **Cubic graphs.** `IsCubic G ↔ G.IsRegularOfDegree 3` is the existing `isCubic_iff_regular` (`EppsteinBasic`).

**Restatements** (`EppsteinFinal`).
- **Walk statements.** `IsMaxHCWalk`, `EppsteinConjectureWalk`, `TotalCountCorollaryWalk`, `TotalCountBoundWalk`, `SmallMaximaWalk`, `ExactMaximumWalk` and `TheoremEWalk` replace `hcCount`/`hcThrough` by `walkHcCount`/`walkHcThrough`.
  - Each is proved **equivalent** to the original: `isMaxHC_iff_walk`, `eppsteinConjecture_iff_walk`, `totalCountCorollary_iff_walk`, `totalCountBound_iff_walk`, `smallMaxima_iff_walk`, `exactMaximum_iff_walk`, `theoremE_iff_walk`.
  - Each is then proved.
- **The headline bounds in Mathlib's vocabulary only:**

```lean
theorem eppsteinConjecture_mathlib (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    Nat.card {C : Finset (Sym2 V) // ∃ (u : V) (p : G.Walk u u),
      p.IsHamiltonianCycle ∧ p.edges.toFinset = C ∧ e ∈ p.edges} ≤ 2 ^ (Fintype.card V / 3)

theorem hcCount_le_exact_mathlib (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hn : 16 ≤ Fintype.card V) :
    Nat.card {C : Finset (Sym2 V) // ∃ (u : V) (p : G.Walk u u),
      p.IsHamiltonianCycle ∧ p.edges.toFinset = C} ≤ 2 ^ (Fintype.card V / 3)

theorem perfectMatchingBound_mathlib (V : Type) [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hconn : H.Connected) (hdeg : ∀ v, H.degree v ≤ 3) (hg : 5 ≤ H.egirth)
    (hmin : ∃ v, H.degree v ≤ 2) (hK2 : IsEmpty (H ≃g K2)) (hC6 : IsEmpty (H ≃g C6))
    (hJ : IsEmpty (H ≃g thetaJ)) :
    (Nat.card {M : H.Subgraph // M.IsPerfectMatching} : ℝ) ≤
      (2 : ℝ) ^ (((H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) / 2 - 1) / 3)
```

---

## 4. Dependency structure (M1–M9, M10)

**The milestones, each building on the earlier ones.**
- **M1, definitions and bridges.** `EppsteinDefs` holds the statements and `EppsteinBasic` the statement-level identities. `EppsteinGraph` is the proof layer `(w, S)`, with the bridges `hcW_wOf`, `hcTot_wOf`, `pm_wOf` and `eppsteinConjecture_of_theoremM`. `EppsteinSuppress` and `EppsteinDigon` are the first exact reductions.
- **M2, exact reductions.** `EppsteinArith` is the `F` arithmetic. `EppsteinCut` covers cuts and pinned counts, and `EppsteinSwap` is the path-swap engine. The reductions themselves:
  - Step 3: `EppsteinTriangle`;
  - Lemmas 5b and 5c: `EppsteinSquare5b`, `EppsteinSquare5c`;
  - Step 2: `EppsteinTwoCut`;
  - Step 1: `EppsteinDigonPin`;
  - Step 4's `h ≤ pm`: `EppsteinPMBound`;
  - Lemma D2: `EppsteinEdgeRed`.
- **M3, Theorem M from B′.** `EppsteinTheoremM` and `EppsteinDegree` hold the skeleton. `EppsteinMTools`, `EppsteinSmallM`, `EppsteinStep1`–`4` and `EppsteinSquare`–`Square3` give the case analysis. `EppsteinMFinal` proves `theoremM_of_B'` and `eppsteinConjecture_of_B'`.
- **M4, the generic Theorem B induction.** `EppsteinPotential`, `EppsteinPM` and `EppsteinThmBGen` prove `thmBGen` from closure hypotheses. `EppsteinFrames` handles isomorphism transfer.
- **M5, the verified closure checker and its checks.** The checker is `EppsteinClosureDefs`, `Lemmas`, `Glue`, `Decomp` and `Sound`, with `EppsteinCycleIso` and `EppsteinFamilies`. Its checks give:
  - `EppsteinClosureB` (native_decide) → `EppsteinTheoremB`: `theoremB`, `perfectMatchingBound`, `consequenceB'`;
  - then `EppsteinMain`: `eppsteinConjecture = eppsteinConjecture_of_B' consequenceB'` and `theoremM`;
  - `EppsteinClosureD5` (native_decide) → `EppsteinTheoremD5`: `thmD5`;
  - `EppsteinMembersEStar`, then `EppsteinClosureBStar1`–`5` (native_decide) → `EppsteinTheoremBStar`: `thmBStar`.
- **M6, Theorem C from B′.** `EppsteinTotalTools`, `EppsteinTotal` (the induction `cstep`), `EppsteinTotalCycles`, `EppsteinSmallMaxGraphs`, `EppsteinTotalIso`, `EppsteinNecklace` (lower bounds) and `EppsteinTotalFinal` lead to `EppsteinTotalMain`. It proves `totalCountBound`, `smallMaxima`, `totalCountCorollary` and `theoremC`, all applied to `consequenceB'`.
- **M7, Part E infrastructure.**
  - `EppsteinExpansion`: E2, and the child bound from `thmBStar`/`theoremB`.
  - `EppsteinExpFrames`: the frames.
  - `EppsteinExpFactor`: E3.
  - `EppsteinGirthCycles`: shortest cycles.
  - `EppsteinPentAdj`: E4.
  - `EppsteinGirth7`: D6, from `thmD5`.
  - `EppsteinPartE`: `partE_step`, which gives `h ≤ 2^⌊n/3⌋` or an excess frame.
- **M8, the excess case.** `EppsteinExcessDefs`, `Sound`, `Glue` and `Real`, with `EppsteinClosureN20` and `EppsteinClosureE6a`–`c` (native_decide), lead to `EppsteinExcess`: `excess_hcTot_le`.
- **M9, Theorem D3 and the base case.** `EppsteinBase16` proves `n = 16` by B\* and GP(8,3). `EppsteinExact` is the D3 induction from `n = 16`: `theoremEInt_of_excess` and `exactMaximum_of_excess`. `EppsteinExactMain` proves `exactMaximum = exactMaximum_of_excess excessBound`.
- **M10, statement hygiene.** `EppsteinWalk` imports only `EppsteinDefs` and Mathlib. `EppsteinFinal` imports `EppsteinMain`, `EppsteinTotalMain`, `EppsteinExactMain` and `EppsteinWalk`.

**Which closure checks each result uses** (computed by the audit, §6):
- **Theorem B's checks only** (`EppsteinClosureB`, 6): Eppstein's conjecture, Theorem M, Corollary `cor:total`, Theorem `thm:total`, the small maxima and the perfect matching bound. Theorem B enters through Step 4 of Theorem M and through Theorem C.
- **All 24 checks:** the exact maximum and Theorem E. Its sources:
  - B through Theorems M and C;
  - D5 through D6 (girth ≥ 7);
  - B\* through Part E's child bound and the `n = 16` base case;
  - N20 and E6 through the excess case.

---

## 5. Modules

Check times are `lake env lean <file>` or `lake build` wall times from the milestone status files, one file at a time, including about 1.5–2 s of imports. The `native_decide` files are marked **(nd)**.

| module | ms | lines | check | purpose |
|---|---|---:|---:|---|
| `EppsteinDefs` | M1 | 242 | 1.5 s | definitions and statement predicates; integer ↔ real forms |
| `EppsteinBasic` | M1 | 271 | 2 s | decidable forms; `IsCubic ↔ IsRegularOfDegree 3`; a Hamilton cycle has `n` edges; `∑_e h(G,e) = n·h(G)`; Corollary 2 from Theorem 1; `h(G,e) ≤ pm(G−e)` |
| `EppsteinCheckSmall` | M1 | 169 | 11 s | sanity checks on `K₄`, `K₃,₃`, the cube and the 10-vertex graph (nd); its graph definitions are reused, its checks are used by no theorem |
| `EppsteinGraph` | M1 | 308 | 1.5 s | proof layer `(w, S)`; `IsHC`, `hcW`, `hcTot`, `pm`; `TheoremM`; bridges to the statements |
| `EppsteinSuppress` | M1 | 535 | 2 s | forced edges; suppressing a vertex with two neighbours (explicit bijection) |
| `EppsteinDigon` | M1 | 161 | 1.5 s | the digon reduction of Step 1 (`x ≁ y`), exact |
| `EppsteinArith` | M2 | 61 | 2 s | `F(N) = 2^⌊N/3⌋`: monotone, submultiplicative, `2F(N−3) = F(N)` |
| `EppsteinCut` | M2 | 561 | 2.5 s | cut parity, Step 0, closed sets, pinned counts `hcE`, parallel copies |
| `EppsteinSwap` | M2 | 783 | 2 s | the path-swap engine behind all exact reductions; contracting a path to an edge |
| `EppsteinTriangle` | M2 | 594 | 8 s | Step 3, triangle contraction, exact, with the pinned table |
| `EppsteinSquare5b` | M2 | 706 | 12 s | Lemma 5b, exact (`h(G) = 2h(G′)`), pinned table |
| `EppsteinSquare5c` | M2 | 941 | 12 s | Lemma 5c, exact: `h(G,e) + 2h(G−Q,e) = h(G₁,e) + h(G₂,e)` |
| `EppsteinTwoCut` | M2 | 631 | 2.5 s | Step 2, the 2-edge-cut product, exact and pinned |
| `EppsteinDigonPin` | M2 | 360 | 3 s | Step 1 at every pinned edge, both digon cases |
| `EppsteinPMBound` | M2 | 61 | 1.5 s | `h(G,e) ≤ pm(G−e)` in the proof layer |
| `EppsteinEdgeRed` | M2 | 600 | 3.5 s | Lemma D2, `h(G) ≤ h(G₁) + h(G₂)`, via the 2-switch |
| `EppsteinTheoremM` | M2/M3 | 177 | 2 s | Theorem M skeleton (`MReduce`, `theoremM_of_reduce`), step arithmetic, adapters |
| `EppsteinDegree` | M2/M3 | 199 | 2 s | degree and digon bookkeeping; `G/T` is a cubic multigraph |
| `EppsteinPotential` | M4 | 301 | 2.0 s | `α`, `k(X)`, `φ`, integer tests, case inequalities |
| `EppsteinPM` | M4 | 921 | 1.8 s | perfect matchings: expansion, components, cycles, girth, the class `𝒢_g`, children |
| `EppsteinMTools` | M3 | 353 | 3 s | induction hypothesis `MIH`/`MStep`, `theoremM_of_step`, counting tools |
| `EppsteinThmBGen` | M4 | 968 | 5.0 s | the generic Theorem B induction `thmBGen` and its three instances |
| `EppsteinSmallM` | M3 | 527 | 7 s | the six small graphs `D₄`, `D₆`, `K₄`, `K₃,₃`, cube, Wagner (kernel `decide`) |
| `EppsteinFrames` | M4 | 526 | 1.9 s | isomorphism transfer (`IsoOn`), the bad-child decomposition |
| `EppsteinStep1` | M3 | 693 | 5 s | Step 1, digons, every configuration |
| `EppsteinStep2` | M3 | 548 | 3 s | Step 2, 2-edge-cuts (`x₁ ∼ x₂` by a digon contraction) |
| `EppsteinStep3` | M3 | 186 | 9 s | Step 3, triangles (`K₄` or the pinned table) |
| `EppsteinStep4` | M3 | 137 | 2 s | Step 4; the hypothesis `ConsequenceB'` |
| `EppsteinSquare` | M3 | 362 | 5 s | Step 5: ports of a 4-cycle, 5a (`K₃,₃`), reduced graphs cubic |
| `EppsteinSquare2` | M3 | 354 | 4 s | Step 5b; Lemma 5c as an induction step (5c(i)) |
| `EppsteinSquare3` | M3 | 353 | 4 s | Step 5c(ii) without ladders; the whole of Step 5 |
| `EppsteinMFinal` | M3 | 106 | 2 s | `theoremM_of_B'`, `eppsteinConjecture_of_B'` |
| `EppsteinClosureDefs` | M5 | 457 | 1.8 s | the computable closure checker (`checkPat`, `checkJobs`) |
| `EppsteinClosureLemmas` | M5 | 527 | 1.9 s | pm tables by bitmask DP; `verifyCycle`, `verifyIso` |
| `EppsteinClosureGlue` | M5 | 427 | 2.0 s | realizations of a pattern; the gluing identity |
| `EppsteinTotalTools` | M6 | 210 | 2 s | Theorem C tools: forced edges, fact (D), Corollary 2 internally, parity, cube arithmetic |
| `EppsteinClosureDecomp` | M5 | 339 | 1.7 s | the bad-child decomposition of a real graph |
| `EppsteinClosureSound` | M5 | 672 | 2.3 s | soundness of the checker (`closure_sound`) |
| `EppsteinTotal` | M6 | 701 | 9 s | the Theorem C induction (`cstep`), `theoremC_of_B'` |
| `EppsteinTotalCycles` | M6 | 204 | 2 s | Hamilton cycles from vertex lists; lower bounds for `h(G)` |
| `EppsteinSmallMaxGraphs` | M6 | 132 | 5 s | `K₄`, `K₃,₃`, cube, 10-vertex graph, Heawood: 3, 6, 6, 12, 24 listed cycles (kernel `decide`) |
| `EppsteinCycleIso` | M5 | 323 | 2.5 s | a connected 2-regular graph is `C_n` |
| `EppsteinFamilies` | M5 | 895 | 9.2 s | the eight family patterns; family hypotheses from checks |
| `EppsteinClosureB` | M5 | 47 | 1.7 s | (nd) Theorem B members and the five families of Lemma 3 |
| `EppsteinTheoremB` | M5 | 351 | 2.9 s | `theoremB`, `perfectMatchingBound`, `consequenceB'` |
| `EppsteinTotalIso` | M6 | 231 | 2 s | relabelling: isomorphic graphs have equal `h`; realization on `Fin n` |
| `EppsteinMain` | M5 | 25 | 1.8 s | `eppsteinConjecture`, `theoremM` |
| `EppsteinClosureD5` | M5 | 58 | 6.4 s | (nd) D5 members and eight patterns |
| `EppsteinTheoremD5` | M5 | 50 | 1.5 s | `thmD5` (girth 7, `β = 0.529`) |
| `EppsteinNecklace` | M6 | 619 | 8 s | necklaces: `h = 2^⌊n/3⌋` for every even `n ≥ 8` |
| `EppsteinTotalFinal` | M6 | 109 | 2 s | `TotalCountBound`, `SmallMaxima`, `TotalCountCorollary` from B′ |
| `EppsteinTotalMain` | M6 | 34 | 1 s | `totalCountBound`, `smallMaxima`, `totalCountCorollary`, `theoremC` |
| `EppsteinMembersEStar` | M5 | 67 | 1.8 s | the 43 members of `E*` (generated data) |
| `EppsteinClosureBStar1` | M5 | 34 | 24.3 s | (nd) `E*` members and six families |
| `EppsteinClosureBStar2` | M5 | 21 | 92.8 s | (nd) Fam3a₂, first-block members 0–10 |
| `EppsteinClosureBStar3` | M5 | 21 | 63.9 s | (nd) Fam3a₂, members 11–21 |
| `EppsteinClosureBStar4` | M5 | 21 | 55.4 s | (nd) Fam3a₂, members 22–32 |
| `EppsteinClosureBStar5` | M5 | 21 | 50.9 s | (nd) Fam3a₂, members 33–42 |
| `EppsteinTheoremBStar` | M5 | 79 | 1.6 s | `thmBStar` (girth 5, `β = α⁻²`) |
| `EppsteinExpansion` | M7 | 623 | 2.7 s | configurations, E2 (`hcTot_le_expansion`), child exponent and bound, `Excess` |
| `EppsteinExpFrames` | M7 | 768 | 14.8 s | frame patterns (pentagon, hexagon, `θ(3,3,3)`), configurations by kernel `decide`, `expSum_frame` |
| `EppsteinExcessDefs` | M8 | 386 | 2.2 s | the computable excess check (frames, gluings, leaf values) |
| `EppsteinExpFactor` | M7 | 558 | 5.4 s | E3 factors, exact in `ℚ(∛2)`; the non-excess bounds |
| `EppsteinGirthCycles` | M7 | 990 | 7.0 s | girth cases; `Pent`/`Hex`/`Theta` from shortest cycles; port adjacencies |
| `EppsteinPentAdj` | M7 | 366 | 4.1 s | E4, adjacent pentagon ports |
| `EppsteinGirth7` | M7 | 347 | 3.2 s | Corollary D6 (girth ≥ 7); `conn_del2` |
| `EppsteinPartE` | M7 | 323 | 2.3 s | `partE_step`: `h ≤ 2^⌊n/3⌋` or an excess frame |
| `EppsteinExcessSound` | M8 | 900 | 3.4 s | soundness of the excess check |
| `EppsteinClosureN20` | M8 | 24 | 20 s | (nd) the `n = 20` excess check, 101 frames |
| `EppsteinClosureE6a` | M8 | 23 | 64 s | (nd) the E6 check, frames 0–59 |
| `EppsteinClosureE6b` | M8 | 23 | 131 s | (nd) the E6 check, frame 60 (88,216 gluings) |
| `EppsteinClosureE6c` | M8 | 23 | 24 s | (nd) the E6 check, frames 61 to the end |
| `EppsteinExcessGlue` | M8 | 536 | 2.1 s | a real frame is a glued graph (canonical placement `qStar`) |
| `EppsteinExcessReal` | M8 | 1010 | 3.7 s | M7's frames as real frames; member copies; the sums agree term by term |
| `EppsteinExcess` | M8 | 293 | 4.9 s | frame automorphisms; `excess_hcTot_le` |
| `EppsteinBase16` | M9 | 575 | 17.5 s | `n = 16`: B\* and GP(8,3) (`h ≤ pm − 1 = 32`), kernel `decide` |
| `EppsteinExact` | M9 | 680 | 9.6 s | the D3 induction (`estep`), `theoremEInt_of_excess`, `exactMaximum_of_excess` |
| `EppsteinExactMain` | M9 | 52 | 1.9 s | `exactMaximum`, `hcCount_le_exact` |
| `EppsteinWalk` | M10 | 278 | 2.6 s | `IsHamCycle` ↔ Mathlib Hamiltonian cycles; `pmCount` ↔ Mathlib perfect matchings |
| `EppsteinFinal` | M10 | 272 | 3.4 s | combined theorems; Theorem E; Corollary 3 in full; walk and Mathlib-only restatements |
| **total** | | **29,420** | **≈ 814 s** | 80 modules |

---

## 6. Axiom audit and the `native_decide` inventory

**The audit.**
- **The script.** `../runs/lean_support/axiom_audit.lean` imports all 80 modules. Its output is in `axiom_audit_out.txt` in the same folder. Run it with `lake env lean general/eppstein-cubic-hamilton-count/runs/lean_support/axiom_audit.lean` from the `math-research` root; it takes about 1.5 minutes.
- **The walk.** For each main theorem it walks the dependency closure exactly as `#print axioms` does (`Lean.CollectAxioms`): types and values of definitions, theorems and opaques; types of constructors and recursors; inductives with their constructors.
- **What it lists:**
  - the axioms of each closure, compared with Lean's own `collectAxioms`;
  - every declaration whose own type or value mentions `Lean.ofReduceBool`;
  - every library declaration mentioning `sorryAx`.

**Per theorem.** A closure has about 17,500–23,700 declarations for the theorems built on Theorem B or B\*, 7,600 for `excessBound`, and 5,000–7,100 for the definition checks.

| theorems | `#print axioms` | declarations using `Lean.ofReduceBool` |
|---|---|---|
| `eppsteinConjecture`, `theoremM`, `perfectMatchingBound`, `totalCountBound`, `smallMaxima`, `totalCountCorollary`, `theoremC`, `corollaryTotal`, `eppsteinConjecture_walk`, `totalCountCorollary_walk`, `totalCountBound_walk`, `smallMaxima_walk`, `eppsteinConjecture_mathlib`, `perfectMatchingBound_mathlib`, `theoremB`, `consequenceB'` | `propext`, `Classical.choice`, `Lean.ofReduceBool`, `Quot.sound` | 6 (`EppsteinClosureB`) |
| `thmD5` | same | 9 (`EppsteinClosureD5`) |
| `thmBStar`, `base16` | same | 5 (`EppsteinClosureBStar1`–`5`) |
| `excessBound` | same | 4 (`EppsteinClosureN20`, `E6a`, `E6b`, `E6c`) |
| `exactMaximum`, `hcCount_le_exact`, `theoremE`, `eppstein_main`, `eppstein_all`, `exactMaximum_walk`, `theoremE_walk`, `eppstein_main_walk`, `hcCount_le_exact_mathlib` | same | 24 (all eleven closure files) |
| `isHamCycle_iff_walk`, `hcCount_eq_walkHcCount`, `hcThrough_eq_walkHcThrough`, `pmCount_eq_card_isPerfectMatching`, `isCubic_iff_regular` | `propext`, `Classical.choice`, `Quot.sound` | 0 |

**The `native_decide` inventory.**
- Each `native_decide` theorem `T` has an auxiliary Boolean `T._nativeDecide_1`, which is compiled and evaluated.
- It also has an auxiliary lemma `T._proof_N`, which applies `Lean.ofReduceBool` to it. These lemmas are the only declarations that use `Lean.ofReduceBool`.

| module | `native_decide` theorems (auxiliary lemma `T._proof_1`) | count | check time | used by |
|---|---|---:|---:|---|
| `EppsteinClosureB` | `Cl.membersB_ok`, `Cl.checkB_fam2`, `_fam3a1`, `_fam3a2`, `_fam3c1`, `_fam3c2` | 6 | 1.7 s | `theoremB` → `consequenceB'` → every main theorem |
| `EppsteinClosureD5` | `Cl.membersD5_ok`, `Cl.checkD5_fam1a`, `_fam1b`, `_fam2`, `_fam3a1`, `_fam3a2`, `_fam3b`, `_fam3c1`, `_fam3c2` | 9 | 6.4 s | `thmD5` → D6 → `exactMaximum` |
| `EppsteinClosureBStar1` | `Cl.checkBStar_main` | 1 | 24.3 s | `thmBStar` → Part E, `base16` → `exactMaximum` |
| `EppsteinClosureBStar2` | `Cl.checkBStar_3a2_1` | 1 | 92.8 s | same |
| `EppsteinClosureBStar3` | `Cl.checkBStar_3a2_2` | 1 | 63.9 s | same |
| `EppsteinClosureBStar4` | `Cl.checkBStar_3a2_3` | 1 | 55.4 s | same |
| `EppsteinClosureBStar5` | `Cl.checkBStar_3a2_4` | 1 | 50.9 s | same |
| `EppsteinClosureN20` | `XS.checkN20` | 1 | 20 s | `excess_hcTot_le` → `exactMaximum` |
| `EppsteinClosureE6a` | `XS.checkE6a` | 1 | 64 s | same |
| `EppsteinClosureE6b` | `XS.checkE6b` | 1 | 131 s | same |
| `EppsteinClosureE6c` | `XS.checkE6c` | 1 | 24 s | same |
| **in the closures** | | **24** | **≈ 534 s (8.9 min)** | |
| `EppsteinCheckSmall` | `K4_hcThroughD`, `K4_hcCountD`, `K4_pmD`, `K33_hcThroughD`, `K33_hcCountD`, `K33_pmD`, `cube_hcThroughD`, `cube_hcCountD`, `graph10_hcCountD` (auxiliary lemmas `T._proof_4`) | 9 | 11 s | **none**: outside the closure of every main theorem |

All names above are in namespace `Eppstein`; `Cl.` is `Eppstein.Cl.`, `XS.` is `Eppstein.XS.`. The theorem names (as opposed to the auxiliary lemmas) are `Eppstein.Cl.checkB_fam2` etc.

**Other axioms, and `sorry`.**
- **No other axiom occurs.** For every theorem the walk gives the same set as Lean's `collectAxioms`.
- **`Lean.trustCompiler`.** Walking also into the type of `Lean.ofReduceBool` (`∀ a b : Bool, Lean.reduceBool a = b → a = b`) reaches the opaque `Lean.reduceBool`, whose body mentions `Lean.trustCompiler : True`. In Lean 4.19 that axiom marks trust in the compiler. It is the trust that `native_decide` already implies, not an extra assumption.
- **The library declares no axiom.** The 361 axiom-kind entries attributed to library modules are *unsafe* compiler-generated specializations (`…_spec_N`). Unsafe constants cannot occur in theorems, and none is in any closure.
- **No `sorry`.** There is no `sorry` or `admit` in the sources. No library declaration mentions `sorryAx`, and the build log has no "declaration uses 'sorry'".
- **No unsafe escape hatches.** There is no `implemented_by`, `extern`, `unsafe` or `debug.skipKernelTC` in the sources.

---

## 7. Build

```sh
cd <workspace root>                          # in this package: cd into this folder (see the note at the top)
export PATH="<Lean 4.19.0 toolchain>/bin:$PATH"
lake build EppsteinHC                       # the whole library (80 modules)
lake build EppsteinFinal                    # the final statements and everything they import
lake env lean general/eppstein-cubic-hamilton-count/lean/EppsteinWalk.lean     # one file
lake env lean general/eppstein-cubic-hamilton-count/runs/lean_support/axiom_audit.lean   # the audit
```

**Setup.**
- **Toolchain.** `leanprover/lean4:v4.19.0` (`math-research/lean-toolchain`); the binaries are in `math-research/.runs/lean/lean-4.19.0-darwin_aarch64/bin`.
- **Mathlib.** Tag `v4.19.0`, commit `c44e0c8ee63c` (`lake-manifest.json`). Its build must be present in `.lake/packages/mathlib/.lake/build`, as it is here. This library never rebuilds Mathlib.
- **The library entry.** `[[lean_lib]] name = "EppsteinHC"` in the root `lakefile.toml`, with `srcDir = "general/eppstein-cubic-hamilton-count/lean"` and 80 roots.

**Time.**
- **From scratch** (Mathlib built), checking every file once takes about 14 minutes of CPU. About 9 of those minutes are the `native_decide` files.
- **Wall-clock.** Lake checks independent files in parallel, and the longest import chain is about 3.5 minutes (through `EppsteinClosureBStar2`, 93 s). So the build should take roughly 4–8 minutes on a multi-core machine. These are estimates from per-file measurements; a full clean rebuild was not run in M10.
- **The two heaviest files** are `EppsteinClosureE6b` (131 s) and `EppsteinClosureBStar2` (93 s).
- **An up-to-date build** (2,908 jobs) replays in about 1 s.

---

## 8. Findings about the informal proof

**No error was found.** Every step of `proof.md` and the paper that was formalized holds as stated. That covers Parts A–E, Theorem D3 and the base cases. The findings below are simplifications and points that the formal proof makes explicit. They are collected from `M3_STATUS.txt`–`M9_STATUS.txt` and this milestone.

### 8.1 No exhaustive enumeration is needed

1. **Theorem M** (Theorem `thm:multi`). The computer check of all cubic multigraphs with at most 8 vertices (2,068,662 checks) is not needed. The induction runs for every `n` and meets only six small graphs, `D₄`, `D₆`, `K₄`, `K₃,₃`, the cube and the Wagner graph. Each is checked in the kernel.
2. **Theorem C** (Theorem `thm:total`). The base cases `n ≤ 10` follow from Corollary 2 and parity. Attainment comes from explicit lists of Hamilton cycles (kernel `decide`). `E(12)` and `E(14)` need no enumeration either:
   - `E(12) ≤ 16` comes from Theorem C, and a necklace attains it;
   - `E(14) ≤ 24` comes from Corollary 2, and the Heawood graph attains it.
3. **Theorem E, base cases `16 ≤ n ≤ 22`.** The paper takes them from the referee's exhaustive enumeration of chord diagrams. The induction instead runs uniformly from `n = 16`:
   - **`n = 16`: B\* plus one explicit graph.** Take any edge `uv`; then `h ≤ pm(G) = pm(G − uv) + pm(G − u − v)`.
     - If `G − uv` is not a member of `E*`, then B\* gives `pm(G − uv) ≤ 20`. Either B\* gives `pm(G − u − v) ≤ 10`, or `G − u − v` is one of the two members of order 14 (`pm` 11 or 12). Either way `h ≤ 32`.
     - Otherwise `G − uv` is one of the three members of order 16 with 23 edges. Two of them are impossible. For one, its two vertices of degree 2 are adjacent, but `u ≁ v` in `G − uv`. For the other, they are joined by a path of length 3, which closes a 4-cycle with `uv`.
     - The third makes `G` the Möbius–Kantor graph GP(8,3), with `pm = 33`.
     - Its spokes form a perfect matching whose complement is two 8-cycles, so it is not the complement of a Hamilton cycle. Hence `h ≤ pm − 1 = 32`; in fact `h(GP(8,3)) = 6`.
   - **`n = 18`** follows from Theorem C.
   - **`n = 20`** is Part E with `E(16) ≤ 32` from the induction and the new `n = 20` excess check.
   - **`n = 22`** is Lemma D2 with `E(20) ≤ 64`.

   The referee's enumeration therefore becomes an independent cross-check.
4. **Lemma 3** (`lem:families`), B\* and D5. Verified closure computations replace the 394,210-graph enumeration:
   - B: 934 combinations; D5: 16,692; B\*: 5,684,667; 0 violations;
   - isomorphisms to members are found and verified inside the check, so there are no certificate files;
   - no seed generation of the exceptions with at most 14 vertices is needed, since closure of `E*` under the families suffices.
5. **E6.** The gluing check bounds the E2 expansion sum with exact children (pm tables of the `E*` members) and counts no Hamilton cycles.

### 8.2 Simplifications

- **Step 5c(ii)** needs no maximal ladder, no Lemma S and no prism or Möbius counts. The four cases are: the cube; the Wagner graph; `a″ ∼ b″`; and otherwise the end square under 5c(i).
  - In the case `a″ ∼ b″`, Step 1 with `x ∼ y` gives `F(N − 1)`.
  - Theorems C and E use the same argument.
- **Step 2's ladder peeling** is a single digon contraction plus the induction hypothesis.
- **Part C.**
  - At a 2-edge-cut both cut edges are forced, so `h(G) = h(G, f)` and the product `P_X P_Y` is not needed.
  - At a digon, `h(G) = h(G, ux)`.
  - The inequality checks for `n = 12, …, 20` collapse to `U(m) ≤ 2^{(m+1)/3}` for `m ≥ 8`. The only nontrivial case is `U(10)³ = 1728 ≤ 2048`.
- **Theorem B, Case 3**, needs no maximal path: a boundary edge from degree 2 to degree 3 and at most three steps suffice.
- **E4.** At girth 5 both triangle contractions are simple, so `h ≤ 2E(n−4)`. `F(n−3)` is never needed.
- **E2.**
  - It needs no "distinct ends" hypothesis when configurations are matchings; that hypothesis is used only in the exponent formula.
  - The formula `k(X) = n + e(S) − 5/2·|S| − 3/2·|L| + e(W)` holds for every `W`.
- **The θ factor.** All 63 proper subsets of the six adjacency pairs give a factor `≤ 1` without the admissibility filter. The full set, which is Heawood, gives `(36α + 12α²)/64 ≈ 1.0063 > 1`.
- **E6.**
  - The bound holds for the expansion sum itself: at most `3/4` of `2^{(n−2)/3}` for `n ∈ {26, 32, 38}`, and equality at `n = 20` (C6, `L = []`, member E18).
  - It also holds without the port-adjacency hypotheses of the frames.
- **D6** covers girth ≥ 7 for every `n ≥ 16`, so `n = 20` needs no separate girth-7 argument.

### 8.3 Points made explicit

- **D3's chain.** `E(n−2) ≤ F(n−2)` is false for `n − 2 = 14` (`E(14) = 24 > 16`), and `n − 4 = 12` is tight.
  - The paper's induction starts at `n = 24`, so it is not affected.
  - An induction from `n = 16` uses `h ≤ 2^⌊(m+1)/3⌋` for `m = 12, 14`, which every step tolerates.
- **The `n = 16` list in PLAN §4.6** (8 simple graphs) has duplicates. At girth ≥ 5 only 3 distinct graphs remain.
- **Lemma 5c holds exactly:** `h(G, e) + 2h(G − Q, e) = h(G₁, e) + h(G₂, e)` for every edge `e` off the 4-cycle `Q`. At the legs, `h(G, aa′) = h(G₁, a′b′) + h(G₂, d′a′)`.
- **Case 3a's exponent 5** uses `y ≁ z` (girth), and 3c needs no girth fact.
- **Family checks in Cases 1 and 3b** are needed exactly when `β < α⁻¹`, i.e. for B\* and D5.
- **Stub-degree constraints.** The constraints of the Python closures are sound. `bstar_families2.py`'s 394,210 graphs include frames that cannot arise from a configuration.
- **Consequence B′.** "`G − e` is not exceptional" holds by degrees alone.
- **`J` and `E*`.** Theorem B's `J` and member 4 of `E*` are the same graph with different labels, so an explicit isomorphism is needed.
- **Hypotheses used implicitly:**
  - the 2-edge-cut product needs a third vertex on each side;
  - contracting a path to an edge needs a vertex outside the path, which holds for `n ≥ 7`;
  - Step 3 of Part C needs `G/T` simple;
  - the necklace product needs at least two beads;
  - Step 4's "`G − e` connected" comes from 3-edge-connectivity;
  - D2 allows `a₁ ∼ a₂`.
- **`proof.md` E2.** The sentence "If `W` is independent, then … + e(W)" mixes the two forms. The paper's version (independent `W`, no `e(W)`) is correct.
- **Definitions (M10).** The paper's convention "a Hamilton cycle is a set of edges" counts exactly Mathlib's Hamiltonian cycles, each once, for every `n`. Likewise `pm` counts Mathlib's perfect matchings.

---

## 9. Deviations from the plan

- **Size and time.**
  - The library has 80 modules instead of the planned 40–50. The closure checks are split so that each file stays under about 2.5 minutes, and the checkers are split into definitions, lemmas and soundness.
  - The work took 10 sessions instead of the planned 15–21.
  - `native_decide` takes about 9 minutes in total, against an estimate of 8–18.
- **M2.**
  - Instead of one bijection per reduction, a single path-swap engine (`EppsteinSwap`) with pinned counts `hcE` serves every reduction.
  - Hypotheses are local structures (`TriHyp`, `Sq5bHyp`, …).
  - Lemma 5c is proved in exact form.
- **M3.**
  - There is no `EppsteinLadder` (§8.2).
  - The small graphs use kernel `decide`, not `native_decide`.
  - An explicit induction hypothesis (`MIH`/`MStep`) replaces `MCaseAnalysis`.
- **M4.**
  - The gluing identity is computed by vertex expansion at the core vertices, not by the stub-matching sum `pm_glue`.
  - Girth is defined by lists.
  - `pm(C_m)` is proved only as an upper bound.
- **M5.**
  - There are no certificate files: the cycle and isomorphism searches run inside the check, and only their verifiers are trusted.
  - B\* is split over five files.
  - One family hypothesis per symmetric case suffices (`Cfg2.swap`, `Cfg3b.rev`).
- **M6.**
  - The 2-edge-cut product bound is replaced by forced edges.
  - Necklaces are built on `ℕ × ℕ` and transferred to `Fin n`.
  - The small maxima come from explicit cycle lists (no `hcViaPM`).
  - `EppsteinCheckSmall`'s `native_decide` checks are not used.
- **M7.**
  - A generic frame pattern type comes with one bijection proof for all frames.
  - E3 is exact in `ℚ(∛2)` (a norm test).
  - The E6 component bound is proved in M7.
- **M8.**
  - Every adjacency set inside `W` is enumerated (101 frames, 137,638 gluings), so no allowed-adjacency lists are needed.
  - Symmetry is used for all three frame types.
  - Completeness goes through a canonical placement.
  - There are 4 `native_decide` files instead of 6–10.
- **M9.**
  - `n = 16` needs one explicit graph and `h ≤ pm − 1`: no `hcViaPM` and no `native_decide`.
  - There are no separate `base18`, `base20` or `base22`.
- **M10.**
  - **The walk check** needs no `n ≥ 3` hypothesis. A `pmCount` cross-check against Mathlib was added. `IsCubic ↔ IsRegularOfDegree 3` already existed (`isCubic_iff_regular`).
  - **"`PerfectMatchingBound` ↔ internal Theorem B" (plan row).** The direction that is needed, internal ⇒ statement, is M5's `perfectMatchingBound`; the converse is not formalized.
  - **The audit script** lives in `runs/lean_support/`, not in the library.
  - **The paper text** is maintained separately.
  - **Paper theorem numbers.** Docstring numbers in earlier modules were left unchanged (§2.3).

---

## 10. Supporting files (`../runs/lean_support/`)

- **Python mirrors that index-match the Lean enumerations:**
  - `closure_mirror.py` (B, D5, B\*);
  - `e6_mirror.py` (E6 and `n = 20`);
  - `expansion_frames_mirror.py` (configurations and factors);
  - `base16_mirror.py` (`n = 16`);
  - `smallmax_cycles.py` (the listed Hamilton cycles);
  - `familiesB_sizes.py`, `glue_n20.py` and `n16_base.py`.

  Their outputs sit next to them as `*_out.txt`.
- **The audit:** `axiom_audit.lean` (§6) and `axiom_audit_out.txt`.
- **Milestone reports:** `M3_STATUS.txt`–`M10_STATUS.txt` in this folder, and `PLAN.md` for the original plan.
