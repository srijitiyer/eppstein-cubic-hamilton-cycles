import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Eppstein's Hamilton cycle bounds: definitions and statements (Milestone 1)

This file fixes the definitions and the formal statements of the results of
`../proof.md` and `../paper/main.tex`. Nothing is proved about them here except that the integer
forms of the statements are equivalent to the real-exponent forms of the paper.

**Graphs.** A graph is a Mathlib `SimpleGraph V` on a finite type `V` (so it is simple: no loops,
no parallel edges), `n = Fintype.card V`. Edges are unordered pairs `Sym2 V`.

**Hamilton cycles as edge sets.** Following the paper ("a Hamilton cycle is a set of edges"), a
Hamilton cycle of `G` is a finite set `C` of edges of `G` such that every vertex lies on exactly two
edges of `C` and the spanning subgraph `(V, C)` is connected (`IsHamCycle`). For `n ≥ 3` this is the
usual notion; cubic graphs have `n ≥ 4`.

* `hcThrough G e` is `h(G, e)`, the number of Hamilton cycles containing the edge `e`;
* `hcCount G` is `h(G)`, the number of Hamilton cycles;
* `pmCount G` is `pm(G)`, the number of perfect matchings (edge sets meeting every vertex once).

All three are `Nat.card` of a subtype of `Finset (Sym2 V)`, which is finite, so the statements
need no decidability instances. `hamCyclesThrough`, `hamCycles` give the same objects as `Finset`s.

**The statements.**
* `EppsteinConjecture` (paper Theorem 1): `h(G, e) ≤ 2^⌊n/3⌋`.
* `TotalCountCorollary` (paper Corollary 2): `h(G) ≤ (3/2)·2^⌊n/3⌋`.
* `TotalCountBound` (paper Theorem 3 / `proof.md` Theorem C): `h(G) ≤ 2^(n/3)` unless
  `n ∈ {4, 6, 10}`, where the maxima are `3, 6, 12`; equality for every `n ≡ 0 (mod 6)`, `n ≥ 12`.
* `ExactMaximum` (paper Theorem `exact` / `proof.md` Theorem E): for every even `n ≥ 16` the
  maximum of `h(G)` over cubic graphs on `n` vertices is exactly `2^⌊n/3⌋`.
* `SmallMaxima`: the maxima `3, 6, 6, 12, 16, 24` for `n = 4, …, 14` (`proof.md` Theorem E).
* `PerfectMatchingBound` (paper Theorem 2 / `proof.md` Theorem B).

Floors are natural-number division: `2 ^ (n / 3) = 2^⌊n/3⌋`. The irrational bound `2^(n/3)` of
Theorem C is stated as `h^3 ≤ 2^n`; `pow_three_le_two_pow_iff` proves this equivalent to
`(h : ℝ) ≤ 2^((n : ℝ)/3)`.
-/

namespace Eppstein

open Finset

/-! ### Cubic graphs, Hamilton cycles, perfect matchings -/

section Defs

variable {V : Type*}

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

variable [Fintype V]

open Classical in
/-- The Hamilton cycles of `G`, as a `Finset`. -/
noncomputable def hamCycles (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  Finset.univ.filter (IsHamCycle G)

open Classical in
/-- The Hamilton cycles of `G` through the edge `e`, as a `Finset`. -/
noncomputable def hamCyclesThrough (G : SimpleGraph V) (e : Sym2 V) : Finset (Finset (Sym2 V)) :=
  Finset.univ.filter fun C => IsHamCycle G C ∧ e ∈ C

theorem mem_hamCycles {G : SimpleGraph V} {C : Finset (Sym2 V)} :
    C ∈ hamCycles G ↔ IsHamCycle G C := by
  classical
  simp [hamCycles]

theorem mem_hamCyclesThrough {G : SimpleGraph V} {e : Sym2 V} {C : Finset (Sym2 V)} :
    C ∈ hamCyclesThrough G e ↔ IsHamCycle G C ∧ e ∈ C := by
  classical
  simp [hamCyclesThrough]

theorem hcThrough_eq_card (G : SimpleGraph V) (e : Sym2 V) :
    hcThrough G e = (hamCyclesThrough G e).card := by
  classical
  rw [hcThrough, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

theorem hcCount_eq_card (G : SimpleGraph V) : hcCount G = (hamCycles G).card := by
  classical
  rw [hcCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

end Defs

/-! ### Named small graphs -/

/-- `K₂`, a single edge. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

/-- The cycle `C₆`. -/
abbrev C6 : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6

/-- `J = θ(3,3,3)`: two vertices `0` and `7` joined by the three internally disjoint paths
`0-1-2-7`, `0-3-4-7` and `0-5-6-7`. -/
def thetaJ : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(2, 7), s(0, 3), s(3, 4), s(4, 7), s(0, 5), s(5, 6), s(6, 7)}

/-! ### The statements -/

/-- **Eppstein's conjecture** (paper Theorem 1, `proof.md` Theorem 1). Every edge of a simple
cubic graph on `n` vertices lies in at most `2^⌊n/3⌋` Hamilton cycles. -/
def EppsteinConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G →
    ∀ e ∈ G.edgeSet, hcThrough G e ≤ 2 ^ (Fintype.card V / 3)

/-- **Corollary 2.** A simple cubic graph on `n` vertices has at most `(3/2)·2^⌊n/3⌋` Hamilton
cycles. -/
def TotalCountCorollary : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G →
    2 * hcCount G ≤ 3 * 2 ^ (Fintype.card V / 3)

/-- The maximum number of Hamilton cycles of a simple cubic graph on `n` vertices is `m`: every
such graph has at most `m`, and some graph on `Fin n` has exactly `m`. -/
def IsMaxHC (n m : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G → Fintype.card V = n →
      hcCount G ≤ m) ∧
    ∃ G : SimpleGraph (Fin n), IsCubic G ∧ hcCount G = m

/-- **The total count** (paper Theorem 3, `proof.md` Theorem C). A simple cubic graph on `n`
vertices has at most `2^(n/3)` Hamilton cycles (stated as `h^3 ≤ 2^n`), unless `n ∈ {4, 6, 10}`;
for those orders the maximum is `3`, `6` and `12`. For every `n ≡ 0 (mod 6)` with `n ≥ 12` the bound
is attained. -/
def TotalCountBound : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G →
      Fintype.card V ≠ 4 → Fintype.card V ≠ 6 → Fintype.card V ≠ 10 →
      hcCount G ^ 3 ≤ 2 ^ Fintype.card V) ∧
    IsMaxHC 4 3 ∧ IsMaxHC 6 6 ∧ IsMaxHC 10 12 ∧
    ∀ n : ℕ, 12 ≤ n → 6 ∣ n → ∃ G : SimpleGraph (Fin n), IsCubic G ∧ hcCount G ^ 3 = 2 ^ n

/-- **The exact maximum** (paper Theorem `exact`, `proof.md` Theorem E). For every `n ≥ 16` the
maximum number of Hamilton cycles of a cubic graph on `n` vertices is exactly `2^⌊n/3⌋`. (Cubic
graphs have an even number of vertices, so the maximum exists exactly for even `n`.) -/
def ExactMaximum : Prop :=
  ∀ n : ℕ, 16 ≤ n → Even n → IsMaxHC n (2 ^ (n / 3))

/-- **The small maxima** (`proof.md` Theorem E): `E(4), …, E(14) = 3, 6, 6, 12, 16, 24`. -/
def SmallMaxima : Prop :=
  IsMaxHC 4 3 ∧ IsMaxHC 6 6 ∧ IsMaxHC 8 6 ∧ IsMaxHC 10 12 ∧ IsMaxHC 12 16 ∧ IsMaxHC 14 24

/-- **The perfect matching bound** (paper Theorem 2, `proof.md` Theorem B). Let `H` be connected,
with maximum degree at most `3`, girth at least `5` and a vertex of degree at most `2`. If `H` is
not `K₂`, `C₆` or `θ(3,3,3)`, then `pm(H) ≤ 2^((e(H) - v(H)/2 - 1)/3)`. -/
def PerfectMatchingBound : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    (∀ v, Nat.card (H.neighborSet v) ≤ 3) → 5 ≤ H.egirth →
    (∃ v, Nat.card (H.neighborSet v) ≤ 2) →
    IsEmpty (H ≃g K2) → IsEmpty (H ≃g C6) → IsEmpty (H ≃g thetaJ) →
    (pmCount H : ℝ) ≤
      (2 : ℝ) ^ (((Nat.card H.edgeSet : ℝ) - (Fintype.card V : ℝ) / 2 - 1) / 3)

/-! ### Integer and real forms -/

/-- `h ≤ 2^(n/3)` in integer form. -/
theorem pow_three_le_two_pow_iff (h n : ℕ) :
    h ^ 3 ≤ 2 ^ n ↔ (h : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := by
  have hX : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := by positivity
  have h3 : ((2 : ℝ) ^ ((n : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 3, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 2 n]
    congr 1
    push_cast
    ring
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg h) hX (by norm_num : (3 : ℕ) ≠ 0), h3,
    ← Nat.cast_le (α := ℝ)]
  push_cast
  rfl

/-- `h = 2^(n/3)` in integer form. -/
theorem pow_three_eq_two_pow_iff (h n : ℕ) :
    h ^ 3 = 2 ^ n ↔ (h : ℝ) = (2 : ℝ) ^ ((n : ℝ) / 3) := by
  have hX : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := by positivity
  have h3 : ((2 : ℝ) ^ ((n : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 3, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 2 n]
    congr 1
    push_cast
    ring
  constructor
  · intro e
    have e' : ((h : ℝ)) ^ 3 = ((2 : ℝ) ^ ((n : ℝ) / 3)) ^ 3 := by
      rw [h3]; exact_mod_cast e
    exact (pow_left_inj₀ (Nat.cast_nonneg h) hX (by norm_num : (3 : ℕ) ≠ 0)).1 e'
  · intro e
    have : ((h : ℝ)) ^ 3 = (2 : ℝ) ^ n := by rw [e, h3]
    exact_mod_cast this

/-- The first clause of `TotalCountBound` in the real-exponent form of the paper. -/
theorem totalCount_real_iff (V : Type) [Fintype V] (G : SimpleGraph V) :
    hcCount G ^ 3 ≤ 2 ^ Fintype.card V ↔
      (hcCount G : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 3) :=
  pow_three_le_two_pow_iff _ _

/-- When `3 ∤ n` the bound `2^(n/3)` is never attained (`proof.md` Theorem C). -/
theorem pow_three_ne_two_pow (h n : ℕ) (hn : ¬ 3 ∣ n) : h ^ 3 ≠ 2 ^ n := by
  intro e
  have hpos : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | hp
    · subst h0
      exfalso
      rw [zero_pow (by norm_num)] at e
      exact pow_ne_zero n two_ne_zero e.symm
    · exact hp
  have hdvd : h ∣ 2 ^ n := ⟨h ^ 2, by rw [← e]; ring⟩
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rw [← pow_mul] at e
  have := Nat.pow_right_injective le_rfl e
  exact hn ⟨k, by omega⟩

end Eppstein
