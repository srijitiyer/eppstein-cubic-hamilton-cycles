import EppsteinMain
import EppsteinTotalMain
import EppsteinExactMain
import EppsteinWalk

/-!
# The Eppstein results: final statements (Milestone 10)

This file collects the main theorems of the library in one place, states the paper's Theorem E
in full, and restates every result with Mathlib's Hamiltonian cycles (`EppsteinWalk`).

**The statements** (definitions in `EppsteinDefs`; paper `paper/main.tex`, cited by label, with the
numbers of the 1 Dec 2026 build, in which the conjecture environment shares the theorem counter):
* `EppsteinConjecture`: Theorem `thm:main` (Theorem 2), `h(G, e) ≤ 2^⌊n/3⌋`.
* `TotalCountCorollary`: the bound of Corollary `cor:total` (Corollary 3); `CorollaryTotal` below is
  the whole corollary, including the range `[2^{n/3}, (3/2)·2^{n/3}]` of the maximum for `6 ∣ n`.
* `TotalCountBound`: Theorem `thm:total` (Theorem 4).
* `PerfectMatchingBound`: Theorem `thm:pm` (Theorem 5).
* `ExactMaximum`: Theorem `thm:exact` (Theorem 18), for the even `n` on which a maximum exists.
* `SmallMaxima`: `E(4), …, E(14) = 3, 6, 6, 12, 16, 24` (`proof.md` Theorem E).
* `TheoremE` (here): `proof.md` Theorem E, `E(n)` for every even `n ≥ 4`.

**Main theorems.** `eppstein_main` (the four of the milestone plan), `eppstein_all` (every statement
of `EppsteinDefs`), `theoremE`, `corollaryTotal`.

**Mathlib's Hamiltonian cycles.** `IsMaxHCWalk`, `EppsteinConjectureWalk`, … are the statements with
`hcCount`/`hcThrough` replaced by `walkHcCount`/`walkHcThrough` (the number of edge sets of walks
`p` with `p.IsHamiltonianCycle`). Each is proved *equivalent* to the original (`*_iff_walk`), and
proved (`eppsteinConjecture_walk`, `totalCountCorollary_walk`, `totalCountBound_walk`,
`smallMaxima_walk`, `exactMaximum_walk`, `theoremE_walk`, and together `eppstein_main_walk`).
`eppsteinConjecture_mathlib`, `hcCount_le_exact_mathlib` and `perfectMatchingBound_mathlib` state
the headline bounds with Mathlib's definitions only (`IsRegularOfDegree 3`, `IsHamiltonianCycle`,
`degree`, `Subgraph.IsPerfectMatching`).

The axioms of every main theorem are `propext`, `Classical.choice`, `Quot.sound` and
`Lean.ofReduceBool` (the `native_decide` closure checks; see `SUMMARY.md` for the audit).
-/

namespace Eppstein

/-! ### The main theorems together -/

/-- **The main results**: Eppstein's conjecture (Theorem `thm:main`), the total count (Theorem
`thm:total`), the small maxima, and the exact maximum `2^⌊n/3⌋` for every even `n ≥ 16` (Theorem
`thm:exact`). -/
theorem eppstein_main : EppsteinConjecture ∧ TotalCountBound ∧ SmallMaxima ∧ ExactMaximum :=
  ⟨eppsteinConjecture, totalCountBound, smallMaxima, exactMaximum⟩

/-- **Every statement of `EppsteinDefs`**, including Corollary `cor:total` and the perfect matching
bound (Theorem `thm:pm`). -/
theorem eppstein_all :
    EppsteinConjecture ∧ TotalCountCorollary ∧ TotalCountBound ∧ PerfectMatchingBound ∧
      SmallMaxima ∧ ExactMaximum :=
  ⟨eppsteinConjecture, totalCountCorollary, totalCountBound, perfectMatchingBound, smallMaxima,
    exactMaximum⟩

/-! ### Theorem E in full -/

/-- The maximum `E(n)` of the number of Hamilton cycles over cubic graphs on `n` vertices:
`3, 6, 6, 12, 16, 24` for `n = 4, 6, …, 14`, and `2^⌊n/3⌋` for `n ≥ 16`. -/
def maxHC (n : ℕ) : ℕ :=
  if n = 4 then 3 else if n = 6 then 6 else if n = 8 then 6 else if n = 10 then 12
  else if n = 12 then 16 else if n = 14 then 24 else 2 ^ (n / 3)

theorem maxHC_of_le {n : ℕ} (hn : 16 ≤ n) : maxHC n = 2 ^ (n / 3) := by
  unfold maxHC
  split_ifs <;> omega

/-- **Theorem E** (`proof.md` Theorem E; paper Theorem `thm:exact` with the small values): for every
even `n ≥ 4`, the maximum number of Hamilton cycles of a cubic graph on `n` vertices is `maxHC n`,
i.e. `3, 6, 6, 12, 16, 24` for `n = 4, …, 14` and exactly `2^⌊n/3⌋` for every even `n ≥ 16`. -/
def TheoremE : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → IsMaxHC n (maxHC n)

/-- **Theorem E**: `E(n)` for every even `n ≥ 4`. -/
theorem theoremE : TheoremE := by
  intro n hn he
  obtain ⟨h4, h6, h8, h10, h12, h14⟩ := smallMaxima
  obtain ⟨k, hk⟩ := he
  rcases (by omega : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ 16 ≤ n) with
    rfl | rfl | rfl | rfl | rfl | rfl | h16
  · simpa [maxHC] using h4
  · simpa [maxHC] using h6
  · simpa [maxHC] using h8
  · simpa [maxHC] using h10
  · simpa [maxHC] using h12
  · simpa [maxHC] using h14
  · rw [maxHC_of_le h16]
    exact exactMaximum n h16 ⟨k, hk⟩

/-! ### Corollary `cor:total` in full -/

/-- **Corollary `cor:total`** (paper Corollary 3) in full: every simple cubic graph on `n` vertices
has at most `(3/2)·2^⌊n/3⌋` Hamilton cycles, and for every `n ≡ 0 (mod 6)` (`n ≥ 6`) some cubic
graph on `n` vertices has at least `2^{n/3}`; so the maximum lies between `2^{n/3}` and
`(3/2)·2^{n/3}`. -/
def CorollaryTotal : Prop :=
  TotalCountCorollary ∧
    ∀ n : ℕ, 6 ≤ n → 6 ∣ n → ∃ G : SimpleGraph (Fin n), IsCubic G ∧ 2 ^ (n / 3) ≤ hcCount G

theorem corollaryTotal : CorollaryTotal := by
  refine ⟨totalCountCorollary, fun n hn h6 => ?_⟩
  rcases (by omega : n = 6 ∨ 8 ≤ n) with rfl | h8
  · obtain ⟨-, G, hG, hc⟩ := smallMaxima.2.1
    exact ⟨G, hG, by rw [hc]; norm_num⟩
  · obtain ⟨G, hG, hc⟩ :=
      necklace_exists h8 (by obtain ⟨k, rfl⟩ := h6; exact ⟨3 * k, by ring⟩)
    exact ⟨G, hG, hc.ge⟩

/-! ### The statements with Mathlib's Hamiltonian cycles -/

/-- `IsMaxHC n m` with Mathlib's Hamiltonian cycles: every cubic graph on `n` vertices has at most
`m` Hamiltonian cycles (`walkHcCount`), and some cubic graph on `Fin n` has exactly `m`. -/
def IsMaxHCWalk (n m : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsCubic G →
      Fintype.card V = n → walkHcCount G ≤ m) ∧
    ∃ G : SimpleGraph (Fin n), IsCubic G ∧ walkHcCount G = m

/-- `EppsteinConjecture` with Mathlib's Hamiltonian cycles. -/
def EppsteinConjectureWalk : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsCubic G →
    ∀ e ∈ G.edgeSet, walkHcThrough G e ≤ 2 ^ (Fintype.card V / 3)

/-- `TotalCountCorollary` with Mathlib's Hamiltonian cycles. -/
def TotalCountCorollaryWalk : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsCubic G →
    2 * walkHcCount G ≤ 3 * 2 ^ (Fintype.card V / 3)

/-- `TotalCountBound` with Mathlib's Hamiltonian cycles. -/
def TotalCountBoundWalk : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsCubic G →
      Fintype.card V ≠ 4 → Fintype.card V ≠ 6 → Fintype.card V ≠ 10 →
      walkHcCount G ^ 3 ≤ 2 ^ Fintype.card V) ∧
    IsMaxHCWalk 4 3 ∧ IsMaxHCWalk 6 6 ∧ IsMaxHCWalk 10 12 ∧
    ∀ n : ℕ, 12 ≤ n → 6 ∣ n → ∃ G : SimpleGraph (Fin n), IsCubic G ∧ walkHcCount G ^ 3 = 2 ^ n

/-- `SmallMaxima` with Mathlib's Hamiltonian cycles. -/
def SmallMaximaWalk : Prop :=
  IsMaxHCWalk 4 3 ∧ IsMaxHCWalk 6 6 ∧ IsMaxHCWalk 8 6 ∧ IsMaxHCWalk 10 12 ∧
    IsMaxHCWalk 12 16 ∧ IsMaxHCWalk 14 24

/-- `ExactMaximum` with Mathlib's Hamiltonian cycles. -/
def ExactMaximumWalk : Prop :=
  ∀ n : ℕ, 16 ≤ n → Even n → IsMaxHCWalk n (2 ^ (n / 3))

/-- `TheoremE` with Mathlib's Hamiltonian cycles. -/
def TheoremEWalk : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → IsMaxHCWalk n (maxHC n)

theorem isMaxHC_iff_walk (n m : ℕ) : IsMaxHC n m ↔ IsMaxHCWalk n m := by
  constructor
  · rintro ⟨h1, G, hG, hc⟩
    refine ⟨fun V _ _ G hG hn => ?_, G, hG, ?_⟩
    · rw [← hcCount_eq_walkHcCount]; exact h1 V G hG hn
    · rw [← hcCount_eq_walkHcCount]; exact hc
  · rintro ⟨h1, G, hG, hc⟩
    refine ⟨fun V _ G hG hn => ?_, G, hG, ?_⟩
    · classical
      rw [hcCount_eq_walkHcCount]; exact h1 V G hG hn
    · rw [hcCount_eq_walkHcCount]; exact hc

theorem eppsteinConjecture_iff_walk : EppsteinConjecture ↔ EppsteinConjectureWalk := by
  constructor
  · intro h V _ _ G hG e he
    rw [← hcThrough_eq_walkHcThrough]; exact h V G hG e he
  · intro h V _ G hG e he
    classical
    rw [hcThrough_eq_walkHcThrough]; exact h V G hG e he

theorem totalCountCorollary_iff_walk : TotalCountCorollary ↔ TotalCountCorollaryWalk := by
  constructor
  · intro h V _ _ G hG
    rw [← hcCount_eq_walkHcCount]; exact h V G hG
  · intro h V _ G hG
    classical
    rw [hcCount_eq_walkHcCount]; exact h V G hG

theorem totalCountBound_iff_walk : TotalCountBound ↔ TotalCountBoundWalk := by
  unfold TotalCountBound TotalCountBoundWalk
  rw [isMaxHC_iff_walk, isMaxHC_iff_walk, isMaxHC_iff_walk]
  constructor
  · rintro ⟨h1, h4, h6, h10, h12⟩
    refine ⟨fun V _ _ G hG a b c => ?_, h4, h6, h10, fun n hn h6 => ?_⟩
    · rw [← hcCount_eq_walkHcCount]; exact h1 V G hG a b c
    · obtain ⟨G, hG, hc⟩ := h12 n hn h6
      exact ⟨G, hG, by rw [← hcCount_eq_walkHcCount]; exact hc⟩
  · rintro ⟨h1, h4, h6, h10, h12⟩
    refine ⟨fun V _ G hG a b c => ?_, h4, h6, h10, fun n hn h6 => ?_⟩
    · classical
      rw [hcCount_eq_walkHcCount]; exact h1 V G hG a b c
    · obtain ⟨G, hG, hc⟩ := h12 n hn h6
      exact ⟨G, hG, by rw [hcCount_eq_walkHcCount]; exact hc⟩

theorem smallMaxima_iff_walk : SmallMaxima ↔ SmallMaximaWalk := by
  unfold SmallMaxima SmallMaximaWalk
  simp only [isMaxHC_iff_walk]

theorem exactMaximum_iff_walk : ExactMaximum ↔ ExactMaximumWalk := by
  unfold ExactMaximum ExactMaximumWalk
  simp only [isMaxHC_iff_walk]

theorem theoremE_iff_walk : TheoremE ↔ TheoremEWalk := by
  unfold TheoremE TheoremEWalk
  simp only [isMaxHC_iff_walk]

/-- **Eppstein's conjecture with Mathlib's Hamiltonian cycles.** -/
theorem eppsteinConjecture_walk : EppsteinConjectureWalk :=
  eppsteinConjecture_iff_walk.1 eppsteinConjecture

/-- **Corollary `cor:total`'s bound with Mathlib's Hamiltonian cycles.** -/
theorem totalCountCorollary_walk : TotalCountCorollaryWalk :=
  totalCountCorollary_iff_walk.1 totalCountCorollary

/-- **Theorem `thm:total` with Mathlib's Hamiltonian cycles.** -/
theorem totalCountBound_walk : TotalCountBoundWalk :=
  totalCountBound_iff_walk.1 totalCountBound

/-- **The small maxima with Mathlib's Hamiltonian cycles.** -/
theorem smallMaxima_walk : SmallMaximaWalk :=
  smallMaxima_iff_walk.1 smallMaxima

/-- **The exact maximum (Theorem `thm:exact`) with Mathlib's Hamiltonian cycles.** -/
theorem exactMaximum_walk : ExactMaximumWalk :=
  exactMaximum_iff_walk.1 exactMaximum

/-- **Theorem E with Mathlib's Hamiltonian cycles.** -/
theorem theoremE_walk : TheoremEWalk :=
  theoremE_iff_walk.1 theoremE

/-- **The main results with Mathlib's Hamiltonian cycles.** -/
theorem eppstein_main_walk :
    EppsteinConjectureWalk ∧ TotalCountBoundWalk ∧ SmallMaximaWalk ∧ ExactMaximumWalk :=
  ⟨eppsteinConjecture_walk, totalCountBound_walk, smallMaxima_walk, exactMaximum_walk⟩

/-! ### The headline bounds in Mathlib's vocabulary only -/

/-- **Eppstein's conjecture in Mathlib's vocabulary**: in a `3`-regular simple graph on `n`
vertices, every edge `e` lies in at most `2^⌊n/3⌋` Hamiltonian cycles
(`SimpleGraph.Walk.IsHamiltonianCycle`), each cycle counted once, as its edge set. -/
theorem eppsteinConjecture_mathlib (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    Nat.card {C : Finset (Sym2 V) // ∃ (u : V) (p : G.Walk u u),
      p.IsHamiltonianCycle ∧ p.edges.toFinset = C ∧ e ∈ p.edges} ≤ 2 ^ (Fintype.card V / 3) :=
  eppsteinConjecture_walk V G (isCubic_iff_regular.2 hG) e he

/-- **The upper bound of Theorem E in Mathlib's vocabulary**: a `3`-regular simple graph on
`n ≥ 16` vertices has at most `2^⌊n/3⌋` Hamiltonian cycles, each counted once, as its edge set. -/
theorem hcCount_le_exact_mathlib (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hn : 16 ≤ Fintype.card V) :
    Nat.card {C : Finset (Sym2 V) // ∃ (u : V) (p : G.Walk u u),
      p.IsHamiltonianCycle ∧ p.edges.toFinset = C} ≤ 2 ^ (Fintype.card V / 3) := by
  have h := hcCount_le_exact V G (isCubic_iff_regular.2 hG) hn
  rwa [hcCount_eq_walkHcCount] at h

/-- **The perfect matching bound (Theorem `thm:pm`) in Mathlib's vocabulary**: degrees are
`SimpleGraph.degree`, the edge count is `edgeFinset.card`, and perfect matchings are Mathlib's
`Subgraph.IsPerfectMatching`. -/
theorem perfectMatchingBound_mathlib (V : Type) [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hconn : H.Connected) (hdeg : ∀ v, H.degree v ≤ 3) (hg : 5 ≤ H.egirth)
    (hmin : ∃ v, H.degree v ≤ 2) (hK2 : IsEmpty (H ≃g K2)) (hC6 : IsEmpty (H ≃g C6))
    (hJ : IsEmpty (H ≃g thetaJ)) :
    (Nat.card {M : H.Subgraph // M.IsPerfectMatching} : ℝ) ≤
      (2 : ℝ) ^ (((H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) / 2 - 1) / 3) := by
  have hd : ∀ v, Nat.card (H.neighborSet v) = H.degree v := fun v => by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  have h := perfectMatchingBound V H hconn (fun v => by rw [hd]; exact hdeg v) hg
    (by obtain ⟨v, hv⟩ := hmin; exact ⟨v, by rw [hd]; exact hv⟩) hK2 hC6 hJ
  have he : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rwa [pmCount_eq_card_isPerfectMatching, he] at h

end Eppstein
