import EppsteinExact
import EppsteinExcess

/-!
# The exact maximum `E(n) = 2^⌊n/3⌋` for every `n ≥ 16`, unconditionally (Milestones 8 and 9)

`proof.md` Theorem E (paper Theorem 18): for every even `n ≥ 16` the maximum number of Hamilton
cycles in a cubic graph on `n` vertices is exactly `2^⌊n/3⌋` (`exactMaximum : ExactMaximum`).

It is Milestone 9's `exactMaximum_of_excess` (the D3 induction, the base case `n = 16`, Part E's case
split; `EppsteinExact`, `EppsteinBase16`) applied to Milestone 8's `excess_hcTot_le` (the excess
configurations of Part E, `n ∈ {20, 26, 32, 38}`; `EppsteinExcess`). No hypotheses remain.

Also: the upper bound for every simple cubic graph on `n ≥ 16` vertices (`hcCount_le_exact`), its
proof-layer form (`theoremEInt`), and the real-exponent form (`hcCount_le_exact_real`).
-/

namespace Eppstein

/-- **The excess-case bound** (Milestone 8, `excess_hcTot_le`). -/
theorem excessBound : ExcessBound :=
  fun _ _ _ _ hG hs hec hg h6 h20 hx => excess_hcTot_le hG hs hec hg h6 h20 hx

/-- **Theorem E on the proof layer**: a simple cubic multigraph on `n ≥ 16` vertices has
`h ≤ 2^⌊n/3⌋`. -/
theorem theoremEInt : TheoremEInt :=
  theoremEInt_of_excess excessBound

/-- **The exact maximum** (paper Theorem 18, `proof.md` Theorem E): for every even `n ≥ 16`, the
maximum number of Hamilton cycles of a cubic graph on `n` vertices is exactly `2^⌊n/3⌋`. -/
theorem exactMaximum : ExactMaximum :=
  exactMaximum_of_excess excessBound

/-- **The upper bound of Theorem E**: every cubic graph on `n ≥ 16` vertices has at most
`2^⌊n/3⌋` Hamilton cycles. -/
theorem hcCount_le_exact (V : Type) [Fintype V] (G : SimpleGraph V) (hG : IsCubic G)
    (hn : 16 ≤ Fintype.card V) : hcCount G ≤ 2 ^ (Fintype.card V / 3) := by
  classical
  have := theoremEInt V (wOf G) Finset.univ (isCubicMG_wOf G hG) (isSimpleMG_wOf G)
    (by rw [Finset.card_univ]; exact hn)
  rwa [hcTot_wOf, Finset.card_univ] at this

/-- The upper bound of Theorem E with the real floor: `h(G) ≤ 2^⌊n/3⌋`. -/
theorem hcCount_le_exact_real (V : Type) [Fintype V] (G : SimpleGraph V) (hG : IsCubic G)
    (hn : 16 ≤ Fintype.card V) :
    (hcCount G : ℝ) ≤ (2 : ℝ) ^ ⌊(Fintype.card V : ℝ) / 3⌋₊ := by
  have h := hcCount_le_exact V G hG hn
  have hfl : ⌊(Fintype.card V : ℝ) / 3⌋₊ = Fintype.card V / 3 := Nat.floor_div_eq_div _ _
  rw [hfl]
  exact_mod_cast h

end Eppstein
