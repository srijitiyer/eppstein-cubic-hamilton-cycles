import EppsteinTotalFinal
import EppsteinMain

/-!
# Theorem C and the small maxima, unconditionally (Milestones 5 and 6)

Milestone 6's results from Consequence B′ (`EppsteinTotalFinal`) applied to Milestone 5's
`consequenceB'` (`EppsteinTheoremB`):

* `totalCountBound : TotalCountBound` (paper Theorem 3, `proof.md` Theorem C);
* `smallMaxima : SmallMaxima` (`E(4), …, E(14) = 3, 6, 6, 12, 16, 24`);
* `totalCountCorollary : TotalCountCorollary` (paper Corollary 2);
* `theoremC : TheoremC` (the bound clause of `TotalCountBound`).

The axioms are those of `consequenceB'` (its closure checks use `native_decide`); everything
proved in Milestone 6 itself uses only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Eppstein

/-- **Theorem C** (paper Theorem 3): `h(G) ≤ 2^(n/3)` unless `n ∈ {4, 6, 10}`, the maxima `3, 6, 12`
at those orders, and equality for every `n ≡ 0 (mod 6)`, `n ≥ 12`. -/
theorem totalCountBound : TotalCountBound := totalCountBound_of_B' consequenceB'

/-- **The small maxima** `E(4), …, E(14) = 3, 6, 6, 12, 16, 24`. -/
theorem smallMaxima : SmallMaxima := smallMaxima_of_B' consequenceB'

/-- **Corollary 2**: `h(G) ≤ (3/2)·2^⌊n/3⌋`. -/
theorem totalCountCorollary : TotalCountCorollary := totalCountCorollary_of_B' consequenceB'

/-- The bound clause of `TotalCountBound`. -/
theorem theoremC : TheoremC := theoremC_of_B' consequenceB'

end Eppstein
