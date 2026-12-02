import EppsteinMFinal
import EppsteinTheoremB

/-!
# Eppstein's conjecture (Milestones 3 and 5)

**`eppsteinConjecture : EppsteinConjecture`** (paper Theorem 1): every edge of a simple cubic
graph on `n` vertices lies in at most `2^⌊n/3⌋` Hamilton cycles.

It is Milestone 3's `eppsteinConjecture_of_B'` (Theorem M, the multigraph induction, from
Consequence B′; `EppsteinMFinal`) applied to Milestone 5's `consequenceB'` (from Theorem B and its
closure checks; `EppsteinTheoremB`). No hypotheses remain.
-/

namespace Eppstein

/-- **Eppstein's conjecture** (paper Theorem 1). -/
theorem eppsteinConjecture : EppsteinConjecture :=
  eppsteinConjecture_of_B' consequenceB'

/-- **Theorem M** (cubic multigraphs with digons, `h(G, e) ≤ 2^⌊N/3⌋`), unconditionally. -/
theorem theoremM : TheoremM :=
  theoremM_of_B' consequenceB'

end Eppstein
