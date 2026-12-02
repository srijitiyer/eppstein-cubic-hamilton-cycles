import EppsteinSquare3

/-!
# Theorem M from Consequence B′ (Milestone 3, complete)

`proof.md` Part B as one induction step (`mstep_of_B'`), for every cubic multigraph `G = (w, S)` and
every edge `e`, given the induction hypothesis below `|S|`:

1. **Step 1** (`step1`): `G` has a digon.
2. Otherwise `G` is simple. **Step 0**: some nonempty proper vertex set is left by at most one edge,
   and `h(G, e) = 0`.
3. **Step 2** (`step2`): some vertex set is left by exactly two edges.
4. Otherwise `G` is 3-edge-connected (`EC3`). **Step 3** (`step3`): `G` has a triangle.
5. Otherwise `G` is triangle-free. **Step 5** (`step5`): some 4-cycle avoids `e`.
6. Otherwise every 4-cycle passes through `e`: **Step 4** (`step4`), the only use of Theorem B,
   through the hypothesis `ConsequenceB'`.

`theoremM_of_B'` is Theorem M and `eppsteinConjecture_of_B'` is Eppstein's conjecture
(`EppsteinConjecture`, paper Theorem 1), each from Consequence B′ alone. The names `«theoremM_of_B′»`
and `«eppsteinConjecture_of_B′»` (with the prime of PLAN.md) are aliases.

No computation enters: the six small graphs of the case analysis are handled by kernel `decide` on
Boolean patterns (`EppsteinSmallM`), so `#print axioms` gives `propext`, `Classical.choice`,
`Quot.sound` only.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

/-- **The induction step of Theorem M, with Consequence B′ as the only hypothesis.** -/
theorem mstep_of_B' (hB : ConsequenceB') : MStep := by
  intro V _ w S hG e he IH
  -- Step 1: a digon
  by_cases hD : ∃ u v, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ w s(u, v) = 2
  · obtain ⟨u, v, hu, hv, huv, h2⟩ := hD
    exact step1 hG IH hu hv huv h2 he
  have hs : IsSimpleMG w S := by
    intro p hp
    induction p using Sym2.ind with
    | h x y =>
      obtain ⟨hx, hy, h0, hxy⟩ := mk_mem_edges.1 hp
      have := hG.2 _ hp
      by_contra h1
      exact hD ⟨x, y, hx, hy, hxy, by omega⟩
  -- Step 0: a bridge, or `G` disconnected
  by_cases h1 : ∃ K ⊆ S, ∃ a ∈ K, ∃ b ∈ S, b ∉ K ∧ (cross K (edges w S)).card ≤ 1
  · obtain ⟨K, hK, a, ha, b, hb, hbK, hc⟩ := h1
    rw [hcW_eq_zero_of_cross_le_one hK ha hb hbK hc e]
    exact Nat.zero_le _
  have hnc : NoCut1 w S := by
    intro K hK a ha b hb hbK
    by_contra hlt
    exact h1 ⟨K, hK, a, ha, b, hb, hbK, by omega⟩
  -- Step 2: a 2-edge-cut
  by_cases h2 : ∃ K ⊆ S, ∃ a ∈ K, ∃ b ∈ S, b ∉ K ∧ (cross K (edges w S)).card ≤ 2
  · obtain ⟨K, hK, a, ha, b, hb, hbK, hc⟩ := h2
    have := hnc K hK a ha b hb hbK
    exact step2 hG hs hnc IH hK (by omega) he
  have hec : EC3 w S := by
    intro K hK a ha b hb hbK
    by_contra hlt
    exact h2 ⟨K, hK, a, ha, b, hb, hbK, by omega⟩
  -- Step 3: a triangle
  by_cases h3 : ∃ a b c, s(a, b) ∈ edges w S ∧ s(b, c) ∈ edges w S ∧ s(a, c) ∈ edges w S
  · obtain ⟨a, b, c, hab, hbc, hac⟩ := h3
    exact step3 hG hs hec IH hab hbc hac he
  have hT : TriFree w S := fun a b c hab hbc hca => h3 ⟨a, b, c, hab, hbc, edge_swap hca⟩
  -- Step 5: a 4-cycle avoiding `e`
  by_cases h5 : ∃ a b c d, a ≠ c ∧ b ≠ d ∧ s(a, b) ∈ edges w S ∧ s(b, c) ∈ edges w S ∧
      s(c, d) ∈ edges w S ∧ s(d, a) ∈ edges w S ∧ OffQ a b c d e
  · obtain ⟨a, b, c, d, hac, hbd, eab, ebc, ecd, eda, heQ⟩ := h5
    exact step5 hG hs hec hT IH hac hbd eab ebc ecd eda he heQ
  -- Step 4: every 4-cycle passes through `e`
  refine step4 hB hG hs hec hT he fun a b c d hac hbd eab ebc ecd eda => ?_
  by_contra hne
  push_neg at hne
  exact h5 ⟨a, b, c, d, hac, hbd, eab, ebc, ecd, eda, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2⟩

/-- **Theorem M from Consequence B′**: for every cubic multigraph and every edge `e`,
`h(G, e) ≤ 2^⌊N/3⌋`. -/
theorem theoremM_of_B' (hB : ConsequenceB') : TheoremM :=
  theoremM_of_step (mstep_of_B' hB)

/-- **Eppstein's conjecture from Consequence B′** (paper Theorem 1). -/
theorem eppsteinConjecture_of_B' (hB : ConsequenceB') : EppsteinConjecture :=
  eppsteinConjecture_of_theoremM (theoremM_of_B' hB)

/-- The case analysis of `EppsteinTheoremM` follows as well (every step is `direct`). -/
theorem mCaseAnalysis_of_B' (hB : ConsequenceB') : MCaseAnalysis :=
  fun V _ w S hS e he => MReduce.direct (theoremM_of_B' hB V w S hS e he)

/-- Alias with the name of PLAN.md. -/
theorem «theoremM_of_B′» (hB : ConsequenceB') : TheoremM := theoremM_of_B' hB

/-- Alias with the name of PLAN.md. -/
theorem «eppsteinConjecture_of_B′» (hB : ConsequenceB') : EppsteinConjecture :=
  eppsteinConjecture_of_B' hB

/-- The same, with Consequence B′ in its real-exponent form `pm(G - e) ≤ 2^{(n-2)/3}`. -/
theorem eppsteinConjecture_of_B'Real (hB : ConsequenceB'Real) : EppsteinConjecture :=
  eppsteinConjecture_of_B' (consequenceB'_iff_real.2 hB)

end Eppstein
