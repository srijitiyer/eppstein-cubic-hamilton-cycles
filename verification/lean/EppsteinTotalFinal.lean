import EppsteinNecklace

/-!
# `TotalCountBound` and `SmallMaxima` from Consequence B′ (Milestone 6)

* `totalCountBound_of_B' : ConsequenceB' → TotalCountBound` (paper Theorem 3, `proof.md` Theorem C):
  * the bound `h³ ≤ 2^n` for `n ∉ {4, 6, 10}` is `theoremC_of_B'` (`EppsteinTotal`);
  * the maxima `3, 6, 12` at `n = 4, 6, 10`: Corollary 2 for the upper bound, `K₄`, `K₃,₃` and the
    10-vertex graph for attainment (`EppsteinSmallMaxGraphs`);
  * equality `h³ = 2^n` for `6 ∣ n`, `n ≥ 12`: necklaces of `K₃,₃ - e` (`necklace_tight`; this
    clause is unconditional).
* `smallMaxima_of_B' : ConsequenceB' → SmallMaxima` (`E(4), …, E(14) = 3, 6, 6, 12, 16, 24`):
  Corollary 2 gives the upper bounds except at `n = 12`, where Theorem C gives `h³ ≤ 2^12`, so
  `h ≤ 16`; attainment by `K₄`, `K₃,₃`, the cube, the 10-vertex graph, the necklace of two
  `K₃,₃ - e`, and the Heawood graph. No enumeration of cubic graphs is used.
* For Milestone 9: `exactMaximum_of_le` reduces `ExactMaximum` to its upper bound (the attainment is
  the necklace family `necklace_exists`, unconditional).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

/-- **Corollary 2 from Consequence B′.** -/
theorem totalCountCorollary_of_B' (hB : ConsequenceB') : TotalCountCorollary :=
  totalCountCorollary_of_eppsteinConjecture (eppsteinConjecture_of_B' hB)

/-- An upper bound for all cubic graphs on `n` vertices and a graph attaining it give `IsMaxHC`. -/
theorem isMaxHC_of {n m : ℕ}
    (hup : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G → Fintype.card V = n →
      hcCount G ≤ m)
    {G : SimpleGraph (Fin n)} (hG : IsCubic G) (hlow : m ≤ hcCount G) : IsMaxHC n m :=
  ⟨hup, G, hG, le_antisymm (hup (Fin n) G hG (Fintype.card_fin n)) hlow⟩

/-- Upper bounds from Corollary 2: `2h ≤ 3·2^⌊n/3⌋`. -/
theorem le_of_corollary (hC : TotalCountCorollary) {n m : ℕ} (hm : 3 * 2 ^ (n / 3) < 2 * (m + 1)) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G → Fintype.card V = n →
      hcCount G ≤ m := by
  intro V _ G hG hn
  have := hC V G hG
  rw [hn] at this
  omega

/-- The upper bound at `n = 12` from Theorem C: `h³ ≤ 2^12` gives `h ≤ 16`. -/
theorem le_sixteen_of_theoremC (hC : TheoremC) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G → Fintype.card V = 12 →
      hcCount G ≤ 16 := by
  intro V _ G hG hn
  have h := hC V G hG (by omega) (by omega) (by omega)
  rw [hn] at h
  by_contra hlt
  push_neg at hlt
  have := cube_le_of_le (show 17 ≤ hcCount G by omega)
  norm_num at h this
  omega

/-- **`TotalCountBound` from Consequence B′** (paper Theorem 3). -/
theorem totalCountBound_of_B' (hB : ConsequenceB') : TotalCountBound := by
  have hC := totalCountCorollary_of_B' hB
  refine ⟨theoremC_of_B' hB, ?_, ?_, ?_, fun n hn h6 => necklace_tight hn h6⟩
  · exact isMaxHC_of (le_of_corollary hC (by norm_num)) K4_cubic K4_three_le
  · exact isMaxHC_of (le_of_corollary hC (by norm_num)) K33_cubic K33_six_le
  · exact isMaxHC_of (le_of_corollary hC (by norm_num)) graph10_cubic graph10_twelve_le

/-- **`SmallMaxima` from Consequence B′**: `E(4), …, E(14) = 3, 6, 6, 12, 16, 24`. -/
theorem smallMaxima_of_B' (hB : ConsequenceB') : SmallMaxima := by
  have hC := totalCountCorollary_of_B' hB
  obtain ⟨G12, hG12, hc12⟩ := necklace_exists (n := 12) (by norm_num) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isMaxHC_of (le_of_corollary hC (by norm_num)) K4_cubic K4_three_le
  · exact isMaxHC_of (le_of_corollary hC (by norm_num)) K33_cubic K33_six_le
  · exact isMaxHC_of (le_of_corollary hC (by norm_num)) cube_cubic cube_six_le
  · exact isMaxHC_of (le_of_corollary hC (by norm_num)) graph10_cubic graph10_twelve_le
  · exact isMaxHC_of (le_sixteen_of_theoremC (theoremC_of_B' hB)) hG12 (by rw [hc12]; norm_num)
  · exact isMaxHC_of (le_of_corollary hC (by norm_num)) heawood_cubic heawood_twentyfour_le

/-- Aliases with the names of PLAN.md. -/
theorem «totalCountBound_of_B′» (hB : ConsequenceB') : TotalCountBound := totalCountBound_of_B' hB

theorem «smallMaxima_of_B′» (hB : ConsequenceB') : SmallMaxima := smallMaxima_of_B' hB

theorem «theoremC_of_B′» (hB : ConsequenceB') : TheoremC := theoremC_of_B' hB

/-! ### For Milestone 9 -/

/-- **The necklace lower bound** in the shape of `IsMaxHC`: for every even `n ≥ 8` some cubic graph
on `Fin n` has exactly `2^⌊n/3⌋` Hamilton cycles (unconditional). -/
theorem necklace_attains {n : ℕ} (hn : 8 ≤ n) (he : Even n) :
    ∃ G : SimpleGraph (Fin n), IsCubic G ∧ hcCount G = 2 ^ (n / 3) :=
  necklace_exists hn he

/-- **`ExactMaximum` from its upper bound**: the attainment half is the necklace family. -/
theorem exactMaximum_of_le
    (h : ∀ n, 16 ≤ n → Even n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G →
      Fintype.card V = n → hcCount G ≤ 2 ^ (n / 3)) : ExactMaximum := by
  intro n hn he
  obtain ⟨G, hG, hc⟩ := necklace_exists (by omega) he
  exact ⟨h n hn he, G, hG, hc⟩

/-- `IsMaxHC n (2^⌊n/3⌋)` for an even `n ≥ 8` from the upper bound at `n`. -/
theorem isMaxHC_necklace {n : ℕ} (hn : 8 ≤ n) (he : Even n)
    (hup : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G → Fintype.card V = n →
      hcCount G ≤ 2 ^ (n / 3)) : IsMaxHC n (2 ^ (n / 3)) := by
  obtain ⟨G, hG, hc⟩ := necklace_exists hn he
  exact ⟨hup, G, hG, hc⟩

end Eppstein
