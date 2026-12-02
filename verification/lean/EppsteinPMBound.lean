import EppsteinCut

/-!
# `h(G, e) ≤ pm(G - e)` in the proof layer (for Step 4 of Theorem M)

In a simple graph `(w, S)` in which every vertex lies on exactly three edges, the complement
`edges(G) \ C` of a Hamilton cycle `C` through `e` is a perfect matching of `G - e`, and `C` is
recovered from it. So `hcW w S e ≤ pm (delEdge w e) S` (`hcW_le_pm_del`). This is the internal form
of `hcThrough_le_pmCount_deleteEdges` (`EppsteinBasic`), used by Step 4 together with Theorem B′.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- The complement of a Hamilton cycle through `e` is a perfect matching of `G - e`. -/
theorem isPM_compl (hdeg : ∀ v ∈ S, (edgesAt (edges w S) v).card = 3) {C : Finset (Sym2 V)}
    (hC : IsHC w S C) {e : Sym2 V} (he : e ∈ C) : IsPM (delEdge w e) S (edges w S \ C) := by
  have hsub : edges w S \ C ⊆ edges (delEdge w e) S := by
    intro p hp
    obtain ⟨hpE, hpC⟩ := mem_sdiff.1 hp
    have := mem_edges.1 hpE
    refine mem_edges.2 ⟨this.1, ?_, this.2.2⟩
    have hpe : p ≠ e := fun h => hpC (h ▸ he)
    simp only [delEdge, if_neg hpe]
    exact this.2.1
  refine ⟨hsub, fun v hv => ?_⟩
  change (cnbr (edges w S \ C) S v).card = 1
  rw [card_cnbr_eq (fun p hp => edges_inside (mem_sdiff.1 hp).1)]
  have hset : edgesAt (edges w S \ C) v = edgesAt (edges w S) v \ edgesAt C v := by
    ext p
    simp only [mem_edgesAt, mem_sdiff]
    tauto
  rw [hset, card_sdiff (edgesAt_mono hC.subset v), hdeg v hv, hC.card_edgesAt hv]

/-- **`h(G, e) ≤ pm(G - e)`** for a simple graph in which every vertex lies on three edges. -/
theorem hcW_le_pm_del (hsimple : IsSimpleMG w S)
    (hdeg : ∀ v ∈ S, (edgesAt (edges w S) v).card = 3) (e : Sym2 V) :
    hcW w S e ≤ pm (delEdge w e) S := by
  classical
  have hone : ∀ C ∈ (hcSet w S).filter (e ∈ ·), ∏ p ∈ C.erase e, w p = 1 := by
    intro C hC
    have hCh := mem_hcSet.1 (mem_filter.1 hC).1
    exact prod_eq_one fun p hp => hsimple p (hCh.subset (mem_of_mem_erase hp))
  rw [hcW, sum_congr rfl hone, sum_const, smul_eq_mul, mul_one, pm, pmSet]
  refine card_le_card_of_injOn (fun C => edges w S \ C) ?_ ?_
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.1 hC
    have hpm := isPM_compl hdeg (mem_hcSet.1 h1) h2
    exact mem_filter.2 ⟨mem_powerset.2 hpm.1, hpm⟩
  · intro C₁ hC₁ C₂ hC₂ h
    have h1 := (mem_hcSet.1 (mem_filter.1 hC₁).1).subset
    have h2 := (mem_hcSet.1 (mem_filter.1 hC₂).1).subset
    simp only at h
    rw [← sdiff_sdiff_eq_self h1, ← sdiff_sdiff_eq_self h2, h]

end Eppstein
