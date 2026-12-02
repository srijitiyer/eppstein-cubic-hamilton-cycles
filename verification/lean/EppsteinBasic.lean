import EppsteinDefs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Basic identities at the level of the statements (Milestone 1)

For a simple graph `G` on a finite type with decidable adjacency:

* **Decidable forms.** `IsHamCycleD` and `IsPerfectMatchingD` are the same notions with finset
  degree counts and Mathlib's decidable connectivity; `isHamCycle_iff_D` and
  `hcThrough_eq_filter`, `hcCount_eq_filter` turn the counts into filters of `G.edgeFinset.powerset`
  that `decide`/`native_decide` can evaluate on small graphs.
* **Cubic.** `isCubic_iff_regular`: `IsCubic G ↔ G.IsRegularOfDegree 3`, and `two_mul_card_edges`:
  a cubic graph has `3n/2` edges.
* **A Hamilton cycle has `n` edges** (`IsHamCycle.card_eq`).
* **Double counting** (`sum_hcThrough`): `∑_e h(G, e) = n · h(G)`.
* **Corollary 2 from Theorem 1** (`totalCountCorollary_of_eppsteinConjecture`).
* **Complements** (`hcThrough_le_pmCount_deleteEdges`): in a cubic graph the complement of a
  Hamilton cycle through `e` is a perfect matching of `G - e`, so `h(G, e) ≤ pm(G - e)`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjacency in the spanning subgraph with edge set `C` is decidable. -/
instance decRelFromFinset (C : Finset (Sym2 V)) :
    DecidableRel (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Adj := fun a b =>
  decidable_of_iff (s(a, b) ∈ C ∧ a ≠ b) (by simp [SimpleGraph.fromEdgeSet_adj])

/-- Adjacency in `G - e` is decidable. -/
instance decRelDeleteEdge (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    DecidableRel (G.deleteEdges {e}).Adj := fun a b =>
  decidable_of_iff (G.Adj a b ∧ s(a, b) ≠ e) (by simp [SimpleGraph.deleteEdges_adj])

/-- The number of `C`-neighbours of `v`, as a finset count. -/
theorem natCard_nbr (C : Finset (Sym2 V)) (v : V) :
    Nat.card {u : V // s(v, u) ∈ C} = (univ.filter fun u => s(v, u) ∈ C).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The degree of `v` in `(V, C)`, when `C` has no loops. -/
theorem degree_fromFinset {C : Finset (Sym2 V)} (hC : ∀ p ∈ C, ¬ p.IsDiag) (v : V) :
    (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).degree v =
      (univ.filter fun u => s(v, u) ∈ C).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj, Set.mem_def,
    Finset.mem_coe, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun hvu => ?_⟩
    subst hvu
    exact hC _ h (Sym2.mk_isDiag_iff.2 rfl)

/-- The edge finset of `(V, C)`, when `C` has no loops. -/
theorem edgeFinset_fromFinset {C : Finset (Sym2 V)} (hC : ∀ p ∈ C, ¬ p.IsDiag) :
    (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).edgeFinset = C := by
  ext p
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff,
    Finset.mem_coe, Set.mem_setOf_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, hC p h⟩⟩

/-- **Handshake for edge sets**: `∑_v #{u : s(v,u) ∈ C} = 2·|C|` when `C` has no loops. -/
theorem sum_nbr_card {C : Finset (Sym2 V)} (hC : ∀ p ∈ C, ¬ p.IsDiag) :
    ∑ v, (univ.filter fun u => s(v, u) ∈ C).card = 2 * C.card := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges
    (SimpleGraph.fromEdgeSet (C : Set (Sym2 V)))
  have key : ∀ inst : Fintype (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).edgeSet,
      @SimpleGraph.edgeFinset _ _ inst = C := by
    intro inst
    ext p
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff,
      Finset.mem_coe, Set.mem_setOf_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hC p h⟩⟩
  rw [key] at h
  rw [← h]
  exact Finset.sum_congr rfl fun v _ => (degree_fromFinset hC v).symm

section Graph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Decidable forms -/

/-- Decidable form of `IsHamCycle`. -/
def IsHamCycleD (C : Finset (Sym2 V)) : Prop :=
  C ⊆ G.edgeFinset ∧ (∀ v : V, (univ.filter fun u => s(v, u) ∈ C).card = 2) ∧
    (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Connected

instance : DecidablePred (IsHamCycleD G) := fun C => by
  unfold IsHamCycleD; infer_instance

/-- Decidable form of `IsPerfectMatchingSet`. -/
def IsPerfectMatchingD (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ v : V, (univ.filter fun u => s(v, u) ∈ M).card = 1

instance : DecidablePred (IsPerfectMatchingD G) := fun M => by
  unfold IsPerfectMatchingD; infer_instance

variable {G}

theorem isHamCycle_iff_D {C : Finset (Sym2 V)} : IsHamCycle G C ↔ IsHamCycleD G C := by
  unfold IsHamCycle IsHamCycleD
  rw [← SimpleGraph.coe_edgeFinset, Finset.coe_subset]
  simp only [natCard_nbr]

theorem isPerfectMatchingSet_iff_D {M : Finset (Sym2 V)} :
    IsPerfectMatchingSet G M ↔ IsPerfectMatchingD G M := by
  unfold IsPerfectMatchingSet IsPerfectMatchingD
  rw [← SimpleGraph.coe_edgeFinset, Finset.coe_subset]
  simp only [natCard_nbr]

theorem IsHamCycle.subset {C : Finset (Sym2 V)} (h : IsHamCycle G C) : C ⊆ G.edgeFinset :=
  (isHamCycle_iff_D.1 h).1

theorem IsHamCycle.not_isDiag {C : Finset (Sym2 V)} (h : IsHamCycle G C) {p : Sym2 V}
    (hp : p ∈ C) : ¬ p.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (h.1 hp)

/-- `h(G, e)` as a filter of the subsets of the edge set. -/
theorem hcThrough_eq_filter (e : Sym2 V) :
    hcThrough G e = (G.edgeFinset.powerset.filter fun C => IsHamCycleD G C ∧ e ∈ C).card := by
  classical
  rw [hcThrough_eq_card]
  congr 1
  ext C
  simp only [mem_hamCyclesThrough, mem_filter, mem_powerset, ← isHamCycle_iff_D]
  exact ⟨fun h => ⟨h.1.subset, h⟩, fun h => h.2⟩

/-- `h(G)` as a filter of the subsets of the edge set. -/
theorem hcCount_eq_filter : hcCount G = (G.edgeFinset.powerset.filter (IsHamCycleD G)).card := by
  classical
  rw [hcCount_eq_card]
  congr 1
  ext C
  simp only [mem_hamCycles, mem_filter, mem_powerset, ← isHamCycle_iff_D]
  exact ⟨fun h => ⟨h.subset, h⟩, fun h => h.2⟩

/-- `pm(G)` as a filter of the subsets of the edge set. -/
theorem pmCount_eq_filter :
    pmCount G = (G.edgeFinset.powerset.filter (IsPerfectMatchingD G)).card := by
  classical
  rw [pmCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext M
  simp only [mem_filter, mem_univ, true_and, mem_powerset, ← isPerfectMatchingSet_iff_D]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have := (isPerfectMatchingSet_iff_D.1 h).1
  exact this

/-! ### Cubic graphs -/

theorem natCard_neighborSet (v : V) : Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

theorem isCubic_iff_regular : IsCubic G ↔ G.IsRegularOfDegree 3 := by
  simp only [IsCubic, natCard_neighborSet, SimpleGraph.IsRegularOfDegree]

/-- A cubic graph on `n` vertices has `3n/2` edges. -/
theorem two_mul_card_edges (hG : IsCubic G) : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have h3 : ∀ v, G.degree v = 3 := fun v => (natCard_neighborSet v).symm.trans (hG v)
  simp only [h3, sum_const, card_univ, smul_eq_mul]
  ring

/-! ### Hamilton cycles have `n` edges; double counting -/

/-- **A Hamilton cycle has `n` edges.** -/
theorem IsHamCycle.card_eq {C : Finset (Sym2 V)} (h : IsHamCycle G C) :
    C.card = Fintype.card V := by
  have hs := sum_nbr_card (C := C) fun p hp => h.not_isDiag hp
  have h2 : ∀ v : V, (univ.filter fun u => s(v, u) ∈ C).card = 2 := (isHamCycle_iff_D.1 h).2.1
  simp only [h2, sum_const, card_univ, smul_eq_mul] at hs
  omega

theorem hamCyclesThrough_eq_filter (e : Sym2 V) :
    hamCyclesThrough G e = (hamCycles G).filter (e ∈ ·) := by
  ext C
  simp [mem_hamCyclesThrough, mem_hamCycles]

/-- **Double counting**: `∑_e h(G, e) = n · h(G)`. -/
theorem sum_hcThrough :
    ∑ e ∈ G.edgeFinset, hcThrough G e = Fintype.card V * hcCount G := by
  classical
  simp only [hcThrough_eq_card, hamCyclesThrough_eq_filter, card_filter]
  rw [Finset.sum_comm, hcCount_eq_card, Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hHC := mem_hamCycles.1 hC
  rw [← hHC.card_eq, ← Finset.card_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hHC.subset]

/-- A graph with no vertices has no Hamilton cycle. -/
theorem hcCount_eq_zero_of_card_eq_zero (h0 : Fintype.card V = 0) : hcCount G = 0 := by
  rw [hcCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
  intro C hC
  have hc := (mem_hamCycles.1 hC).2.2
  haveI := hc.nonempty
  exact Fintype.card_ne_zero h0

/-! ### Complements of Hamilton cycles -/

/-- **`h(G, e) ≤ pm(G - e)`**: in a cubic graph the complement of a Hamilton cycle through `e` is a
perfect matching of `G - e`, and the complement map is injective. -/
theorem hcThrough_le_pmCount_deleteEdges (hG : IsCubic G) (e : Sym2 V) :
    hcThrough G e ≤ pmCount (G.deleteEdges {e}) := by
  classical
  rw [hcThrough, pmCount]
  let f : {C : Finset (Sym2 V) // IsHamCycle G C ∧ e ∈ C} →
      {M : Finset (Sym2 V) // IsPerfectMatchingSet (G.deleteEdges {e}) M} := fun C =>
    ⟨G.edgeFinset \ C.1, by
      obtain ⟨C, hC, heC⟩ := C
      refine ⟨fun p hp => ?_, fun v => ?_⟩
      · rw [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe, SimpleGraph.mem_edgeFinset] at hp
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_diff, Set.mem_singleton_iff]
        exact ⟨hp.1, fun hpe => hp.2 (hpe ▸ heC)⟩
      · rw [natCard_nbr]
        have hsub : (univ.filter fun u => s(v, u) ∈ C) ⊆ univ.filter (G.Adj v) := by
          intro u hu
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          exact hC.1 hu
        have heq : (univ.filter fun u => s(v, u) ∈ G.edgeFinset \ C) =
            univ.filter (G.Adj v) \ univ.filter fun u => s(v, u) ∈ C := by
          ext u
          simp [SimpleGraph.mem_edgeFinset]
        rw [heq, Finset.card_sdiff hsub, (isHamCycle_iff_D.1 hC).2.1 v]
        have h3 : (univ.filter (G.Adj v)).card = 3 := by
          rw [← hG v, natCard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext u
          simp
        omega⟩
  refine Nat.card_le_card_of_injective f fun C₁ C₂ h => ?_
  have h' : G.edgeFinset \ C₁.1 = G.edgeFinset \ C₂.1 := congrArg Subtype.val h
  apply Subtype.ext
  rw [← Finset.sdiff_sdiff_eq_self C₁.2.1.subset, ← Finset.sdiff_sdiff_eq_self C₂.2.1.subset, h']

end Graph

/-! ### Corollary 2 from Theorem 1 -/

/-- **Corollary 2 follows from Theorem 1** by double counting: `n · h(G) = ∑_e h(G, e) ≤
(3n/2) · 2^⌊n/3⌋`. -/
theorem totalCountCorollary_of_eppsteinConjecture (hE : EppsteinConjecture) :
    TotalCountCorollary := by
  intro V _ G hG
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · rw [hcCount_eq_zero_of_card_eq_zero (G := G) h0]
    simp
  · have hsum := sum_hcThrough (G := G)
    have hle : ∑ e ∈ G.edgeFinset, hcThrough G e ≤
        ∑ _e ∈ G.edgeFinset, 2 ^ (Fintype.card V / 3) :=
      Finset.sum_le_sum fun e he => hE V G hG e (SimpleGraph.mem_edgeFinset.1 he)
    rw [hsum, sum_const, smul_eq_mul] at hle
    have hE2 := two_mul_card_edges (G := G) hG
    have key : Fintype.card V * (2 * hcCount G) ≤
        Fintype.card V * (3 * 2 ^ (Fintype.card V / 3)) := by
      calc Fintype.card V * (2 * hcCount G) = 2 * (Fintype.card V * hcCount G) := by ring
        _ ≤ 2 * (G.edgeFinset.card * 2 ^ (Fintype.card V / 3)) := by omega
        _ = (2 * G.edgeFinset.card) * 2 ^ (Fintype.card V / 3) := by ring
        _ = Fintype.card V * (3 * 2 ^ (Fintype.card V / 3)) := by rw [hE2]; ring
    exact Nat.le_of_mul_le_mul_left key hpos

end Eppstein
