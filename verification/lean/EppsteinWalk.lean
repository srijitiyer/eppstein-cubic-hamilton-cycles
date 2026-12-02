import EppsteinDefs
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# An independent check of the statement definitions (Milestone 10)

`EppsteinDefs` defines cubic graphs, Hamilton cycles and perfect matchings directly, as edge sets
and `Nat.card`s of neighbour sets. This file proves that these definitions agree with Mathlib's own
notions, so that every main statement can be read in Mathlib's vocabulary.

* **Hamilton cycles** (`isHamCycle_iff_walk`). `IsHamCycle G C` holds iff `C` is the edge set of a
  Mathlib Hamiltonian cycle (`SimpleGraph.Walk.IsHamiltonianCycle`):
  `∃ u (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = C`.
  - No hypothesis on `n` is needed: for `n ≤ 2` both sides are false (`IsHamCycle.three_le_card`).
  - The proof of `→` uses Mathlib's theorem that a connected graph in which every vertex has
    exactly two neighbours is one cycle through all of its vertices
    (`SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`).
* **The counts.** Hence `hcCount G = walkHcCount G` and `hcThrough G e = walkHcThrough G e`:
  `h(G)` and `h(G, e)` count exactly Mathlib's Hamiltonian cycles, each cycle once (as its edge set,
  so independently of the start vertex and the direction). In set form,
  `{C | IsHamCycle G C}` is the range of `p ↦ p.edges.toFinset` over Mathlib's Hamiltonian cycles
  (`setOf_isHamCycle_eq_range`, `hcCount_eq_ncard_range`).
* **Cubic graphs**: `IsCubic G ↔ G.IsRegularOfDegree 3` is `isCubic_iff_regular` (`EppsteinBasic`).
* **Perfect matchings** (`pmCount_eq_card_isPerfectMatching`): `pmCount G` is the number of
  Mathlib perfect matchings (`SimpleGraph.Subgraph.IsPerfectMatching`).

Every theorem here uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Eppstein

open SimpleGraph

/-! ### Hamilton cycles: edge sets versus Mathlib's walks -/

section Walk

variable {V : Type*} [DecidableEq V]

/-- **`←`**: the edge set of a Mathlib Hamiltonian cycle is a Hamilton cycle in the sense of
`IsHamCycle`. -/
theorem isHamCycle_of_walk {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsHamiltonianCycle) : IsHamCycle G p.edges.toFinset := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [List.coe_toFinset, Set.mem_setOf_eq] at he
    exact p.edges_subset_edgeSet he
  · -- the neighbours of `v` along `C` are its neighbours in the cycle `p`: there are two
    intro v
    have h2 := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
    rw [← Set.Nat.card_coe_set_eq] at h2
    rw [← h2]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro w
    rw [List.mem_toFinset, Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet,
      Walk.mem_edges_toSubgraph]
  · -- every vertex is reached from `u` along an initial segment of `p`
    have hsub : ∀ e ∈ p.edges,
        e ∈ (fromEdgeSet (p.edges.toFinset : Set (Sym2 V))).edgeSet := by
      intro e he
      rw [edgeSet_fromEdgeSet]
      exact ⟨by simpa using he, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
    rw [connected_iff_exists_forall_reachable]
    refine ⟨u, fun w => ?_⟩
    exact ⟨(p.takeUntil w (hp.mem_support w)).transfer _
      (fun e he => hsub e (p.edges_takeUntil_subset _ he))⟩

variable [Fintype V]

/-- **`→`**: a Hamilton cycle in the sense of `IsHamCycle` is the edge set of a Mathlib
Hamiltonian cycle. The spanning subgraph `fromEdgeSet C` is connected and every vertex has exactly
two neighbours in it, so it is a single cycle through all vertices. -/
theorem exists_walk_of_isHamCycle {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : IsHamCycle G C) :
    ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = C := by
  classical
  obtain ⟨hsub, hdeg, hconn⟩ := hC
  set H := fromEdgeSet (C : Set (Sym2 V)) with hH
  have hnd : ∀ {a b : V}, s(a, b) ∈ C → a ≠ b := by
    intro a b h hab
    subst hab
    exact G.not_isDiag_of_mem_edgeSet (hsub h) (Sym2.mk_isDiag_iff.2 rfl)
  have hadj : ∀ a b : V, H.Adj a b ↔ s(a, b) ∈ C := by
    intro a b
    rw [hH, fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, hnd h⟩⟩
  -- every vertex has exactly two neighbours in `H`
  have hncard : ∀ v, (H.neighborSet v).ncard = 2 := by
    intro v
    rw [← Set.Nat.card_coe_set_eq, ← hdeg v]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro w
    rw [mem_neighborSet, hadj]
  have hcyc : H.IsCycles := fun v _ => hncard v
  obtain ⟨v⟩ := hconn.nonempty
  have hne : (H.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hncard v]; norm_num)
  -- a cycle `p` of `H` through every vertex of the (unique) component
  obtain ⟨p, hpc, hpv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) rfl hne
  have hall : ∀ w, w ∈ p.support := by
    intro w
    rw [← Walk.mem_verts_toSubgraph, hpv, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.eq.2 (hconn.preconnected w v)
  have hcount : ∀ a, p.support.tail.count a = 1 := by
    intro a
    have hmem : a ∈ p.support.tail := by
      rcases (Walk.mem_support_iff p).1 (hall a) with h | h
      · subst h; exact Walk.end_mem_tail_support hpc.not_nil
      · exact h
    exact List.count_eq_one_of_mem hpc.support_nodup hmem
  have htr : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    have := p.edges_subset_edgeSet he
    rw [hH, edgeSet_fromEdgeSet] at this
    exact hsub this.1
  refine ⟨v, p.transfer G htr, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    refine ⟨hpc.transfer htr, fun a => ?_⟩
    rw [Walk.support_transfer]
    exact hcount a
  · -- the cycle uses every edge of `C`: both neighbours of each vertex are its cycle neighbours
    ext e
    rw [Walk.edges_transfer, List.mem_toFinset]
    constructor
    · intro he
      have := p.edges_subset_edgeSet he
      rw [hH, edgeSet_fromEdgeSet] at this
      exact this.1
    · intro he
      induction e using Sym2.ind with
      | h a b =>
      have hab : H.Adj a b := (hadj a b).2 he
      have ha : a ∈ p.toSubgraph.verts := (Walk.mem_verts_toSubgraph p).2 (hall a)
      have := (hpc.adj_toSubgraph_iff_of_isCycles hcyc ha b).2 hab
      rw [← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph] at this
      exact this

/-- **`IsHamCycle` is Mathlib's notion of a Hamiltonian cycle**: `C` is a Hamilton cycle of `G`
iff it is the edge set of a walk `p` with `p.IsHamiltonianCycle`. -/
theorem isHamCycle_iff_walk (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    IsHamCycle G C ↔
      ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = C := by
  constructor
  · exact exists_walk_of_isHamCycle
  · rintro ⟨u, p, hp, rfl⟩
    exact isHamCycle_of_walk hp

/-- A Hamilton cycle needs at least three vertices (so `IsHamCycle` needs no hypothesis on `n`). -/
theorem IsHamCycle.three_le_card {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : IsHamCycle G C) : 3 ≤ Fintype.card V := by
  obtain ⟨u, p, hp, -⟩ := exists_walk_of_isHamCycle hC
  rw [← hp.length_eq]
  exact hp.isCycle.three_le_length

/-- The number of Hamiltonian cycles of `G` in Mathlib's sense
(`SimpleGraph.Walk.IsHamiltonianCycle`), each counted once, as its edge set. -/
noncomputable def walkHcCount (G : SimpleGraph V) : ℕ :=
  Nat.card {C : Finset (Sym2 V) //
    ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = C}

/-- The number of Hamiltonian cycles of `G` in Mathlib's sense that contain the edge `e`, each
counted once, as its edge set. -/
noncomputable def walkHcThrough (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Nat.card {C : Finset (Sym2 V) //
    ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = C ∧ e ∈ p.edges}

/-- **`h(G)` counts Mathlib's Hamiltonian cycles.** -/
theorem hcCount_eq_walkHcCount (G : SimpleGraph V) : hcCount G = walkHcCount G :=
  Nat.card_congr (Equiv.subtypeEquivRight fun C => isHamCycle_iff_walk G C)

/-- **`h(G, e)` counts Mathlib's Hamiltonian cycles through `e`.** -/
theorem hcThrough_eq_walkHcThrough (G : SimpleGraph V) (e : Sym2 V) :
    hcThrough G e = walkHcThrough G e := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun C => ?_)
  rw [isHamCycle_iff_walk]
  constructor
  · rintro ⟨⟨u, p, hp, rfl⟩, he⟩
    exact ⟨u, p, hp, rfl, List.mem_toFinset.1 he⟩
  · rintro ⟨u, p, hp, rfl, he⟩
    exact ⟨⟨u, p, hp, rfl⟩, List.mem_toFinset.2 he⟩

/-- The Hamilton cycles of `G` are exactly the edge sets of Mathlib's Hamiltonian cycles. -/
theorem setOf_isHamCycle_eq_range (G : SimpleGraph V) :
    {C : Finset (Sym2 V) | IsHamCycle G C} =
      Set.range fun x : (Σ u : V, {p : G.Walk u u // p.IsHamiltonianCycle}) =>
        x.2.1.edges.toFinset := by
  ext C
  rw [Set.mem_setOf_eq, isHamCycle_iff_walk, Set.mem_range]
  constructor
  · rintro ⟨u, p, hp, rfl⟩
    exact ⟨⟨u, p, hp⟩, rfl⟩
  · rintro ⟨⟨u, p, hp⟩, rfl⟩
    exact ⟨u, p, hp, rfl⟩

/-- `h(G)` is the number of distinct edge sets of Mathlib's Hamiltonian cycles. -/
theorem hcCount_eq_ncard_range (G : SimpleGraph V) :
    hcCount G = (Set.range fun x : (Σ u : V, {p : G.Walk u u // p.IsHamiltonianCycle}) =>
      x.2.1.edges.toFinset).ncard := by
  rw [← setOf_isHamCycle_eq_range, ← Set.Nat.card_coe_set_eq]
  rfl

end Walk

/-! ### Perfect matchings: edge sets versus Mathlib's subgraphs -/

section PM

variable {V : Type*}

/-- The spanning subgraph of `G` with edge set `M`. -/
def pmSubgraph (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : (M : Set (Sym2 V)) ⊆ G.edgeSet) : G.Subgraph where
  verts := Set.univ
  Adj a b := s(a, b) ∈ M
  adj_sub h := hM h
  edge_vert _ := Set.mem_univ _
  symm a b h := by
    show s(b, a) ∈ M
    rwa [Sym2.eq_swap]

/-- `M` is a perfect matching in the sense of `IsPerfectMatchingSet` iff the spanning subgraph
with edge set `M` is a Mathlib perfect matching. -/
theorem isPerfectMatchingSet_iff_subgraph {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : (M : Set (Sym2 V)) ⊆ G.edgeSet) :
    IsPerfectMatchingSet G M ↔ (pmSubgraph G M hM).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  unfold IsPerfectMatchingSet
  simp only [hM, true_and]
  refine forall_congr' fun v => ?_
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, ⟨⟨w, hw⟩⟩⟩
    exact ⟨w, hw, fun y hy => congrArg Subtype.val
      (Subsingleton.elim (⟨y, hy⟩ : {u : V // s(v, u) ∈ M}) ⟨w, hw⟩)⟩
  · rintro ⟨w, hw, huniq⟩
    exact ⟨⟨fun a b => Subtype.ext ((huniq a.1 a.2).trans (huniq b.1 b.2).symm)⟩, ⟨⟨w, hw⟩⟩⟩

variable [Fintype V]

/-- **`pm(G)` counts Mathlib's perfect matchings**: the map `M ↦ M.edgeSet` is a bijection from
the perfect matchings `M : G.Subgraph` onto the edge sets counted by `pmCount`. -/
theorem pmCount_eq_card_isPerfectMatching (G : SimpleGraph V) :
    pmCount G = Nat.card {M : G.Subgraph // M.IsPerfectMatching} := by
  classical
  unfold pmCount
  apply Nat.card_congr
  refine
    { toFun := fun M => ⟨pmSubgraph G M.1 M.2.1, (isPerfectMatchingSet_iff_subgraph M.2.1).1 M.2⟩
      invFun := fun M => ⟨M.1.edgeSet.toFinset, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hsub : ((M.1.edgeSet.toFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [Set.coe_toFinset]; exact M.1.edgeSet_subset
    rw [isPerfectMatchingSet_iff_subgraph hsub]
    have : pmSubgraph G M.1.edgeSet.toFinset hsub = M.1 := by
      ext a b
      · simpa [pmSubgraph] using (M.2.2 a)
      · simp [pmSubgraph]
    rw [this]; exact M.2
  · intro M
    apply Subtype.ext
    ext e
    induction e using Sym2.ind with
    | h a b => simp [pmSubgraph]
  · intro M
    apply Subtype.ext
    ext a b
    · simpa [pmSubgraph] using (M.2.2 a)
    · simp [pmSubgraph]

end PM

end Eppstein
