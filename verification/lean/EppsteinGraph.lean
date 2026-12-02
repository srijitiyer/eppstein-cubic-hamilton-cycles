import EppsteinBasic

/-!
# The internal representation: multigraphs inside an ambient vertex type (Milestone 1)

The inductions of the paper delete vertices, add edges (possibly parallel ones), contract
triangles and split along cuts. As in the ABW libraries, a graph in the proofs is therefore a pair
`(w, S)` inside a fixed ambient type `V`:

* `S : Finset V` is the vertex set;
* `w : Sym2 V → ℕ` is the edge multiplicity (symmetric by construction; only pairs of distinct
  vertices of `S` count, so loops never occur).

Deleting vertices changes only `S`, adding an edge `xy` changes only `w` (`addEdge`), and contracting
a triangle reuses one of its vertices, so no operation of the proof changes the vertex type.

**Hamilton cycles.** For `n ≥ 3` a Hamilton cycle of a multigraph uses at most one edge of each
parallel class, so it is a Hamilton cycle `C` of the underlying simple graph together with a choice of
one copy of each of its edges. The number of Hamilton cycles through a fixed copy of the edge `e` is
therefore `hcW w S e = ∑_{C ∋ e} ∏_{p ∈ C, p ≠ e} w p`, and the total number is
`hcTot w S = ∑_C ∏_{p ∈ C} w p`. On simple graphs (`w ≤ 1`) these are plain counts.

**Bridge.** For a Mathlib graph `G` on a finite type, `wOf G` is its 0-1 multiplicity, and
`hcW_wOf`, `hcTot_wOf`, `pm_wOf` identify the internal counts on `(wOf G, univ)` with `hcThrough`,
`hcCount` and `pmCount`. So `eppsteinConjecture_of_theoremM`: Theorem M (cubic multigraphs with
digons, bound `2^⌊(n + #digons)/3⌋`) implies `EppsteinConjecture`.

**Connectivity.** `rtg_contract` and `rtg_lift` are the two generic facts behind every exact
reduction of Part B: replacing a path through a vertex set `R` by one edge `xy` (or conversely)
preserves connectivity.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Multigraphs -/

/-- The edges of `(w, S)`: pairs of distinct vertices of `S` with positive multiplicity. -/
def edges (w : Sym2 V → ℕ) (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter fun p => w p ≠ 0 ∧ ¬ p.IsDiag

theorem mem_edges {w : Sym2 V → ℕ} {S : Finset V} {p : Sym2 V} :
    p ∈ edges w S ↔ p ∈ S.sym2 ∧ w p ≠ 0 ∧ ¬ p.IsDiag := by
  simp [edges]

theorem mk_mem_edges {w : Sym2 V → ℕ} {S : Finset V} {a b : V} :
    s(a, b) ∈ edges w S ↔ a ∈ S ∧ b ∈ S ∧ w s(a, b) ≠ 0 ∧ a ≠ b := by
  simp only [mem_edges, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
  tauto

/-- The degree of `v` in `(w, S)`, with multiplicity. -/
def deg (w : Sym2 V → ℕ) (S : Finset V) (v : V) : ℕ :=
  ∑ u ∈ S.erase v, w s(v, u)

/-- `(w, S)` is a **cubic multigraph**: every vertex has degree 3 and every parallel class has
size at most 2. -/
def IsCubicMG (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  (∀ v ∈ S, deg w S v = 3) ∧ ∀ p ∈ edges w S, w p ≤ 2

/-- `(w, S)` is **simple**: every edge has multiplicity 1. -/
def IsSimpleMG (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  ∀ p ∈ edges w S, w p = 1

/-- The **digons**: the edges of multiplicity 2. -/
def digons (w : Sym2 V → ℕ) (S : Finset V) : Finset (Sym2 V) :=
  (edges w S).filter (w · = 2)

/-- `N = n + #digons`, the size parameter of Theorem M. -/
def bigN (w : Sym2 V → ℕ) (S : Finset V) : ℕ :=
  S.card + (digons w S).card

/-- Add one copy of the edge `xy`. -/
def addEdge (w : Sym2 V → ℕ) (x y : V) : Sym2 V → ℕ :=
  fun p => if p = s(x, y) then w p + 1 else w p

/-- Remove the edge `e` entirely. -/
def delEdge (w : Sym2 V → ℕ) (e : Sym2 V) : Sym2 V → ℕ :=
  fun p => if p = e then 0 else w p

/-! ### Hamilton cycles and perfect matchings -/

/-- `C` is a **Hamilton cycle** of `(w, S)`, i.e. of its underlying simple graph: a set of edges
of `(w, S)` such that `S` is nonempty, every vertex of `S` lies on exactly two edges of `C`, and any
two vertices of `S` are joined by a walk along `C`. -/
def IsHC (w : Sym2 V → ℕ) (S : Finset V) (C : Finset (Sym2 V)) : Prop :=
  C ⊆ edges w S ∧ S.Nonempty ∧ (∀ v ∈ S, (S.filter fun u => s(v, u) ∈ C).card = 2) ∧
    ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun x y => s(x, y) ∈ C) a b

open Classical in
/-- The Hamilton cycles of `(w, S)`. -/
noncomputable def hcSet (w : Sym2 V → ℕ) (S : Finset V) : Finset (Finset (Sym2 V)) :=
  (edges w S).powerset.filter (IsHC w S)

theorem mem_hcSet {w : Sym2 V → ℕ} {S : Finset V} {C : Finset (Sym2 V)} :
    C ∈ hcSet w S ↔ IsHC w S C := by
  classical
  simp only [hcSet, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- **`h(G, e)` for multigraphs**: the number of Hamilton cycles through one fixed copy of `e`
(parallel edges distinguishable). -/
noncomputable def hcW (w : Sym2 V → ℕ) (S : Finset V) (e : Sym2 V) : ℕ :=
  ∑ C ∈ (hcSet w S).filter (e ∈ ·), ∏ p ∈ C.erase e, w p

/-- **`h(G)` for multigraphs**: the number of Hamilton cycles (parallel edges distinguishable). -/
noncomputable def hcTot (w : Sym2 V → ℕ) (S : Finset V) : ℕ :=
  ∑ C ∈ hcSet w S, ∏ p ∈ C, w p

/-- `M` is a **perfect matching** of `(w, S)` (of its underlying simple graph). -/
def IsPM (w : Sym2 V → ℕ) (S : Finset V) (M : Finset (Sym2 V)) : Prop :=
  M ⊆ edges w S ∧ ∀ v ∈ S, (S.filter fun u => s(v, u) ∈ M).card = 1

instance (w : Sym2 V → ℕ) (S : Finset V) : DecidablePred (IsPM w S) := fun M => by
  unfold IsPM; infer_instance

/-- The perfect matchings of `(w, S)`. -/
def pmSet (w : Sym2 V → ℕ) (S : Finset V) : Finset (Finset (Sym2 V)) :=
  (edges w S).powerset.filter (IsPM w S)

/-- `pm(G)` for the underlying simple graph of `(w, S)`. -/
def pm (w : Sym2 V → ℕ) (S : Finset V) : ℕ :=
  (pmSet w S).card

/-! ### The internal statement of Theorem M -/

/-- **Theorem M** (`proof.md` Part B, paper Theorem `multi`): for every cubic multigraph and every
edge `e`, `h(G, e) ≤ 2^⌊N/3⌋` with `N = n + #digons`. -/
def TheoremM : Prop :=
  ∀ (V : Type) [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V), IsCubicMG w S →
    ∀ e ∈ edges w S, hcW w S e ≤ 2 ^ (bigN w S / 3)

/-! ### Connectivity along an edge set -/

/-- Steps from a vertex to itself do not matter for reachability. -/
theorem rtg_iff_ne {r : V → V → Prop} {a b : V} :
    Relation.ReflTransGen r a b ↔ Relation.ReflTransGen (fun x y => r x y ∧ x ≠ y) a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      by_cases e : c = d
      · subst e; exact ih
      · exact ih.tail ⟨hcd, e⟩
  · exact Relation.ReflTransGen.mono fun _ _ h => h.1

/-- **Contraction.** Let `R` be a set of vertices that every `r`-step between `R` and its
complement enters or leaves through `x` or `y`. Replacing the steps inside and at `R` by a single
step `x — y` preserves reachability between vertices outside `R`. -/
theorem rtg_contract {r : V → V → Prop} {R : V → Prop} {x y : V}
    (hin : ∀ a b, r a b → ¬ R a → R b → a = x ∨ a = y)
    (hout : ∀ a b, r a b → R a → ¬ R b → b = x ∨ b = y) {a b : V} (ha : ¬ R a) (hb : ¬ R b)
    (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen
      (fun c d => (r c d ∧ ¬ R c ∧ ¬ R d) ∨ (c = x ∧ d = y) ∨ (c = y ∧ d = x)) a b := by
  set r' : V → V → Prop :=
    fun c d => (r c d ∧ ¬ R c ∧ ¬ R d) ∨ (c = x ∧ d = y) ∨ (c = y ∧ d = x) with hr'
  have hxy : Relation.ReflTransGen r' x y := Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hyx : Relation.ReflTransGen r' y x := Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
  -- invariant: outside `R` we reach `z` itself; inside `R` we have reached `x`
  have key : ∀ z, Relation.ReflTransGen r a z →
      (¬ R z → Relation.ReflTransGen r' a z) ∧ (R z → Relation.ReflTransGen r' a x) := by
    intro z hz
    induction hz with
    | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd h ha⟩
    | @tail c d _ hcd ih =>
      by_cases hc : R c <;> by_cases hd : R d
      · exact ⟨fun h => absurd hd h, fun _ => ih.2 hc⟩
      · refine ⟨fun _ => ?_, fun h => absurd h hd⟩
        rcases hout c d hcd hc hd with rfl | rfl
        · exact ih.2 hc
        · exact (ih.2 hc).trans hxy
      · refine ⟨fun h => absurd hd h, fun _ => ?_⟩
        rcases hin c d hcd hc hd with rfl | rfl
        · exact ih.1 hc
        · exact (ih.1 hc).trans hyx
      · exact ⟨fun _ => (ih.1 hc).tail (Or.inl ⟨hcd, hc, hd⟩), fun h => absurd h hd⟩
  exact (key b h).1 hb

/-- **Lifting.** If `x` reaches `y` along `r`, then every walk that uses steps `x — y` as well as
steps of `r` can be replaced by a walk along `r`. -/
theorem rtg_lift {r : V → V → Prop} {x y : V} (hxy : Relation.ReflTransGen r x y)
    (hsymm : ∀ a b, r a b → r b a) {a b : V}
    (h : Relation.ReflTransGen (fun c d => r c d ∨ (c = x ∧ d = y) ∨ (c = y ∧ d = x)) a b) :
    Relation.ReflTransGen r a b := by
  have hyx : Relation.ReflTransGen r y x := by
    have := Relation.ReflTransGen.symmetric (r := r) (fun a b h => hsymm a b h)
    exact this hxy
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    rcases hcd with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.tail h
    · exact ih.trans hxy
    · exact ih.trans hyx

/-! ### The bridge to Mathlib graphs -/

section Bridge

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The 0-1 multiplicity of a simple graph. -/
def wOf : Sym2 V → ℕ := fun p => if p ∈ G.edgeFinset then 1 else 0

theorem edges_wOf : edges (wOf G) univ = G.edgeFinset := by
  ext p
  simp only [mem_edges, wOf, Finset.mem_sym2_iff, mem_univ, implies_true, true_and, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 h)⟩

theorem wOf_of_mem {p : Sym2 V} (hp : p ∈ G.edgeFinset) : wOf G p = 1 := by
  simp [wOf, hp]

/-- Connectivity of `(V, C)` in Mathlib's sense is reachability along `C`. -/
theorem connected_fromFinset_iff {C : Finset (Sym2 V)} :
    (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Connected ↔
      (univ : Finset V).Nonempty ∧
        ∀ a b : V, Relation.ReflTransGen (fun x y => s(x, y) ∈ C) a b := by
  rw [SimpleGraph.connected_iff, univ_nonempty_iff, and_comm]
  apply and_congr_right
  intro _
  simp only [SimpleGraph.Preconnected, SimpleGraph.reachable_iff_reflTransGen,
    SimpleGraph.fromEdgeSet_adj, Set.mem_def, Finset.mem_coe]
  exact forall_congr' fun a => forall_congr' fun b => rtg_iff_ne.symm

theorem isHC_wOf_iff {C : Finset (Sym2 V)} : IsHC (wOf G) univ C ↔ IsHamCycle G C := by
  rw [isHamCycle_iff_D, IsHC, IsHamCycleD, edges_wOf, connected_fromFinset_iff]
  simp only [mem_univ, forall_const, true_implies]
  tauto

theorem isPM_wOf_iff {M : Finset (Sym2 V)} : IsPM (wOf G) univ M ↔ IsPerfectMatchingSet G M := by
  rw [isPerfectMatchingSet_iff_D, IsPM, IsPerfectMatchingD, edges_wOf]
  simp only [mem_univ, forall_const]

theorem hcSet_wOf : hcSet (wOf G) univ = hamCycles G := by
  ext C
  rw [mem_hcSet, mem_hamCycles, isHC_wOf_iff]

/-- **Bridge for `h(G, e)`.** -/
theorem hcW_wOf (e : Sym2 V) : hcW (wOf G) univ e = hcThrough G e := by
  rw [hcW, hcThrough_eq_card, hamCyclesThrough_eq_filter, hcSet_wOf, card_eq_sum_ones]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hHC := mem_hamCycles.1 (mem_filter.1 hC).1
  exact Finset.prod_eq_one fun p hp => wOf_of_mem G (hHC.subset (mem_of_mem_erase hp))

/-- **Bridge for `h(G)`.** -/
theorem hcTot_wOf : hcTot (wOf G) univ = hcCount G := by
  rw [hcTot, hcCount_eq_card, hcSet_wOf, card_eq_sum_ones]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hHC := mem_hamCycles.1 hC
  exact Finset.prod_eq_one fun p hp => wOf_of_mem G (hHC.subset hp)

/-- **Bridge for `pm(G)`.** -/
theorem pm_wOf : pm (wOf G) univ = pmCount G := by
  rw [pm, pmCount_eq_filter, pmSet, edges_wOf]
  congr 1
  ext M
  simp only [mem_filter, mem_powerset, isPM_wOf_iff, isPerfectMatchingSet_iff_D]

theorem deg_wOf (v : V) : deg (wOf G) univ v = G.degree v := by
  have h1 : ∀ u, wOf G s(v, u) = if G.Adj v u then 1 else 0 := fun u => by
    simp [wOf, SimpleGraph.mem_edgeFinset]
  rw [deg, Finset.sum_congr rfl (fun u _ => h1 u), ← Finset.card_filter,
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  congr 1
  ext u
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩

theorem isCubicMG_wOf (hG : IsCubic G) : IsCubicMG (wOf G) univ := by
  refine ⟨fun v _ => ?_, fun p hp => ?_⟩
  · rw [deg_wOf, ← natCard_neighborSet, hG v]
  · rw [edges_wOf] at hp
    rw [wOf_of_mem G hp]
    norm_num

theorem digons_wOf : digons (wOf G) univ = ∅ := by
  ext p
  simp only [digons, mem_filter, Finset.not_mem_empty, iff_false, not_and]
  intro hp
  rw [edges_wOf] at hp
  rw [wOf_of_mem G hp]
  norm_num

theorem bigN_wOf : bigN (wOf G) univ = Fintype.card V := by
  rw [bigN, digons_wOf, card_empty, add_zero, card_univ]

end Bridge

/-- **Theorem M implies Eppstein's conjecture** (paper Section 4: Theorem 1 is the case without
digons). -/
theorem eppsteinConjecture_of_theoremM (hM : TheoremM) : EppsteinConjecture := by
  intro V _ G hG e he
  classical
  have h := hM V (wOf G) univ (isCubicMG_wOf G hG) e
    (by rw [edges_wOf]; exact SimpleGraph.mem_edgeFinset.2 he)
  rwa [hcW_wOf, bigN_wOf] at h

end Eppstein
