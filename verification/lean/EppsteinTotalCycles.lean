import EppsteinTotal

/-!
# Explicit Hamilton cycles: lower bounds for `h(G)` (Milestone 6)

The maxima of `SmallMaxima` and `TotalCountBound` need graphs with *at least* a given number of
Hamilton cycles; the matching upper bounds come from Corollary 2 and Theorem C. A Hamilton cycle
is given as a vertex list `x l y` (the cycle `x → l → y → x`):

* `cycE x l y` is its pair set, and `isHC_cycE` proves it is a Hamilton cycle when the list has no
  repeated vertex, covers `S`, has at least three vertices and runs along edges;
* `memCycB` decides membership of a pair in `cycE x l y` by a Boolean recursion on the list
  (`mem_cycE_iff`), so distinct cycles are certified by distinct Boolean signatures on a list of
  test pairs (`cycSig`) instead of by comparing `Finset`s of `Sym2`;
* `le_hcCount_of_cycles`: a list of valid cycles with pairwise distinct signatures gives
  `length ≤ h(G)`. Its hypotheses are decidable and are checked by kernel `decide` on the explicit
  graphs (`EppsteinSmallMaxGraphs`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Cycles from vertex lists -/

/-- The pair set of the closed walk `x l y x`. -/
def cycE (x : V) (l : List V) (y : V) : Finset (Sym2 V) := insert s(y, x) (pathE x (l ++ [y]))

theorem pathE_subset_of_chain {E : Finset (Sym2 V)} :
    ∀ {x : V} {l : List V}, List.Chain (fun a b => s(a, b) ∈ E) x l → pathE x l ⊆ E
  | _, [], _ => by simp
  | x, v :: l, h => by
    rw [List.chain_cons] at h
    rw [pathE_cons]
    exact insert_subset h.1 (pathE_subset_of_chain h.2)

/-- **A Hamilton cycle from a vertex list** `x l y` without repetitions that covers `S`. -/
theorem isHC_cycE {w : Sym2 V → ℕ} {S : Finset V} {x y : V} {l : List V}
    (hnd : (x :: (l ++ [y])).Nodup) (hl : l ≠ []) (hS : S = insert x (insert y l.toFinset))
    (hE : cycE x l y ⊆ edges w S) : IsHC w S (cycE x l y) := by
  have hP := isPathOf_pathE l x y hnd
  have hxy : x ≠ y := hP.ne
  -- the closing pair is not a pair of the path
  have hnot : s(y, x) ∉ pathE x (l ++ [y]) := by
    obtain ⟨v, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    intro hmem
    have hxv : s(x, v) ∈ pathE x (v :: l' ++ [y]) := by simp
    have hvy : v ≠ y := by
      intro h
      subst h
      simp at hnd
    have hne : s(x, v) ≠ s(y, x) := by
      intro e
      rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hxy h1
      · exact hvy h2
    have h2 : ({s(x, v), s(y, x)} : Finset (Sym2 V)) ⊆ edgesAt (pathE x (v :: l' ++ [y])) x := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_edgesAt.2 ⟨hxv, Sym2.mem_mk_left _ _⟩
      · exact mem_edgesAt.2 ⟨hmem, Sym2.mem_mk_right _ _⟩
    have := card_le_card h2
    rw [card_pair hne, hP.degx] at this
    omega
  have hin : ∀ p ∈ cycE x l y, ∀ z ∈ p, z ∈ S := by
    intro p hp z hz
    rw [hS]
    rcases mem_insert.1 hp with rfl | hp
    · rcases Sym2.mem_iff.1 hz with rfl | rfl <;> simp
    · rcases hP.ends p hp z hz with rfl | rfl | h
      · simp
      · simp
      · simp [List.mem_toFinset.1 h]
  have hreach : ∀ a ∈ S, Relation.ReflTransGen (fun u v => s(u, v) ∈ cycE x l y) x a := by
    intro a ha
    rw [hS] at ha
    refine rtg_mono_set (subset_insert _ _) ?_
    rcases mem_insert.1 ha with rfl | ha
    · exact .refl
    rcases mem_insert.1 ha with rfl | ha
    · exact hP.reachy
    · exact hP.reachI a ha
  refine ⟨hE, ⟨x, by rw [hS]; exact mem_insert_self _ _⟩, fun v hv => ?_,
    fun a ha b hb => (rtg_symm (hreach a ha)).trans (hreach b hb)⟩
  show (cnbr (cycE x l y) S v).card = 2
  rw [card_cnbr_eq hin v, cycE]
  have hv' := hv
  rw [hS] at hv'
  rcases mem_insert.1 hv' with rfl | hv'
  · rw [edgesAt_insert_of_mem (Sym2.mem_mk_right _ _),
      card_insert_of_not_mem fun h => hnot (mem_edgesAt.1 h).1, hP.degx]
  rcases mem_insert.1 hv' with rfl | hv'
  · rw [edgesAt_insert_of_mem (Sym2.mem_mk_left _ _),
      card_insert_of_not_mem fun h => hnot (mem_edgesAt.1 h).1, hP.degy]
  · have hvx : v ≠ x := fun e => hP.xI (e ▸ hv')
    have hvy : v ≠ y := fun e => hP.yI (e ▸ hv')
    rw [edgesAt_insert_of_not_mem fun h => by
      rcases Sym2.mem_iff.1 h with e | e
      · exact hvy e
      · exact hvx e]
    exact hP.degI v hv'

/-! ### Boolean membership -/

/-- Membership of `s(a, b)` in `pathE x l`, by recursion on the list. -/
def memPathB (a b : V) : V → List V → Bool
  | _, [] => false
  | x, v :: l => (decide (x = a) && decide (v = b)) || (decide (x = b) && decide (v = a)) ||
      memPathB a b v l

theorem mem_pathE_iff (a b : V) : ∀ (x : V) (l : List V),
    s(a, b) ∈ pathE x l ↔ memPathB a b x l = true
  | x, [] => by simp [memPathB]
  | x, v :: l => by
    rw [pathE_cons, mem_insert, mem_pathE_iff a b v l, memPathB]
    simp only [Sym2.eq_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr h
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr h

/-- Membership of `s(a, b)` in `cycE x l y`, as a Boolean. -/
def memCycB (a b x : V) (l : List V) (y : V) : Bool :=
  (decide (y = a) && decide (x = b)) || (decide (y = b) && decide (x = a)) ||
    memPathB a b x (l ++ [y])

theorem mem_cycE_iff (a b x : V) (l : List V) (y : V) :
    s(a, b) ∈ cycE x l y ↔ memCycB a b x l y = true := by
  rw [cycE, mem_insert, mem_pathE_iff, memCycB]
  simp only [Sym2.eq_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr h
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr h

/-- The Boolean signature of a cycle on a list of test pairs. -/
def cycSig (E : List (V × V)) (t : V × List V × V) : List Bool :=
  E.map fun ab => memCycB ab.1 ab.2 t.1 t.2.1 t.2.2

/-! ### Counting -/

/-- A cycle `x l y` of `G` through all `n` vertices, as a decidable condition. -/
def ValidCyc (G : SimpleGraph V) (n : ℕ) (t : V × List V × V) : Prop :=
  List.Chain G.Adj t.1 (t.2.1 ++ [t.2.2]) ∧ G.Adj t.2.2 t.1 ∧
    (t.1 :: (t.2.1 ++ [t.2.2])).Nodup ∧ t.2.1 ≠ [] ∧ t.2.1.length + 2 = n

instance (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : DecidablePred (ValidCyc G n) :=
  fun t => by unfold ValidCyc; infer_instance

/-- A valid cycle is a Hamilton cycle. -/
theorem isHamCycle_of_valid [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : V × List V × V} (h : ValidCyc G (Fintype.card V) t) :
    IsHamCycle G (cycE t.1 t.2.1 t.2.2) := by
  obtain ⟨x, l, y⟩ := t
  obtain ⟨hch, hyx, hnd, hl, hlen⟩ := h
  dsimp only at hch hyx hnd hl hlen ⊢
  rw [← isHC_wOf_iff]
  refine isHC_cycE hnd hl ?_ ?_
  · symm
    refine eq_univ_of_card _ ?_
    have : (insert x (insert y l.toFinset)) = (x :: (l ++ [y])).toFinset := by
      ext z; simp [or_comm, or_left_comm]
    rw [this, List.toFinset_card_of_nodup hnd, List.length_cons, List.length_append,
      List.length_singleton]
    omega
  · rw [edges_wOf]
    refine insert_subset ?_ (pathE_subset_of_chain (hch.imp fun a b h => ?_))
    · exact SimpleGraph.mem_edgeFinset.2 hyx
    · exact SimpleGraph.mem_edgeFinset.2 h

/-- **Explicit cycles give a lower bound**: valid cycles with pairwise distinct signatures. -/
theorem le_hcCount_of_cycles [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List (V × List V × V)) (E : List (V × V))
    (hv : ∀ t ∈ L, ValidCyc G (Fintype.card V) t) (hd : (L.map (cycSig E)).Nodup) :
    L.length ≤ hcCount G := by
  classical
  have hL : L.Nodup := List.Nodup.of_map _ hd
  rw [hcCount_eq_card, ← List.toFinset_card_of_nodup hL]
  refine card_le_card_of_injOn (fun t => cycE t.1 t.2.1 t.2.2) ?_ ?_
  · intro t ht
    exact mem_hamCycles.2 (isHamCycle_of_valid (hv t (List.mem_toFinset.1 ht)))
  · intro t₁ ht₁ t₂ ht₂ heq
    refine List.inj_on_of_nodup_map hd (List.mem_toFinset.1 ht₁) (List.mem_toFinset.1 ht₂) ?_
    simp only at heq
    unfold cycSig
    refine List.map_congr_left fun ab _ => ?_
    rw [Bool.eq_iff_iff, ← mem_cycE_iff, ← mem_cycE_iff, heq]

end Eppstein
