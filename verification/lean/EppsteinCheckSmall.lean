import EppsteinBasic

/-!
# Sanity checks on small graphs (`native_decide`; Milestone 1)

This is a dedicated check file: it is the only Milestone 1 module that uses `native_decide`.

The counts are evaluated on the decidable forms of `EppsteinBasic` (`hcThrough_eq_filter`,
`hcCount_eq_filter`, `pmCount_eq_filter`): all subsets of the edge set are enumerated, and each is
tested for degree 2 at every vertex and for connectivity (Mathlib's decidable `Connected`).

* `K₄` (Mathlib's `⊤ : SimpleGraph (Fin 4)`): `h(K₄, e) = 2 = 2^⌊4/3⌋` for every edge, `h(K₄) = 3`,
  `pm(K₄ - e) = 2`.
* `K₃,₃`: `h(K₃,₃, e) = 4 = 2^⌊6/3⌋` for every edge, `h(K₃,₃) = 6`, `pm(K₃,₃ - e) = 4`.
* The cube `Q₃`: `h(Q₃, e) = 4 = 2^⌊8/3⌋`, `h(Q₃) = 6`.
* The 10-vertex graph of the paper (the 10-cycle with chords `03, 14, 27, 58, 69`): `h = 12`.

Consequences: the conjecture's bound holds, with equality, on `K₄`, `K₃,₃` and the cube; and the
attainment halves of `IsMaxHC 4 3`, `IsMaxHC 6 6`, `IsMaxHC 8 6` and `IsMaxHC 10 12` hold.
-/

namespace Eppstein

open Finset

/-- The simple graph on `Fin n` whose edges are the pairs in `l` (in either order). -/
def ofEdges (n : ℕ) (l : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance (n : ℕ) (l : List (ℕ × ℕ)) : DecidableRel (ofEdges n l).Adj := fun a b => by
  unfold ofEdges; infer_instance

/-- `K₄`. -/
abbrev K4 : SimpleGraph (Fin 4) := ⊤

/-- `K₃,₃`, with parts `{0, 1, 2}` and `{3, 4, 5}`. -/
def K33 : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

instance : DecidableRel K33.Adj := fun a b => by unfold K33; infer_instance

/-- The cube `Q₃`: `a ~ b` iff the binary forms of `a` and `b` differ in one digit. -/
def cube : SimpleGraph (Fin 8) :=
  ofEdges 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6),
    (5, 7), (6, 7)]

instance : DecidableRel cube.Adj := fun a b => by unfold cube; infer_instance

/-- The 10-vertex graph with 12 Hamilton cycles: the 10-cycle with chords `03, 14, 27, 58, 69`. -/
def graph10 : SimpleGraph (Fin 10) :=
  ofEdges 10 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 0),
    (0, 3), (1, 4), (2, 7), (5, 8), (6, 9)]

instance : DecidableRel graph10.Adj := fun a b => by unfold graph10; infer_instance

/-! ### The graphs are cubic -/

theorem K4_cubic : IsCubic K4 :=
  isCubic_iff_regular.2 (by unfold SimpleGraph.IsRegularOfDegree; decide)
theorem K33_cubic : IsCubic K33 :=
  isCubic_iff_regular.2 (by unfold SimpleGraph.IsRegularOfDegree; decide)
theorem cube_cubic : IsCubic cube :=
  isCubic_iff_regular.2 (by unfold SimpleGraph.IsRegularOfDegree; decide)
theorem graph10_cubic : IsCubic graph10 :=
  isCubic_iff_regular.2 (by unfold SimpleGraph.IsRegularOfDegree; decide)

/-! ### The checks (`native_decide`) -/

theorem K4_hcThroughD : ∀ e ∈ K4.edgeFinset,
    (K4.edgeFinset.powerset.filter fun C => IsHamCycleD K4 C ∧ e ∈ C).card = 2 := by
  native_decide

theorem K4_hcCountD : (K4.edgeFinset.powerset.filter (IsHamCycleD K4)).card = 3 := by
  native_decide

theorem K4_pmD : ∀ e ∈ K4.edgeFinset,
    ((K4.deleteEdges {e}).edgeFinset.powerset.filter (IsPerfectMatchingD (K4.deleteEdges {e}))).card
      = 2 := by
  native_decide

theorem K33_hcThroughD : ∀ e ∈ K33.edgeFinset,
    (K33.edgeFinset.powerset.filter fun C => IsHamCycleD K33 C ∧ e ∈ C).card = 4 := by
  native_decide

theorem K33_hcCountD : (K33.edgeFinset.powerset.filter (IsHamCycleD K33)).card = 6 := by
  native_decide

theorem K33_pmD : ∀ e ∈ K33.edgeFinset,
    ((K33.deleteEdges {e}).edgeFinset.powerset.filter
      (IsPerfectMatchingD (K33.deleteEdges {e}))).card = 4 := by
  native_decide

theorem cube_hcThroughD : ∀ e ∈ cube.edgeFinset,
    (cube.edgeFinset.powerset.filter fun C => IsHamCycleD cube C ∧ e ∈ C).card = 4 := by
  native_decide

theorem cube_hcCountD : (cube.edgeFinset.powerset.filter (IsHamCycleD cube)).card = 6 := by
  native_decide

theorem graph10_hcCountD : (graph10.edgeFinset.powerset.filter (IsHamCycleD graph10)).card = 12 := by
  native_decide

/-! ### Consequences for the formal statements -/

theorem K4_hcThrough {e : Sym2 (Fin 4)} (he : e ∈ K4.edgeSet) : hcThrough K4 e = 2 := by
  rw [hcThrough_eq_filter]
  exact K4_hcThroughD e (SimpleGraph.mem_edgeFinset.2 he)

theorem K33_hcThrough {e : Sym2 (Fin 6)} (he : e ∈ K33.edgeSet) : hcThrough K33 e = 4 := by
  rw [hcThrough_eq_filter]
  exact K33_hcThroughD e (SimpleGraph.mem_edgeFinset.2 he)

theorem cube_hcThrough {e : Sym2 (Fin 8)} (he : e ∈ cube.edgeSet) : hcThrough cube e = 4 := by
  rw [hcThrough_eq_filter]
  exact cube_hcThroughD e (SimpleGraph.mem_edgeFinset.2 he)

theorem K4_hcCount : hcCount K4 = 3 := by rw [hcCount_eq_filter]; exact K4_hcCountD
theorem K33_hcCount : hcCount K33 = 6 := by rw [hcCount_eq_filter]; exact K33_hcCountD
theorem cube_hcCount : hcCount cube = 6 := by rw [hcCount_eq_filter]; exact cube_hcCountD
theorem graph10_hcCount : hcCount graph10 = 12 := by
  rw [hcCount_eq_filter]; exact graph10_hcCountD

theorem K4_pmCount {e : Sym2 (Fin 4)} (he : e ∈ K4.edgeSet) : pmCount (K4.deleteEdges {e}) = 2 := by
  rw [pmCount_eq_filter]
  exact K4_pmD e (SimpleGraph.mem_edgeFinset.2 he)

theorem K33_pmCount {e : Sym2 (Fin 6)} (he : e ∈ K33.edgeSet) :
    pmCount (K33.deleteEdges {e}) = 4 := by
  rw [pmCount_eq_filter]
  exact K33_pmD e (SimpleGraph.mem_edgeFinset.2 he)

/-- **Eppstein's bound on `K₄`**, with equality: `h(K₄, e) = 2 = 2^⌊4/3⌋`. -/
theorem K4_eppstein : ∀ e ∈ K4.edgeSet, hcThrough K4 e ≤ 2 ^ (Fintype.card (Fin 4) / 3) := by
  intro e he
  rw [K4_hcThrough he]
  decide

/-- **Eppstein's bound on `K₃,₃`**, with equality: `h(K₃,₃, e) = 4 = 2^⌊6/3⌋`. -/
theorem K33_eppstein : ∀ e ∈ K33.edgeSet, hcThrough K33 e ≤ 2 ^ (Fintype.card (Fin 6) / 3) := by
  intro e he
  rw [K33_hcThrough he]
  decide

/-- **Eppstein's bound on the cube**, with equality: `h(Q₃, e) = 4 = 2^⌊8/3⌋`. -/
theorem cube_eppstein : ∀ e ∈ cube.edgeSet,
    hcThrough cube e ≤ 2 ^ (Fintype.card (Fin 8) / 3) := by
  intro e he
  rw [cube_hcThrough he]
  decide

/-- `h(G, e) ≤ pm(G - e)` on `K₄` and `K₃,₃` (both with equality). -/
theorem K4_K33_complement :
    (∀ e ∈ K4.edgeSet, hcThrough K4 e = pmCount (K4.deleteEdges {e})) ∧
      ∀ e ∈ K33.edgeSet, hcThrough K33 e = pmCount (K33.deleteEdges {e}) :=
  ⟨fun _ he => by rw [K4_hcThrough he, K4_pmCount he],
    fun _ he => by rw [K33_hcThrough he, K33_pmCount he]⟩

/-- The attainment halves of `IsMaxHC 4 3`, `IsMaxHC 6 6`, `IsMaxHC 8 6` and `IsMaxHC 10 12`. -/
theorem small_maxima_attained :
    (∃ G : SimpleGraph (Fin 4), IsCubic G ∧ hcCount G = 3) ∧
      (∃ G : SimpleGraph (Fin 6), IsCubic G ∧ hcCount G = 6) ∧
      (∃ G : SimpleGraph (Fin 8), IsCubic G ∧ hcCount G = 6) ∧
      (∃ G : SimpleGraph (Fin 10), IsCubic G ∧ hcCount G = 12) :=
  ⟨⟨K4, K4_cubic, K4_hcCount⟩, ⟨K33, K33_cubic, K33_hcCount⟩, ⟨cube, cube_cubic, cube_hcCount⟩,
    ⟨graph10, graph10_cubic, graph10_hcCount⟩⟩

end Eppstein
