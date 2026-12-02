import EppsteinCut

/-!
# Path swaps: the common engine of the exact reductions (Milestone 2)

Every exact reduction of `proof.md` Part B (the triangle, Lemmas 5b and 5c, the digon cases) and of
Part D (Lemma D2) has the same shape. Inside a vertex set `I`, a Hamilton cycle runs along one of a
few explicit paths between two vertices `x, y` outside `I`; the reduced graph replaces that path by a
shorter path `P'` between the same two vertices, through a new interior `I'` (often empty).

**Paths.** `IsPathOf P x y I` says that the pair set `P` is a path from `x` to `y` with interior
`I`: the interior vertices lie on two pairs of `P`, the ends on one, every pair of `P` lies inside
`I ∪ {x, y}`, and `x` reaches every vertex of the path along `P`. For an explicit vertex list,
`pathE x [v₁, …, vₖ, y]` is the pair set of the path `x v₁ … vₖ y` (`isPathOf_pathE`).

**The swap** (`SwapHyp.isHC`). Let `S = O ∪ I` and `S' = O ∪ I'` share the outside `O`, let `P` be a
path of `(w, S)` and `P'` a path of `(w', S')`, both from `x` to `y`, and let `w' = w` on the pairs
inside `O` other than those of `P, P'`. Then, for every `D` disjoint from `P` and `P'`,
`D ∪ P` is a Hamilton cycle of `(w, S)` exactly when `D ∪ P'` is one of `(w', S')`.

**The count** (`SwapHyp.hcE_eq`): `hcE w S (P ∪ E) = hcE w' S' (P' ∪ E)` for every set `E` of pinned
pairs disjoint from `P` and `P'`.
-/

set_option linter.unusedSectionVars false

/-- Close `l.Nodup` for an explicit list, given the pairwise inequalities in context. -/
macro "nodup_tac" : tactic => `(tactic| (
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true, and_true, and_self]
  repeat' constructor
  all_goals (intro h; first | contradiction | (subst h; contradiction))))


namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V]

/-- Reachability along a relation whose steps are walks of another. -/
theorem rtg_of_steps {r s : V → V → Prop} (h : ∀ a b, r a b → Relation.ReflTransGen s a b)
    {a b : V} (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen s a b := by
  induction hab with
  | refl => exact .refl
  | tail _ hcd ih => exact ih.trans (h _ _ hcd)

theorem rtg_symm {C : Finset (Sym2 V)} {a b : V}
    (h : Relation.ReflTransGen (fun x y => s(x, y) ∈ C) a b) :
    Relation.ReflTransGen (fun x y => s(x, y) ∈ C) b a := by
  refine Relation.ReflTransGen.symmetric (fun x y hxy => ?_) h
  show s(y, x) ∈ C
  rw [Sym2.eq_swap]
  exact hxy

theorem rtg_mono_set {C D : Finset (Sym2 V)} (hCD : C ⊆ D) {a b : V}
    (h : Relation.ReflTransGen (fun x y => s(x, y) ∈ C) a b) :
    Relation.ReflTransGen (fun x y => s(x, y) ∈ D) a b :=
  h.mono fun _ _ hxy => hCD hxy

/-! ### Paths as pair sets -/

/-- `P` is a **path from `x` to `y` with interior `I`**. -/
structure IsPathOf (P : Finset (Sym2 V)) (x y : V) (I : Finset V) : Prop where
  ne : x ≠ y
  xI : x ∉ I
  yI : y ∉ I
  ends : ∀ p ∈ P, ∀ z ∈ p, z = x ∨ z = y ∨ z ∈ I
  nodiag : ∀ p ∈ P, ¬ p.IsDiag
  degI : ∀ z ∈ I, (edgesAt P z).card = 2
  degx : (edgesAt P x).card = 1
  degy : (edgesAt P y).card = 1
  reachI : ∀ z ∈ I, Relation.ReflTransGen (fun a b => s(a, b) ∈ P) x z
  reachy : Relation.ReflTransGen (fun a b => s(a, b) ∈ P) x y

namespace IsPathOf

variable {P : Finset (Sym2 V)} {x y : V} {I : Finset V}

/-- A single pair is a path with empty interior. -/
theorem single (h : x ≠ y) : IsPathOf {s(x, y)} x y ∅ where
  ne := h
  xI := Finset.not_mem_empty x
  yI := Finset.not_mem_empty y
  ends := by
    intro p hp z hz
    rw [mem_singleton] at hp
    subst hp
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  nodiag := by
    intro p hp
    rw [mem_singleton] at hp
    subst hp
    exact fun e => h (Sym2.mk_isDiag_iff.1 e)
  degI := fun z hz => absurd hz (Finset.not_mem_empty z)
  degx := by
    rw [card_eq_one]
    refine ⟨s(x, y), ?_⟩
    ext p
    simp only [mem_edgesAt, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, Sym2.mem_mk_left x y⟩
  degy := by
    rw [card_eq_one]
    refine ⟨s(x, y), ?_⟩
    ext p
    simp only [mem_edgesAt, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, Sym2.mem_mk_right x y⟩
  reachI := fun z hz => absurd hz (Finset.not_mem_empty z)
  reachy := Relation.ReflTransGen.single (mem_singleton_self _)

/-- A vertex that is neither an end nor interior lies on no pair of the path. -/
theorem edgesAt_eq_empty (hP : IsPathOf P x y I) {z : V} (hzx : z ≠ x) (hzy : z ≠ y)
    (hzI : z ∉ I) : edgesAt P z = ∅ := by
  ext p
  simp only [mem_edgesAt, Finset.not_mem_empty, iff_false, not_and]
  intro hp hzp
  rcases hP.ends p hp z hzp with h | h | h
  · exact hzx h
  · exact hzy h
  · exact hzI h

theorem not_mem_of_not_mem (hP : IsPathOf P x y I) {u v : V} (hu : u ≠ x) (huy : u ≠ y)
    (huI : u ∉ I) : s(u, v) ∉ P := by
  intro h
  rcases hP.ends _ h u (Sym2.mem_mk_left u v) with e | e | e
  · exact hu e
  · exact huy e
  · exact huI e

/-- **Extending a path at its start**: if `P` runs from `v` to `y` and `u` is new, then
`P + uv` runs from `u` to `y`, with `v` now interior. -/
theorem cons (hP : IsPathOf P x y I) {u : V} (hu : u ∉ insert x (insert y I)) :
    IsPathOf (insert s(u, x) P) u y (insert x I) := by
  simp only [mem_insert, not_or] at hu
  obtain ⟨hux, huy, huI⟩ := hu
  have hnot : s(u, x) ∉ P := hP.not_mem_of_not_mem hux huy huI
  have hyx : y ≠ x := hP.ne.symm
  refine
    { ne := huy
      xI := by simp only [mem_insert, not_or]; exact ⟨hux, huI⟩
      yI := by simp only [mem_insert, not_or]; exact ⟨hyx, hP.yI⟩
      ends := ?_
      nodiag := ?_
      degI := ?_
      degx := ?_
      degy := ?_
      reachI := ?_
      reachy := ?_ }
  · intro p hp z hz
    rcases mem_insert.1 hp with rfl | hp
    · rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (mem_insert_self _ _))
    · rcases hP.ends p hp z hz with rfl | rfl | h
      · exact Or.inr (Or.inr (mem_insert_self _ _))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_insert_of_mem h))
  · intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact fun e => hux (Sym2.mk_isDiag_iff.1 e)
    · exact hP.nodiag p hp
  · intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · rw [edgesAt_insert_of_mem (Sym2.mem_mk_right u z), card_insert_of_not_mem
        (fun h => hnot (mem_edgesAt.1 h).1), hP.degx]
    · have hzu : z ≠ u := fun e => huI (e ▸ hz)
      have hzx : z ≠ x := fun e => hP.xI (e ▸ hz)
      rw [edgesAt_insert_of_not_mem (fun h => by
        rcases Sym2.mem_iff.1 h with e | e
        · exact hzu e
        · exact hzx e), hP.degI z hz]
  · rw [edgesAt_insert_of_mem (Sym2.mem_mk_left u x), hP.edgesAt_eq_empty hux huy huI]
    rfl
  · rw [edgesAt_insert_of_not_mem (fun h => by
      rcases Sym2.mem_iff.1 h with e | e
      · exact huy e.symm
      · exact hyx e), hP.degy]
  · intro z hz
    have hux' : Relation.ReflTransGen (fun a b => s(a, b) ∈ insert s(u, x) P) u x :=
      Relation.ReflTransGen.single (mem_insert_self _ _)
    rcases mem_insert.1 hz with rfl | hz
    · exact hux'
    · exact hux'.trans (rtg_mono_set (subset_insert _ _) (hP.reachI z hz))
  · exact (Relation.ReflTransGen.single (mem_insert_self _ _)).trans
      (rtg_mono_set (subset_insert _ _) hP.reachy)

/-- The only pair of a path with both ends among `{x, y}` is `s(x, y)`. -/
theorem eq_of_ends (hP : IsPathOf P x y I) {p : Sym2 V} (hp : p ∈ P)
    (hpI : ∀ z ∈ p, z ∉ I) : p = s(x, y) := by
  induction p using Sym2.ind with
  | h c d =>
    have hcd : c ≠ d := fun e => hP.nodiag _ hp (by rw [e]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hc := hP.ends _ hp c (Sym2.mem_mk_left c d)
    have hd := hP.ends _ hp d (Sym2.mem_mk_right c d)
    have hcI := hpI c (Sym2.mem_mk_left c d)
    have hdI := hpI d (Sym2.mem_mk_right c d)
    rcases hc with rfl | rfl | hc
    · rcases hd with rfl | rfl | hd
      · exact absurd rfl hcd
      · rfl
      · exact absurd hd hdI
    · rcases hd with rfl | rfl | hd
      · exact Sym2.eq_swap
      · exact absurd rfl hcd
      · exact absurd hd hdI
    · exact absurd hc hcI

end IsPathOf

/-- The pair set of the path `x v₁ v₂ … vₖ` along a vertex list. -/
def pathE : V → List V → Finset (Sym2 V)
  | _, [] => ∅
  | x, v :: l => insert s(x, v) (pathE v l)

@[simp] theorem pathE_nil (x : V) : pathE x [] = ∅ := rfl

@[simp] theorem pathE_cons (x v : V) (l : List V) :
    pathE x (v :: l) = insert s(x, v) (pathE v l) := rfl

/-- **A list of distinct vertices is a path.** -/
theorem isPathOf_pathE : ∀ (l : List V) (x y : V), (x :: (l ++ [y])).Nodup →
    IsPathOf (pathE x (l ++ [y])) x y l.toFinset
  | [], x, y, h => by
    have hxy : x ≠ y := by
      intro e; subst e; simp at h
    simpa using IsPathOf.single hxy
  | v :: l, x, y, h => by
    have h' : (v :: (l ++ [y])).Nodup := (List.nodup_cons.1 h).2
    have ih := isPathOf_pathE l v y h'
    have hx : x ∉ insert v (insert y l.toFinset) := by
      have := (List.nodup_cons.1 h).1
      simp only [List.mem_cons, List.mem_append, List.mem_singleton, not_or,
        List.not_mem_nil] at this
      simp only [mem_insert, List.mem_toFinset, not_or]
      tauto
    have := ih.cons hx
    simpa [List.toFinset_cons] using this

/-- A list of distinct vertices is a path, with the pair set and interior given explicitly. -/
theorem isPathOf_of_pathE {l : List V} {x y : V} {P : Finset (Sym2 V)} {I : Finset V}
    (hP : pathE x (l ++ [y]) = P) (hI : l.toFinset = I) (h : (x :: (l ++ [y])).Nodup) :
    IsPathOf P x y I := hP ▸ hI ▸ isPathOf_pathE l x y h

/-! ### Local structure of Hamilton cycles -/

section Local

variable {w : Sym2 V → ℕ} {S : Finset V} {C : Finset (Sym2 V)}

/-- If `v` uses `vp` and `vq`, these are its only pairs. -/
theorem IsHC.nbr_of_two (h : IsHC w S C) {v p q t : V} (hv : v ∈ S) (hp : s(v, p) ∈ C)
    (hq : s(v, q) ∈ C) (hpq : p ≠ q) (ht : s(v, t) ∈ C) : t = p ∨ t = q := by
  have hsub : ({s(v, p), s(v, q)} : Finset (Sym2 V)) ⊆ edgesAt C v := by
    intro g hg
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact mem_edgesAt.2 ⟨hp, Sym2.mem_mk_left _ _⟩
    · exact mem_edgesAt.2 ⟨hq, Sym2.mem_mk_left _ _⟩
  have heq := eq_of_subset_of_card_le hsub
    (by rw [h.card_edgesAt hv, card_pair (fun e => hpq (Sym2.congr_right.1 e))])
  have : s(v, t) ∈ edgesAt C v := mem_edgesAt.2 ⟨ht, Sym2.mem_mk_left _ _⟩
  rw [← heq, mem_insert, mem_singleton] at this
  rcases this with e | e
  · exact Or.inl (Sym2.congr_right.1 e)
  · exact Or.inr (Sym2.congr_right.1 e)

/-- **No short cycles.** A Hamilton cycle that contains a path `P` from `x` to `y` and the pair
`xy` passes through no vertex outside the path. -/
theorem IsHC.not_closed_path (h : IsHC w S C) {P : Finset (Sym2 V)} {x y : V} {I : Finset V}
    (hP : IsPathOf P x y I) (hPC : P ⊆ C) (hxyC : s(x, y) ∈ C) (hxyP : s(x, y) ∉ P)
    {t : V} (ht : t ∈ S) (htx : t ≠ x) (hty : t ≠ y) (htI : t ∉ I) : False := by
  have hxS : x ∈ S := h.inside hxyC x (Sym2.mem_mk_left _ _)
  have hyS : y ∈ S := h.inside hxyC y (Sym2.mem_mk_right _ _)
  have hIS : ∀ z ∈ I, z ∈ S := by
    intro z hz
    have : (edgesAt P z).Nonempty := by
      rw [← card_pos, hP.degI z hz]; omega
    obtain ⟨g, hg⟩ := this
    exact h.inside (hPC (mem_edgesAt.1 hg).1) z (mem_edgesAt.1 hg).2
  have hend : ∀ v, (v = x ∨ v = y) → edgesAt C v = insert s(x, y) (edgesAt P v) := by
    intro v hv
    have hvxy : v ∈ s(x, y) := by rcases hv with rfl | rfl <;> simp
    have hsub : insert s(x, y) (edgesAt P v) ⊆ edgesAt C v :=
      insert_subset (mem_edgesAt.2 ⟨hxyC, hvxy⟩) (edgesAt_mono hPC v)
    have hvS : v ∈ S := by rcases hv with rfl | rfl <;> assumption
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [h.card_edgesAt hvS, card_insert_of_not_mem (fun h => hxyP (mem_edgesAt.1 h).1)]
    rcases hv with rfl | rfl
    · rw [hP.degx]
    · rw [hP.degy]
  have hint : ∀ v ∈ I, edgesAt C v = edgesAt P v := by
    intro v hv
    refine (eq_of_subset_of_card_le (edgesAt_mono hPC v) ?_).symm
    rw [h.card_edgesAt (hIS v hv), hP.degI v hv]
  have hcl : ∀ v u, (v = x ∨ v = y ∨ v ∈ I) → s(v, u) ∈ C → (u = x ∨ u = y ∨ u ∈ I) := by
    intro v u hv hvu
    have hmem : s(v, u) ∈ edgesAt C v := mem_edgesAt.2 ⟨hvu, Sym2.mem_mk_left _ _⟩
    have hP' : s(v, u) ∈ P → (u = x ∨ u = y ∨ u ∈ I) := fun h =>
      hP.ends _ h u (Sym2.mem_mk_right _ _)
    rcases hv with hv | hv | hv
    · rw [hend v (Or.inl hv), mem_insert] at hmem
      rcases hmem with e | e
      · rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact hP' (mem_edgesAt.1 e).1
    · rw [hend v (Or.inr hv), mem_insert] at hmem
      rcases hmem with e | e
      · rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact hP' (mem_edgesAt.1 e).1
    · rw [hint v hv] at hmem
      exact hP' (mem_edgesAt.1 hmem).1
  rcases h.mem_of_closed (K := fun v => v = x ∨ v = y ∨ v ∈ I) hcl hxS (Or.inl rfl) ht with
    e | e | e
  · exact htx e
  · exact hty e
  · exact htI e

/-- **Two of three**, from a description of the edges at `v`. -/
theorem IsHC.two_of_three' (h : IsHC w S C) {v p q r : V} (hv : v ∈ S)
    (hn : ∀ t, s(v, t) ∈ edges w S → t = p ∨ t = q ∨ t = r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : Two3 (s(v, p) ∈ C) (s(v, q) ∈ C) (s(v, r) ∈ C) := by
  have hsub : edgesAt C v = ({s(v, p), s(v, q), s(v, r)} : Finset (Sym2 V)).filter (· ∈ C) := by
    ext g
    simp only [mem_edgesAt, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hgC, hvg⟩
      refine ⟨?_, hgC⟩
      have hsp := Sym2.other_spec hvg
      have hmem := hn _ (by rw [hsp]; exact h.subset hgC)
      rcases hmem with e | e | e
      · exact Or.inl (by rw [← hsp, e])
      · exact Or.inr (Or.inl (by rw [← hsp, e]))
      · exact Or.inr (Or.inr (by rw [← hsp, e]))
    · rintro ⟨hg, hgC⟩
      refine ⟨hgC, ?_⟩
      rcases hg with rfl | rfl | rfl <;> exact Sym2.mem_mk_left _ _
  have hcard := h.card_edgesAt hv
  rw [hsub] at hcard
  have h1 : s(v, p) ≠ s(v, q) := fun e => hpq (Sym2.congr_right.1 e)
  have h2 : s(v, p) ≠ s(v, r) := fun e => hpr (Sym2.congr_right.1 e)
  have h3 : s(v, q) ≠ s(v, r) := fun e => hqr (Sym2.congr_right.1 e)
  simp only [filter_insert, filter_singleton] at hcard
  unfold Two3
  by_cases a1 : s(v, p) ∈ C <;> by_cases a2 : s(v, q) ∈ C <;> by_cases a3 : s(v, r) ∈ C <;>
    simp_all [card_insert_of_not_mem]

end Local

/-! ### Edges after deleting a vertex or adding an edge -/

theorem mem_edges_erase {w : Sym2 V → ℕ} {S : Finset V} {u : V} {p : Sym2 V} :
    p ∈ edges w (S.erase u) ↔ p ∈ edges w S ∧ u ∉ p := by
  simp only [mem_edges, Finset.mem_sym2_iff, mem_erase]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun z hz => (h1 z hz).2, h2, h3⟩, fun hu => (h1 u hu).1 rfl⟩
  · rintro ⟨⟨h1, h2, h3⟩, hu⟩
    exact ⟨fun z hz => ⟨fun e => hu (e ▸ hz), h1 z hz⟩, h2, h3⟩

theorem mem_edges_addEdge {w : Sym2 V → ℕ} {S : Finset V} {x y : V} {p : Sym2 V} (hxy : x ≠ y)
    (hx : x ∈ S) (hy : y ∈ S) : p ∈ edges (addEdge w x y) S ↔ p ∈ edges w S ∨ p = s(x, y) := by
  constructor
  · intro hp
    by_cases e : p = s(x, y)
    · exact Or.inr e
    · left
      have := mem_edges.1 hp
      rw [addEdge_ne e] at this
      exact mem_edges.2 this
  · rintro (hp | rfl)
    · have := mem_edges.1 hp
      refine mem_edges.2 ⟨this.1, ?_, this.2.2⟩
      by_cases e : p = s(x, y)
      · rw [e, addEdge_self]; omega
      · rw [addEdge_ne e]; exact this.2.1
    · refine mk_mem_edges.2 ⟨hx, hy, ?_, hxy⟩
      rw [addEdge_self]; omega

theorem mem_edges_of_nbrs {w : Sym2 V → ℕ} {S : Finset V} {x y : V} (hx : x ∈ S)
    (hy : y ∈ nbrs w S x) : s(x, y) ∈ edges w S := by
  obtain ⟨hyx, hyS, hw⟩ := mem_nbrs.1 hy
  exact mk_mem_edges.2 ⟨hx, hyS, hw, Ne.symm hyx⟩

/-! ### Pattern sums with unit weights -/

section Patterns

variable {w : Sym2 V → ℕ} {S : Finset V}

theorem prod_eq_one_of_unit {P E : Finset (Sym2 V)} (hw : ∀ p ∈ P, w p = 1) :
    ∏ p ∈ P \ E, w p = 1 :=
  prod_eq_one fun p hp => hw p (mem_sdiff.1 hp).1

/-- Three patterns of unit weight. -/
theorem hcE_split3_unit (E P₁ P₂ P₃ : Finset (Sym2 V))
    (hex : ∀ C, IsHC w S C → E ⊆ C →
      (P₁ ⊆ C ∧ ¬ P₂ ⊆ C ∧ ¬ P₃ ⊆ C) ∨ (¬ P₁ ⊆ C ∧ P₂ ⊆ C ∧ ¬ P₃ ⊆ C) ∨
        (¬ P₁ ⊆ C ∧ ¬ P₂ ⊆ C ∧ P₃ ⊆ C))
    (hw₁ : ∀ p ∈ P₁, w p = 1) (hw₂ : ∀ p ∈ P₂, w p = 1) (hw₃ : ∀ p ∈ P₃, w p = 1) :
    hcE w S E = hcE w S (P₁ ∪ E) + hcE w S (P₂ ∪ E) + hcE w S (P₃ ∪ E) := by
  rw [hcE_split3 E P₁ P₂ P₃ hex, prod_eq_one_of_unit hw₁, prod_eq_one_of_unit hw₂,
    prod_eq_one_of_unit hw₃, one_mul, one_mul, one_mul]

/-- Pinned at a pair lying on the first two of three patterns. -/
theorem hcE_pin_two {e : Sym2 V} (P₁ P₂ P₃ : Finset (Sym2 V))
    (hex : ∀ C, IsHC w S C →
      (P₁ ⊆ C ∧ ¬ P₂ ⊆ C ∧ ¬ P₃ ⊆ C) ∨ (¬ P₁ ⊆ C ∧ P₂ ⊆ C ∧ ¬ P₃ ⊆ C) ∨
        (¬ P₁ ⊆ C ∧ ¬ P₂ ⊆ C ∧ P₃ ⊆ C))
    (hw₁ : ∀ p ∈ P₁, w p = 1) (hw₂ : ∀ p ∈ P₂, w p = 1) (hw₃ : ∀ p ∈ P₃, w p = 1)
    (h₁ : e ∈ P₁) (h₂ : e ∈ P₂) (h₃ : hcE w S (P₃ ∪ {e}) = 0) :
    hcE w S {e} = hcE w S P₁ + hcE w S P₂ := by
  rw [hcE_split3_unit {e} P₁ P₂ P₃ (fun C hC _ => hex C hC) hw₁ hw₂ hw₃, h₃, add_zero,
    union_eq_left.2 (singleton_subset_iff.2 h₁), union_eq_left.2 (singleton_subset_iff.2 h₂)]

/-- Reordering an exactly-one-of-three statement. -/
theorem ex3_rot {A B C : Prop} (h : (A ∧ ¬ B ∧ ¬ C) ∨ (¬ A ∧ B ∧ ¬ C) ∨ (¬ A ∧ ¬ B ∧ C)) :
    (B ∧ ¬ C ∧ ¬ A) ∨ (¬ B ∧ C ∧ ¬ A) ∨ (¬ B ∧ ¬ C ∧ A) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inr ⟨h2, h3, h1⟩)
  · exact Or.inl ⟨h2, h3, h1⟩
  · exact Or.inr (Or.inl ⟨h2, h3, h1⟩)

theorem ex3_swap {A B C : Prop} (h : (A ∧ ¬ B ∧ ¬ C) ∨ (¬ A ∧ B ∧ ¬ C) ∨ (¬ A ∧ ¬ B ∧ C)) :
    (A ∧ ¬ C ∧ ¬ B) ∨ (¬ A ∧ C ∧ ¬ B) ∨ (¬ A ∧ ¬ C ∧ B) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h3, h2⟩
  · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)

/-- Exactly one of six propositions holds. -/
def One6 (p₁ p₂ p₃ p₄ p₅ p₆ : Prop) : Prop :=
  (p₁ ∧ ¬ p₂ ∧ ¬ p₃ ∧ ¬ p₄ ∧ ¬ p₅ ∧ ¬ p₆) ∨ (¬ p₁ ∧ p₂ ∧ ¬ p₃ ∧ ¬ p₄ ∧ ¬ p₅ ∧ ¬ p₆) ∨
    (¬ p₁ ∧ ¬ p₂ ∧ p₃ ∧ ¬ p₄ ∧ ¬ p₅ ∧ ¬ p₆) ∨ (¬ p₁ ∧ ¬ p₂ ∧ ¬ p₃ ∧ p₄ ∧ ¬ p₅ ∧ ¬ p₆) ∨
    (¬ p₁ ∧ ¬ p₂ ∧ ¬ p₃ ∧ ¬ p₄ ∧ p₅ ∧ ¬ p₆) ∨ (¬ p₁ ∧ ¬ p₂ ∧ ¬ p₃ ∧ ¬ p₄ ∧ ¬ p₅ ∧ p₆)

theorem sum_eq_filter6 {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M)
    (p₁ p₂ p₃ p₄ p₅ p₆ : α → Prop) [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃]
    [DecidablePred p₄] [DecidablePred p₅] [DecidablePred p₆]
    (h : ∀ x ∈ s, One6 (p₁ x) (p₂ x) (p₃ x) (p₄ x) (p₅ x) (p₆ x)) :
    ∑ x ∈ s, f x = ∑ x ∈ s.filter p₁, f x + ∑ x ∈ s.filter p₂, f x + ∑ x ∈ s.filter p₃, f x +
      ∑ x ∈ s.filter p₄, f x + ∑ x ∈ s.filter p₅, f x + ∑ x ∈ s.filter p₆, f x := by
  rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter, sum_filter, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rcases h x hx with ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ |
    ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ |
    ⟨a1, a2, a3, a4, a5, a6⟩ <;> simp [a1, a2, a3, a4, a5, a6]

/-- Six patterns of unit weight. -/
theorem hcE_split6_unit (E P₁ P₂ P₃ P₄ P₅ P₆ : Finset (Sym2 V))
    (hex : ∀ C, IsHC w S C → E ⊆ C →
      One6 (P₁ ⊆ C) (P₂ ⊆ C) (P₃ ⊆ C) (P₄ ⊆ C) (P₅ ⊆ C) (P₆ ⊆ C))
    (hw₁ : ∀ p ∈ P₁, w p = 1) (hw₂ : ∀ p ∈ P₂, w p = 1) (hw₃ : ∀ p ∈ P₃, w p = 1)
    (hw₄ : ∀ p ∈ P₄, w p = 1) (hw₅ : ∀ p ∈ P₅, w p = 1) (hw₆ : ∀ p ∈ P₆, w p = 1) :
    hcE w S E = hcE w S (P₁ ∪ E) + hcE w S (P₂ ∪ E) + hcE w S (P₃ ∪ E) + hcE w S (P₄ ∪ E) +
      hcE w S (P₅ ∪ E) + hcE w S (P₆ ∪ E) := by
  have key : ∀ P : Finset (Sym2 V), (∀ p ∈ P, w p = 1) →
      hcE w S (P ∪ E) = ∑ C ∈ ((hcSet w S).filter (E ⊆ ·)).filter (P ⊆ ·), ∏ p ∈ C \ E, w p := by
    intro P hP
    rw [sum_filter_sub_eq, prod_eq_one_of_unit hP, one_mul]
  rw [key P₁ hw₁, key P₂ hw₂, key P₃ hw₃, key P₄ hw₄, key P₅ hw₅, key P₆ hw₆, hcE]
  exact sum_eq_filter6 _ _ _ _ _ _ _ _ fun C hC =>
    hex C (mem_hcSet.1 (mem_filter.1 hC).1) (mem_filter.1 hC).2

theorem hcE_union_single_of_mem {P : Finset (Sym2 V)} {e : Sym2 V} (h : e ∈ P) :
    hcE w S (P ∪ {e}) = hcE w S P := by
  rw [union_eq_left.2 (singleton_subset_iff.2 h)]

end Patterns

/-! ### The swap -/

/-- The data of a path swap: `(w, O ∪ I)` with a path `P` and `(w', O ∪ I')` with a path `P'`, both
from `x` to `y`, agreeing on the pairs inside `O` other than those of `P, P'`. -/
structure SwapHyp (w w' : Sym2 V → ℕ) (O I I' : Finset V) (P P' : Finset (Sym2 V)) (x y : V) :
    Prop where
  hP : IsPathOf P x y I
  hP' : IsPathOf P' x y I'
  hOI : Disjoint O I
  hOI' : Disjoint O I'
  hx : x ∈ O
  hy : y ∈ O
  hPe : P ⊆ edges w (O ∪ I)
  hP'e : P' ⊆ edges w' (O ∪ I')
  hw : ∀ p, (∀ z ∈ p, z ∈ O) → p ∉ P → p ∉ P' → w' p = w p

namespace SwapHyp

variable {w w' : Sym2 V → ℕ} {O I I' : Finset V} {P P' : Finset (Sym2 V)} {x y : V}
  (H : SwapHyp w w' O I I' P P' x y)
include H

theorem symm : SwapHyp w' w O I' I P' P x y :=
  ⟨H.hP', H.hP, H.hOI', H.hOI, H.hx, H.hy, H.hP'e, H.hPe,
    fun p hp h1 h2 => (H.hw p hp h2 h1).symm⟩

/-- In a Hamilton cycle `D ∪ P`, the pairs of `D` lie inside `O`. -/
theorem inside {D : Finset (Sym2 V)} (hDP : Disjoint D P) (h : IsHC w (O ∪ I) (D ∪ P)) :
    ∀ p ∈ D, ∀ z ∈ p, z ∈ O := by
  intro p hp z hz
  rcases mem_union.1 (h.inside (mem_union_left _ hp) z hz) with hzO | hzI
  · exact hzO
  · exfalso
    have hsub : insert p (edgesAt P z) ⊆ edgesAt (D ∪ P) z := by
      rw [edgesAt_union]
      exact insert_subset (mem_union_left _ (mem_edgesAt.2 ⟨hp, hz⟩)) subset_union_right
    have hpP : p ∉ edgesAt P z := fun h' => disjoint_left.1 hDP hp (mem_edgesAt.1 h').1
    have := card_le_card hsub
    rw [card_insert_of_not_mem hpP, H.hP.degI z hzI, h.card_edgesAt (mem_union_right _ hzI)] at this
    omega

/-- **The swap.** -/
theorem isHC {D : Finset (Sym2 V)} (hDP : Disjoint D P) (hDP' : Disjoint D P')
    (h : IsHC w (O ∪ I) (D ∪ P)) : IsHC w' (O ∪ I') (D ∪ P') := by
  have hin := H.inside hDP h
  -- pairs
  have hsub : D ∪ P' ⊆ edges w' (O ∪ I') := by
    intro p hp
    rcases mem_union.1 hp with hpD | hpP'
    · have he := mem_edges.1 (h.subset (mem_union_left _ hpD))
      refine mem_edges.2 ⟨?_, ?_, he.2.2⟩
      · rw [Finset.mem_sym2_iff]
        exact fun z hz => mem_union_left _ (hin p hpD z hz)
      · rw [H.hw p (hin p hpD) (disjoint_left.1 hDP hpD) (disjoint_left.1 hDP' hpD)]
        exact he.2.1
    · exact H.hP'e hpP'
  -- degrees
  have hdeg : ∀ v ∈ O ∪ I', (edgesAt (D ∪ P') v).card = 2 := by
    intro v hv
    rw [edgesAt_union, card_union_of_disjoint (edgesAt_disjoint hDP' v)]
    rcases mem_union.1 hv with hvO | hvI'
    · have h2 := h.card_edgesAt (mem_union_left _ hvO)
      rw [edgesAt_union, card_union_of_disjoint (edgesAt_disjoint hDP v)] at h2
      have : (edgesAt P' v).card = (edgesAt P v).card := by
        by_cases hvx : v = x
        · rw [hvx, H.hP.degx, H.hP'.degx]
        by_cases hvy : v = y
        · rw [hvy, H.hP.degy, H.hP'.degy]
        rw [H.hP.edgesAt_eq_empty hvx hvy (disjoint_left.1 H.hOI hvO),
          H.hP'.edgesAt_eq_empty hvx hvy (disjoint_left.1 H.hOI' hvO)]
      omega
    · have hvO : v ∉ O := fun hvO => disjoint_left.1 H.hOI' hvO hvI'
      have : edgesAt D v = ∅ := by
        ext p
        simp only [mem_edgesAt, Finset.not_mem_empty, iff_false, not_and]
        exact fun hp hvp => hvO (hin p hp v hvp)
      rw [this, card_empty, zero_add, H.hP'.degI v hvI']
  refine ⟨hsub, ⟨x, mem_union_left _ H.hx⟩, fun v hv => ?_, ?_⟩
  · rw [card_cnbr_eq (fun p hp => edges_inside (hsub hp))]
    exact hdeg v hv
  -- connectivity: everything is joined to `x`
  have hxy' : Relation.ReflTransGen (fun a b => s(a, b) ∈ D ∪ P') x y :=
    rtg_mono_set subset_union_right H.hP'.reachy
  have hO : ∀ a ∈ O, ∀ b ∈ O, Relation.ReflTransGen (fun a b => s(a, b) ∈ D ∪ P') a b := by
    intro a ha b hb
    have hab := h.conn (mem_union_left _ ha) (mem_union_left _ hb)
    have hc := rtg_contract (r := fun a b => s(a, b) ∈ D ∪ P) (R := (· ∈ I)) (x := x) (y := y)
      (fun c d hcd hc hd => by
        rcases mem_union.1 hcd with hD | hP
        · exact absurd (hin _ hD d (Sym2.mem_mk_right c d)) (disjoint_right.1 H.hOI hd)
        · rcases H.hP.ends _ hP c (Sym2.mem_mk_left c d) with e | e | e
          · exact Or.inl e
          · exact Or.inr e
          · exact absurd e hc)
      (fun c d hcd hc hd => by
        rcases mem_union.1 hcd with hD | hP
        · exact absurd (hin _ hD c (Sym2.mem_mk_left c d)) (disjoint_right.1 H.hOI hc)
        · rcases H.hP.ends _ hP d (Sym2.mem_mk_right c d) with e | e | e
          · exact Or.inl e
          · exact Or.inr e
          · exact absurd e hd)
      (disjoint_left.1 H.hOI ha) (disjoint_left.1 H.hOI hb) hab
    refine rtg_of_steps (fun c d hcd => ?_) hc
    rcases hcd with ⟨hcdC, hc, hd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases mem_union.1 hcdC with hD | hP
      · exact Relation.ReflTransGen.single (mem_union_left _ hD)
      · have := H.hP.eq_of_ends hP (fun z hz => by
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact hc
          · exact hd)
        rcases Sym2.eq_iff.1 this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy'
        · exact rtg_symm hxy'
    · exact hxy'
    · exact rtg_symm hxy'
  have hall : ∀ a ∈ O ∪ I', Relation.ReflTransGen (fun a b => s(a, b) ∈ D ∪ P') x a := by
    intro a ha
    rcases mem_union.1 ha with haO | haI'
    · exact hO x H.hx a haO
    · exact rtg_mono_set subset_union_right (H.hP'.reachI a haI')
  intro a ha b hb
  exact (rtg_symm (hall a ha)).trans (hall b hb)

/-- A pair of `P'` all of whose ends lie in `O` is `s(x, y)`. -/
theorem eq_xy_of_inside {p : Sym2 V} (hp : p ∈ P') (hpO : ∀ z ∈ p, z ∈ O) : p = s(x, y) :=
  H.hP'.eq_of_ends hp fun z hz hzI => disjoint_left.1 H.hOI' (hpO z hz) hzI

/-- **No old pair is a new pair, when the new path has an interior vertex.** -/
theorem disj_of_nonempty (hne : I'.Nonempty) :
    ∀ C, IsHC w (O ∪ I) C → P ⊆ C → Disjoint (C \ P) P' := by
  intro C hC hPC
  rw [disjoint_left]
  intro p hpD hpP'
  have hC' : IsHC w (O ∪ I) ((C \ P) ∪ P) := by rwa [sdiff_union_of_subset hPC]
  have hpO := H.inside sdiff_disjoint hC' p hpD
  have hpxy := H.eq_xy_of_inside hpP' hpO
  subst hpxy
  -- then `{x, y}` is closed along `P'`, but `x` reaches the interior of `P'`
  have hx1 : edgesAt P' x = {s(x, y)} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.2 (mem_edgesAt.2 ⟨hpP', Sym2.mem_mk_left _ _⟩))
      (by rw [H.hP'.degx, card_singleton])).symm
  have hy1 : edgesAt P' y = {s(x, y)} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.2 (mem_edgesAt.2 ⟨hpP', Sym2.mem_mk_right _ _⟩))
      (by rw [H.hP'.degy, card_singleton])).symm
  obtain ⟨z, hz⟩ := hne
  have key : ∀ t, Relation.ReflTransGen (fun a b => s(a, b) ∈ P') x t → t = x ∨ t = y := by
    intro t ht
    induction ht with
    | refl => exact Or.inl rfl
    | @tail c d _ hcd ih =>
      rcases ih with rfl | rfl
      · have : s(c, d) ∈ edgesAt P' c := mem_edgesAt.2 ⟨hcd, Sym2.mem_mk_left _ _⟩
        rw [hx1, mem_singleton] at this
        rcases Sym2.eq_iff.1 this with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have : s(c, d) ∈ edgesAt P' c := mem_edgesAt.2 ⟨hcd, Sym2.mem_mk_left _ _⟩
        rw [hy1, mem_singleton] at this
        rcases Sym2.eq_iff.1 this with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
  rcases key z (H.hP'.reachI z hz) with rfl | rfl
  · exact H.hP'.xI hz
  · exact H.hP'.yI hz

/-- **No old pair is a new pair, when `O` has a vertex other than `x, y`** (otherwise `P + xy`
would be a short cycle inside the Hamilton cycle). -/
theorem disj_of_third {t : V} (ht : t ∈ O) (htx : t ≠ x) (hty : t ≠ y) :
    ∀ C, IsHC w (O ∪ I) C → P ⊆ C → Disjoint (C \ P) P' := by
  intro C hC hPC
  rw [disjoint_left]
  intro p hpD hpP'
  have hC' : IsHC w (O ∪ I) ((C \ P) ∪ P) := by rwa [sdiff_union_of_subset hPC]
  have hpO := H.inside sdiff_disjoint hC' p hpD
  have hpxy := H.eq_xy_of_inside hpP' hpO
  subst hpxy
  obtain ⟨hxyC, hxyP⟩ := mem_sdiff.1 hpD
  -- the vertex set of `P + xy` is closed along `C`
  have hend : ∀ v, (v = x ∨ v = y) → edgesAt C v = insert s(x, y) (edgesAt P v) := by
    intro v hv
    have hvxy : v ∈ s(x, y) := by rcases hv with rfl | rfl <;> simp
    have hsub : insert s(x, y) (edgesAt P v) ⊆ edgesAt C v :=
      insert_subset (mem_edgesAt.2 ⟨hxyC, hvxy⟩) (edgesAt_mono hPC v)
    have hvS : v ∈ O ∪ I := by
      rcases hv with rfl | rfl
      · exact mem_union_left _ H.hx
      · exact mem_union_left _ H.hy
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [hC.card_edgesAt hvS, card_insert_of_not_mem (fun h => hxyP (mem_edgesAt.1 h).1)]
    rcases hv with rfl | rfl
    · rw [H.hP.degx]
    · rw [H.hP.degy]
  have hint : ∀ v ∈ I, edgesAt C v = edgesAt P v := by
    intro v hv
    refine (eq_of_subset_of_card_le (edgesAt_mono hPC v) ?_).symm
    rw [hC.card_edgesAt (mem_union_right _ hv), H.hP.degI v hv]
  have hcl : ∀ v u, (v = x ∨ v = y ∨ v ∈ I) → s(v, u) ∈ C → (u = x ∨ u = y ∨ u ∈ I) := by
    intro v u hv hvu
    have hmem : s(v, u) ∈ edgesAt C v := mem_edgesAt.2 ⟨hvu, Sym2.mem_mk_left _ _⟩
    have hP' : s(v, u) ∈ P → (u = x ∨ u = y ∨ u ∈ I) := fun h =>
      H.hP.ends _ h u (Sym2.mem_mk_right _ _)
    rcases hv with hv | hv | hv
    · rw [hend v (Or.inl hv), mem_insert] at hmem
      rcases hmem with e | e
      · rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact hP' (mem_edgesAt.1 e).1
    · rw [hend v (Or.inr hv), mem_insert] at hmem
      rcases hmem with e | e
      · rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact hP' (mem_edgesAt.1 e).1
    · rw [hint v hv] at hmem
      exact hP' (mem_edgesAt.1 hmem).1
  have := hC.mem_of_closed (K := fun v => v = x ∨ v = y ∨ v ∈ I) hcl
    (mem_union_left _ H.hx) (Or.inl rfl) (mem_union_left _ ht)
  rcases this with e | e | e
  · exact htx e
  · exact hty e
  · exact disjoint_left.1 H.hOI ht e

/-- **The swap count.** For a set `E` of pinned pairs disjoint from `P` and `P'`,
`hcE w (O ∪ I) (P ∪ E) = hcE w' (O ∪ I') (P' ∪ E)`. -/
theorem hcE_eq (h1 : ∀ C, IsHC w (O ∪ I) C → P ⊆ C → Disjoint (C \ P) P')
    (h2 : ∀ C, IsHC w' (O ∪ I') C → P' ⊆ C → Disjoint (C \ P') P) {E : Finset (Sym2 V)}
    (hEP : Disjoint E P) (hEP' : Disjoint E P') :
    hcE w (O ∪ I) (P ∪ E) = hcE w' (O ∪ I') (P' ∪ E) := by
  rw [hcE, hcE]
  have fwd : ∀ (w w' : Sym2 V → ℕ) (I I' : Finset V) (P P' : Finset (Sym2 V)),
      SwapHyp w w' O I I' P P' x y →
      (∀ C, IsHC w (O ∪ I) C → P ⊆ C → Disjoint (C \ P) P') → Disjoint E P → Disjoint E P' →
      ∀ C ∈ (hcSet w (O ∪ I)).filter (P ∪ E ⊆ ·),
        (C \ P) ∪ P' ∈ (hcSet w' (O ∪ I')).filter (P' ∪ E ⊆ ·) := by
    intro w w' I I' P P' H h1 hEP hEP' C hC
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    have hCh := mem_hcSet.1 hC1
    have hPC : P ⊆ C := (union_subset_iff.1 hC2).1
    have hEC : E ⊆ C := (union_subset_iff.1 hC2).2
    have hC' : IsHC w (O ∪ I) ((C \ P) ∪ P) := by rwa [sdiff_union_of_subset hPC]
    refine mem_filter.2 ⟨mem_hcSet.2 (H.isHC sdiff_disjoint (h1 C hCh hPC) hC'), ?_⟩
    refine union_subset subset_union_right fun p hp => mem_union_left _ (mem_sdiff.2 ⟨hEC hp, ?_⟩)
    exact disjoint_left.1 hEP hp
  have inv : ∀ (P P' : Finset (Sym2 V)) (C : Finset (Sym2 V)), P ⊆ C →
      Disjoint (C \ P) P' → ((C \ P) ∪ P') \ P' ∪ P = C := by
    intro P P' C hPC hd
    rw [union_sdiff_cancel_right hd, sdiff_union_of_subset hPC]
  refine sum_nbij' (fun C => (C \ P) ∪ P') (fun C => (C \ P') ∪ P)
    (fwd w w' I I' P P' H h1 hEP hEP') (fwd w' w I' I P' P H.symm h2 hEP' hEP) ?_ ?_ ?_
  · intro C hC
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    have hPC : P ⊆ C := (union_subset_iff.1 hC2).1
    exact inv P P' C hPC (h1 C (mem_hcSet.1 hC1) hPC)
  · intro C hC
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    have hPC : P' ⊆ C := (union_subset_iff.1 hC2).1
    exact inv P' P C hPC (h2 C (mem_hcSet.1 hC1) hPC)
  · intro C hC
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    have hCh := mem_hcSet.1 hC1
    have hPC : P ⊆ C := (union_subset_iff.1 hC2).1
    have hd := h1 C hCh hPC
    have hC' : IsHC w (O ∪ I) ((C \ P) ∪ P) := by rwa [sdiff_union_of_subset hPC]
    have hin := H.inside sdiff_disjoint hC'
    have hset : ((C \ P) ∪ P') \ (P' ∪ E) = C \ (P ∪ E) := by
      ext p
      simp only [mem_sdiff, mem_union, not_or]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · exact ⟨h.1, h.2, h2⟩
        · exact absurd h h1
      · rintro ⟨hC, hP, hE⟩
        exact ⟨Or.inl ⟨hC, hP⟩, fun h => disjoint_left.1 hd (mem_sdiff.2 ⟨hC, hP⟩) h, hE⟩
    rw [hset]
    refine prod_congr rfl fun p hp => ?_
    have hpD : p ∈ C \ P := mem_sdiff.2 ⟨(mem_sdiff.1 hp).1, fun h => (mem_sdiff.1 hp).2
      (mem_union_left _ h)⟩
    exact (H.hw p (hin p hpD) (mem_sdiff.1 hpD).2 (disjoint_left.1 hd hpD)).symm

end SwapHyp

/-- **Contracting a path to a new edge.** If `P` is a path from `x` to `y` with nonempty interior
`I`, and some vertex `t ≠ x, y` lies outside the path, then the Hamilton cycles of `(w, O ∪ I)`
through `P` correspond to those of `(w + xy, O)` through the new copy of `xy`. -/
theorem hcE_contract {w : Sym2 V → ℕ} {O I : Finset V} {P : Finset (Sym2 V)} {x y t : V}
    (hP : IsPathOf P x y I) (hI : I.Nonempty) (hOI : Disjoint O I) (hx : x ∈ O) (hy : y ∈ O)
    (ht : t ∈ O) (htx : t ≠ x) (hty : t ≠ y) (hPe : P ⊆ edges w (O ∪ I))
    {E : Finset (Sym2 V)} (hEP : Disjoint E P) (hExy : s(x, y) ∉ E) :
    hcE w (O ∪ I) (P ∪ E) = hcE (addEdge w x y) O ({s(x, y)} ∪ E) := by
  have H : SwapHyp w (addEdge w x y) O I ∅ P {s(x, y)} x y := by
    refine ⟨hP, IsPathOf.single hP.ne, hOI, disjoint_empty_right _, hx, hy, hPe, ?_, ?_⟩
    · intro p hp
      rw [mem_singleton] at hp
      subst hp
      rw [union_empty]
      exact mk_mem_edges.2 ⟨hx, hy, by rw [addEdge_self]; omega, hP.ne⟩
    · intro p _ _ hp
      exact addEdge_ne fun e => hp (mem_singleton.2 e)
  have := H.hcE_eq (H.disj_of_third ht htx hty) (H.symm.disj_of_nonempty hI) hEP
    (disjoint_singleton_right.2 hExy)
  rwa [union_empty] at this

end Eppstein
