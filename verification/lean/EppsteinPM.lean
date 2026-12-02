import EppsteinPotential
import EppsteinCut

/-!
# Perfect matchings in the proof layer (Milestone 4)

Theorem B (`proof.md` Part A, paper §2) is an induction over subcubic graphs `(w, S)` in which
only vertex sets change: the children are `(w, S \ T)` and the components are `(w, K)` with
`K ⊆ S`. The edge function `w` stays fixed, and only `w p ≠ 0` matters (`pm` counts the perfect
matchings of the underlying simple graph). This file gives the perfect-matching framework.

* **Vertex expansion** (`pm_expand`): `pm(S) = ∑_{y ∼ x} pm(S − x − y)` for `x ∈ S`, from the
  bijection `M ↦ (partner of x, M − xy)` (`pmSet_expand`). Forced edges (`pm_leaf`):
  a vertex with one neighbour `u` gives `pm(S) = pm(S − z − u)`.
* **Parity** (`pm_odd`, Case 0): `pm(S) = 0` when `|S|` is odd. **Handshake**
  (`IsPM.two_mul_card`, `sum_card_nbrs`): a perfect matching has `|S|/2` edges, and the degrees sum
  to `2e`.
* **Unions without edges between them** (`pm_union`, `kk_union`, `phi_union`), and products over
  families of such parts (`pm_biUnion`, `phi_biUnion`).
* **Components** (`GAdj`, `GReach`, `GConn`, `compOf`, `comps`): they partition `S`
  (`comps_biUnion`), are pairwise disjoint with no edges between them (`comps_disjoint`,
  `comps_noEdge`) and connected (`gconn_of_mem_comps`). Hence `pm` and `φ` are products over the
  components (`pm_eq_prod_comps`, `phi_eq_prod_comps`), `φ(∅) = 1` (`phi_empty`), and an odd
  component gives `0` (`pm_eq_zero_of_odd_comp`).
* **Degree at most 2** (`pm_le_of_deg_le_two`): in a connected graph of maximum degree 2 a perfect
  matching is determined by the partner of one vertex, so `pm ≤ deg(x)`. For a cycle `C_m`
  (`pm_cycle`): `pm ≤ 2`, `pm = 0` for odd `m`, and `φ(C_{2j}) ≤ 2α^{−j}` (`phi_cycle_le`).
* **Edge counts** (`card_edges_erase`, `kk_erase`): deleting `v` removes `deg(v)` edges, so
  `k(S) = k(S − v) + deg(v) − 1/2`.
* **The class `𝒢_g`** (`InClass g w S`): connected, maximum degree at most 3, girth at least `g`
  (`GirthGe`: no cycle `IsCycleL` with fewer than `g` vertices), and minimum degree at most 2.
  **Children** (`child_comp_mem`): if `H ∈ 𝒢_g` and `∅ ≠ T ⊆ S`, every component of `H − T` is in
  `𝒢_g` (it is `K₁` or has a vertex adjacent to `T`).
* **Integer tests for graphs** (`phi_le_invAlpha_iff`, `phi_le_invAlphaSq_iff`, `phi_le_beta7_iff`):
  `φ(X) ≤ α^{−1} ↔ 2·pm³ ≤ 2^(e − v/2)` and likewise for `α^{−2}` and `0.529`, with no side
  condition (natural subtraction; odd orders and `e < v/2` give `pm = 0`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ}

/-! ### Edges, neighbours and subsets -/

theorem edges_subset_of_subset {S' S : Finset V} (h : S' ⊆ S) : edges w S' ⊆ edges w S := by
  intro p hp
  rw [mem_edges] at hp ⊢
  exact ⟨Finset.sym2_mono h hp.1, hp.2⟩

theorem edges_empty_eq : edges w (∅ : Finset V) = ∅ := by
  ext p
  simp only [mem_edges, Finset.sym2_empty, Finset.not_mem_empty, false_and]

theorem mem_nbrs_iff_mem_edges {S : Finset V} {x y : V} (hx : x ∈ S) :
    y ∈ nbrs w S x ↔ s(x, y) ∈ edges w S := by
  rw [mem_nbrs, mk_mem_edges]
  constructor
  · rintro ⟨hne, hy, hw⟩
    exact ⟨hx, hy, hw, Ne.symm hne⟩
  · rintro ⟨-, hy, hw, hne⟩
    exact ⟨Ne.symm hne, hy, hw⟩

theorem nbrs_symm' {S : Finset V} {x y : V} (hx : x ∈ S) (h : y ∈ nbrs w S x) :
    x ∈ nbrs w S y := by
  rw [mem_nbrs] at h ⊢
  exact ⟨Ne.symm h.1, hx, by rw [Sym2.eq_swap]; exact h.2.2⟩

theorem nbrs_sdiff_eq {S A : Finset V} (v : V) : nbrs w (S \ A) v = nbrs w S v \ A := by
  ext t
  simp only [mem_nbrs, mem_sdiff]
  tauto

theorem nbrs_erase_eq {S : Finset V} (a v : V) : nbrs w (S.erase a) v = (nbrs w S v).erase a := by
  ext t
  simp only [mem_nbrs, mem_erase]
  tauto

theorem nbrs_subset_of_subset {S' S : Finset V} (h : S' ⊆ S) (v : V) :
    nbrs w S' v ⊆ nbrs w S v := by
  intro t ht
  rw [mem_nbrs] at ht ⊢
  exact ⟨ht.1, h ht.2.1, ht.2.2⟩

theorem nbrs_subset_self {S : Finset V} (v : V) : nbrs w S v ⊆ S := fun _ ht => (mem_nbrs.1 ht).2.1

theorem not_mem_nbrs_self {S : Finset V} (v : V) : v ∉ nbrs w S v := fun h => (mem_nbrs.1 h).1 rfl

/-- The neighbours of `v` are the `(edges w S)`-neighbours of `v`. -/
theorem cnbr_edges_eq {S : Finset V} {v : V} (hv : v ∈ S) :
    cnbr (edges w S) S v = nbrs w S v := by
  ext t
  rw [mem_filter, mem_nbrs_iff_mem_edges hv]
  exact ⟨fun h => h.2, fun h => ⟨(mk_mem_edges.1 h).2.1, h⟩⟩

/-- The number of edges at `v` is the number of neighbours of `v`. -/
theorem card_edgesAt_edges {S : Finset V} {v : V} (hv : v ∈ S) :
    (edgesAt (edges w S) v).card = (nbrs w S v).card := by
  rw [← card_cnbr_eq (fun p hp => edges_inside hp) v, cnbr_edges_eq hv]

/-- **Deleting a vertex** removes exactly its `deg(v)` edges. -/
theorem card_edges_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    (edges w S).card = (edges w (S.erase v)).card + (nbrs w S v).card := by
  have h1 : edges w (S.erase v) = (edges w S).filter fun p => v ∉ p := by
    ext p
    simp only [mem_filter, mem_edges, Finset.mem_sym2_iff, mem_erase]
    constructor
    · rintro ⟨h, h2, h3⟩
      exact ⟨⟨fun a ha => (h a ha).2, h2, h3⟩, fun hvp => (h v hvp).1 rfl⟩
    · rintro ⟨⟨h, h2, h3⟩, hvp⟩
      exact ⟨fun a ha => ⟨fun e => hvp (e ▸ ha), h a ha⟩, h2, h3⟩
  have h2 : (edges w S).filter (fun p => v ∈ p) = edgesAt (edges w S) v := rfl
  rw [h1, ← card_edgesAt_edges hv, ← h2]
  have := filter_card_add_filter_neg_card_eq_card (s := edges w S) (fun p => v ∈ p)
  omega

/-- **Handshake** for a set of pairs inside `S`: `∑_{v ∈ S} #(pairs at v) = 2·#pairs`. -/
theorem sum_card_edgesAt_inside {S : Finset V} {C : Finset (Sym2 V)} (hC : C ⊆ edges w S) :
    ∑ v ∈ S, (edgesAt C v).card = 2 * C.card := by
  rw [sum_card_edgesAt, card_eq_sum_ones, mul_sum, mul_one]
  refine sum_congr rfl fun p hp => ?_
  have hpE := hC hp
  induction p using Sym2.ind with
  | h a b =>
    obtain ⟨ha, hb, -, hab⟩ := mk_mem_edges.1 hpE
    rw [card_filter_mk S hab, if_pos ha, if_pos hb]

/-- **Handshake**: the degrees sum to `2e`. -/
theorem sum_card_nbrs (S : Finset V) : ∑ v ∈ S, (nbrs w S v).card = 2 * (edges w S).card := by
  rw [← sum_card_edgesAt_inside (subset_refl (edges w S))]
  exact sum_congr rfl fun v hv => (card_edgesAt_edges hv).symm

/-- `k(S) = k(S − v) + deg(v) − 1/2`. -/
theorem kk_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    kk w S = kk w (S.erase v) + (nbrs w S v).card - 1 / 2 := by
  have h1 := card_edges_erase (w := w) hv
  have h2 := card_erase_add_one hv
  unfold kk
  have h1' : ((edges w S).card : ℝ) = (edges w (S.erase v)).card + (nbrs w S v).card := by
    exact_mod_cast h1
  have h2' : ((S.erase v).card : ℝ) + 1 = S.card := by exact_mod_cast h2
  rw [h1', ← h2']
  ring

/-! ### Perfect matchings -/

/-- A perfect matching in terms of the pairs at each vertex. -/
theorem isPM_iff_edgesAt {S : Finset V} {M : Finset (Sym2 V)} :
    IsPM w S M ↔ M ⊆ edges w S ∧ ∀ v ∈ S, (edgesAt M v).card = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    rw [← card_cnbr_eq (fun p hp => edges_inside (h1 hp)) v]
    exact h2 v hv
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    have e := card_cnbr_eq (fun p hp => edges_inside (h1 hp)) v
    change (cnbr M S v).card = 1
    rw [e]
    exact h2 v hv

theorem mem_pmSet {S : Finset V} {M : Finset (Sym2 V)} : M ∈ pmSet w S ↔ IsPM w S M := by
  rw [pmSet, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- A pair of a perfect matching of `S` lies inside `S`. -/
theorem IsPM.inside {S : Finset V} {M : Finset (Sym2 V)} (h : IsPM w S M) {p : Sym2 V}
    (hp : p ∈ M) : ∀ z ∈ p, z ∈ S := edges_inside (h.1 hp)

/-- A perfect matching of `S` has no pair at a vertex outside `S`. -/
theorem IsPM.not_mem_of_not_mem {S : Finset V} {M : Finset (Sym2 V)} (h : IsPM w S M) {x y : V}
    (hx : x ∉ S) : s(x, y) ∉ M := fun hm => hx (h.inside hm x (Sym2.mem_mk_left x y))

/-- Two pairs of a perfect matching at the same vertex are equal. -/
theorem IsPM.eq_of_mem {S : Finset V} {M : Finset (Sym2 V)} (h : IsPM w S M) {v : V} (hv : v ∈ S)
    {p q : Sym2 V} (hp : p ∈ M) (hvp : v ∈ p) (hq : q ∈ M) (hvq : v ∈ q) : p = q := by
  have := (isPM_iff_edgesAt.1 h).2 v hv
  exact card_le_one.1 this.le p (mem_edgesAt.2 ⟨hp, hvp⟩) q (mem_edgesAt.2 ⟨hq, hvq⟩)

/-- Every vertex has a partner. -/
theorem IsPM.exists_partner {S : Finset V} {M : Finset (Sym2 V)} (h : IsPM w S M) {x : V}
    (hx : x ∈ S) : ∃ y ∈ nbrs w S x, s(x, y) ∈ M := by
  obtain ⟨p, hp⟩ := card_eq_one.1 ((isPM_iff_edgesAt.1 h).2 x hx)
  have hpM : p ∈ edgesAt M x := hp ▸ mem_singleton_self p
  obtain ⟨hpM', hxp⟩ := mem_edgesAt.1 hpM
  refine ⟨Sym2.Mem.other hxp, ?_, by rw [Sym2.other_spec hxp]; exact hpM'⟩
  rw [mem_nbrs_iff_mem_edges hx, Sym2.other_spec hxp]
  exact h.1 hpM'

/-- The partner of a vertex is unique. -/
theorem IsPM.partner_unique {S : Finset V} {M : Finset (Sym2 V)} (h : IsPM w S M) {x y₁ y₂ : V}
    (hx : x ∈ S) (h₁ : s(x, y₁) ∈ M) (h₂ : s(x, y₂) ∈ M) : y₁ = y₂ :=
  Sym2.congr_right.1 (h.eq_of_mem hx h₁ (Sym2.mem_mk_left _ _) h₂ (Sym2.mem_mk_left _ _))

/-- Removing the pair `xy` from a perfect matching of `S` gives one of `S − x − y`. -/
theorem IsPM.erase_pair {S : Finset V} {M : Finset (Sym2 V)} (h : IsPM w S M) {x y : V}
    (hxy : s(x, y) ∈ M) : IsPM w ((S.erase x).erase y) (M.erase s(x, y)) := by
  have hxS : x ∈ S := h.inside hxy x (Sym2.mem_mk_left x y)
  have hyS : y ∈ S := h.inside hxy y (Sym2.mem_mk_right x y)
  rw [isPM_iff_edgesAt]
  refine ⟨fun r hr => ?_, fun v hv => ?_⟩
  · obtain ⟨hrne, hrM⟩ := mem_erase.1 hr
    have hrE := h.1 hrM
    have hx' : x ∉ r := fun hxr =>
      hrne (h.eq_of_mem hxS hrM hxr hxy (Sym2.mem_mk_left x y))
    have hy' : y ∉ r := fun hyr =>
      hrne (h.eq_of_mem hyS hrM hyr hxy (Sym2.mem_mk_right x y))
    rw [mem_edges] at hrE ⊢
    refine ⟨Finset.mem_sym2_iff.2 fun z hz => ?_, hrE.2⟩
    refine mem_erase.2 ⟨fun e => hy' (e ▸ hz), mem_erase.2 ⟨fun e => hx' (e ▸ hz), ?_⟩⟩
    exact Finset.mem_sym2_iff.1 hrE.1 z hz
  · obtain ⟨hvy, hv'⟩ := mem_erase.1 hv
    obtain ⟨hvx, hvS⟩ := mem_erase.1 hv'
    have hvp : v ∉ s(x, y) := by
      rw [Sym2.mem_iff]; rintro (e | e) <;> [exact hvx e; exact hvy e]
    have : edgesAt (M.erase s(x, y)) v = edgesAt M v := by
      ext q
      simp only [mem_edgesAt, mem_erase]
      constructor
      · rintro ⟨⟨-, hq⟩, hvq⟩; exact ⟨hq, hvq⟩
      · rintro ⟨hq, hvq⟩; exact ⟨⟨fun e => hvp (e ▸ hvq), hq⟩, hvq⟩
    rw [this]
    exact (isPM_iff_edgesAt.1 h).2 v hvS

/-- Adding the pair `xy` to a perfect matching of `S − x − y` gives one of `S`. -/
theorem IsPM.insert_pair {S : Finset V} {M : Finset (Sym2 V)} {x y : V} (hx : x ∈ S)
    (hy : y ∈ nbrs w S x) (h : IsPM w ((S.erase x).erase y) M) : IsPM w S (insert s(x, y) M) := by
  have hxy := (mem_nbrs_iff_mem_edges hx).1 hy
  obtain ⟨hyx, hyS, -⟩ := mem_nbrs.1 hy
  have hsub : (S.erase x).erase y ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  rw [isPM_iff_edgesAt]
  refine ⟨insert_subset hxy (h.1.trans (edges_subset_of_subset hsub)), fun v hv => ?_⟩
  by_cases hvp : v ∈ s(x, y)
  · rw [edgesAt_insert_of_mem hvp]
    have hv' : v ∉ (S.erase x).erase y := by
      rcases Sym2.mem_iff.1 hvp with rfl | rfl <;> simp
    have : edgesAt M v = ∅ := by
      ext q
      simp only [mem_edgesAt, Finset.not_mem_empty, iff_false, not_and]
      exact fun hq hvq => hv' (h.inside hq v hvq)
    rw [this, LawfulSingleton.insert_empty_eq, card_singleton]
  · rw [edgesAt_insert_of_not_mem hvp]
    have hvx : v ≠ x := fun e => hvp (e ▸ Sym2.mem_mk_left x y)
    have hvy : v ≠ y := fun e => hvp (e ▸ Sym2.mem_mk_right x y)
    exact (isPM_iff_edgesAt.1 h).2 v (mem_erase.2 ⟨hvy, mem_erase.2 ⟨hvx, hv⟩⟩)

/-- The perfect matchings of `S`, sorted by the partner `y` of `x`. -/
theorem pmSet_expand {S : Finset V} {x : V} (hx : x ∈ S) :
    pmSet w S = (nbrs w S x).biUnion fun y =>
      (pmSet w ((S.erase x).erase y)).image (insert s(x, y)) := by
  ext M
  simp only [mem_biUnion, mem_image, mem_pmSet]
  constructor
  · intro hM
    obtain ⟨y, hy, hxy⟩ := hM.exists_partner hx
    exact ⟨y, hy, M.erase s(x, y), hM.erase_pair hxy, insert_erase hxy⟩
  · rintro ⟨y, hy, M', hM', rfl⟩
    exact hM'.insert_pair hx hy

/-- **Vertex expansion**: `pm(S) = ∑_{y ∼ x} pm(S − x − y)`. -/
theorem pm_expand {S : Finset V} {x : V} (hx : x ∈ S) :
    pm w S = ∑ y ∈ nbrs w S x, pm w ((S.erase x).erase y) := by
  rw [pm, pmSet_expand hx, card_biUnion]
  · refine sum_congr rfl fun y hy => ?_
    rw [pm, card_image_of_injOn]
    intro M₁ hM₁ M₂ hM₂ h
    have h₁ := (mem_pmSet.1 (mem_coe.1 hM₁)).not_mem_of_not_mem (y := y)
      (fun hx' => (mem_erase.1 (mem_erase.1 hx').2).1 rfl)
    have h₂ := (mem_pmSet.1 (mem_coe.1 hM₂)).not_mem_of_not_mem (y := y)
      (fun hx' => (mem_erase.1 (mem_erase.1 hx').2).1 rfl)
    rw [← erase_insert h₁, ← erase_insert h₂]
    exact congrArg (fun M => Finset.erase M s(x, y)) h
  · intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, disjoint_left]
    intro M hM₁ hM₂
    simp only [mem_image, mem_pmSet] at hM₁ hM₂
    obtain ⟨M₁, hM₁, rfl⟩ := hM₁
    obtain ⟨M₂, hM₂, e⟩ := hM₂
    have hmem : s(x, y₁) ∈ insert s(x, y₂) M₂ := by rw [e]; exact mem_insert_self _ _
    rcases mem_insert.1 hmem with h | h
    · exact hne (Sym2.congr_right.1 h)
    · exact hM₂.not_mem_of_not_mem (fun hx' => (mem_erase.1 (mem_erase.1 hx').2).1 rfl) h

/-- **Forced edge** (`proof.md` Case 1): a vertex `z` whose only neighbour is `u` is matched to `u`,
so `pm(S) = pm(S − z − u)`. -/
theorem pm_leaf {S : Finset V} {z u : V} (hz : z ∈ S) (hn : nbrs w S z = {u}) :
    pm w S = pm w ((S.erase z).erase u) := by
  rw [pm_expand hz, hn, sum_singleton]

/-- **Two neighbours**: `pm(S) = pm(S − x − y₁) + pm(S − x − y₂)`. -/
theorem pm_two {S : Finset V} {x y₁ y₂ : V} (hx : x ∈ S) (hne : y₁ ≠ y₂)
    (hn : nbrs w S x = {y₁, y₂}) :
    pm w S = pm w ((S.erase x).erase y₁) + pm w ((S.erase x).erase y₂) := by
  rw [pm_expand hx, hn, sum_pair hne]

/-- `pm(∅) = 1`. -/
theorem pm_empty' : pm w (∅ : Finset V) = 1 := by
  rw [pm, pmSet, edges_empty_eq, powerset_empty, filter_singleton, if_pos, card_singleton]
  exact ⟨empty_subset _, fun v hv => absurd hv (Finset.not_mem_empty v)⟩

/-- **Case 0**: `pm(S) = 0` when `|S|` is odd. -/
theorem pm_odd (S : Finset V) (hodd : Odd S.card) : pm w S = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain ⟨x, hx⟩ := card_pos.1 hodd.pos
    rw [pm_expand hx]
    refine sum_eq_zero fun y hy => ?_
    obtain ⟨hyx, hyS, -⟩ := mem_nbrs.1 hy
    have hy' : y ∈ S.erase x := mem_erase.2 ⟨hyx, hyS⟩
    apply ih
    · exact Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
    · rw [card_erase_of_mem hy', card_erase_of_mem hx]
      have h1 := card_pos.2 ⟨y, hy'⟩
      rw [card_erase_of_mem hx] at h1
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k - 1, by omega⟩

/-- A perfect matching has `|S|/2` pairs: `2·|M| = |S|`. -/
theorem IsPM.two_mul_card {S : Finset V} {M : Finset (Sym2 V)} (h : IsPM w S M) :
    2 * M.card = S.card := by
  rw [← sum_card_edgesAt_inside h.1, card_eq_sum_ones S]
  exact sum_congr rfl fun v hv => (isPM_iff_edgesAt.1 h).2 v hv

/-- No perfect matching when `2e < v`. -/
theorem pm_eq_zero_of_lt {S : Finset V} (h : 2 * (edges w S).card < S.card) : pm w S = 0 := by
  rw [pm, card_eq_zero, eq_empty_iff_forall_not_mem]
  intro M hM
  have hM' := mem_pmSet.1 hM
  have h1 := hM'.two_mul_card
  have h2 := card_le_card hM'.1
  omega

/-! ### Unions of parts without edges between them -/

/-- `pm(A ∪ B) = pm(A)·pm(B)` when `A`, `B` are disjoint with no edges between them. -/
theorem pm_union {A B : Finset V} (hAB : Disjoint A B) (hno : ∀ a ∈ A, ∀ b ∈ B, w s(a, b) = 0) :
    pm w (A ∪ B) = pm w A * pm w B := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [empty_union, pm_empty', one_mul]
    · have hxAB : x ∈ A ∪ B := mem_union_left _ hx
      rw [pm_expand hxAB, pm_expand hx, sum_mul]
      have hnb : nbrs w (A ∪ B) x = nbrs w A x := by
        ext t
        simp only [mem_nbrs, mem_union]
        constructor
        · rintro ⟨h1, h2 | h2, h3⟩
          · exact ⟨h1, h2, h3⟩
          · exact absurd (hno x hx t h2) h3
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, Or.inl h2, h3⟩
      rw [hnb]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hyx, hyA, -⟩ := mem_nbrs.1 hy
      have hxB : x ∉ B := disjoint_left.1 hAB hx
      have hyB : y ∉ B := disjoint_left.1 hAB hyA
      have e : ((A ∪ B).erase x).erase y = ((A.erase x).erase y) ∪ B := by
        ext t
        simp only [mem_erase, mem_union]
        constructor
        · rintro ⟨h1, h2, h3 | h3⟩
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr h3
        · rintro (⟨h1, h2, h3⟩ | h3)
          · exact ⟨h1, h2, Or.inl h3⟩
          · exact ⟨fun e => hyB (e ▸ h3), fun e => hxB (e ▸ h3), Or.inr h3⟩
      rw [e]
      apply ih
      · exact Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
      · exact disjoint_of_subset_left ((erase_subset _ _).trans (erase_subset _ _)) hAB
      · intro a ha b hb
        exact hno a (mem_of_mem_erase (mem_of_mem_erase ha)) b hb

/-- The edges of `A ∪ B` are those of `A` and those of `B`, when no edge joins `A` to `B`. -/
theorem edges_union_noEdge {A B : Finset V} (hno : ∀ a ∈ A, ∀ b ∈ B, w s(a, b) = 0) :
    edges w (A ∪ B) = edges w A ∪ edges w B := by
  ext p
  induction p using Sym2.ind with
  | h a b =>
    simp only [mem_union, mk_mem_edges]
    constructor
    · rintro ⟨ha | ha, hb | hb, hw, hab⟩
      · exact Or.inl ⟨ha, hb, hw, hab⟩
      · exact absurd (hno a ha b hb) hw
      · exact absurd (by rw [Sym2.eq_swap]; exact hno b hb a ha) hw
      · exact Or.inr ⟨ha, hb, hw, hab⟩
    · rintro (⟨ha, hb, hw, hab⟩ | ⟨ha, hb, hw, hab⟩)
      · exact ⟨Or.inl ha, Or.inl hb, hw, hab⟩
      · exact ⟨Or.inr ha, Or.inr hb, hw, hab⟩

theorem edges_disjoint_of_disjoint {A B : Finset V} (hAB : Disjoint A B) :
    Disjoint (edges w A) (edges w B) := by
  rw [disjoint_left]
  intro p hpA hpB
  induction p using Sym2.ind with
  | h a b =>
    exact disjoint_left.1 hAB (mk_mem_edges.1 hpA).1 (mk_mem_edges.1 hpB).1

/-- `k(A ∪ B) = k(A) + k(B)`. -/
theorem kk_union {A B : Finset V} (hAB : Disjoint A B) (hno : ∀ a ∈ A, ∀ b ∈ B, w s(a, b) = 0) :
    kk w (A ∪ B) = kk w A + kk w B := by
  unfold kk
  rw [edges_union_noEdge hno, card_union_of_disjoint (edges_disjoint_of_disjoint hAB),
    card_union_of_disjoint hAB]
  push_cast
  ring

/-- `φ(A ∪ B) = φ(A)·φ(B)`. -/
theorem phi_union {A B : Finset V} (hAB : Disjoint A B) (hno : ∀ a ∈ A, ∀ b ∈ B, w s(a, b) = 0) :
    phi w (A ∪ B) = phi w A * phi w B := by
  unfold phi
  rw [pm_union hAB hno, kk_union hAB hno, neg_add, Real.rpow_add alpha_pos, Nat.cast_mul]
  ring

/-- `k(∅) = 0`. -/
theorem kk_empty : kk w (∅ : Finset V) = 0 := by
  unfold kk; rw [edges_empty_eq]; simp

/-- `φ(∅) = 1`. -/
theorem phi_empty : phi w (∅ : Finset V) = 1 := by
  unfold phi; rw [pm_empty', kk_empty]; simp

/-- `pm` of a union of parts with no edges between distinct parts is the product. -/
theorem pm_biUnion (s : Finset (Finset V)) (hd : ∀ K ∈ s, ∀ K' ∈ s, K ≠ K' → Disjoint K K')
    (hno : ∀ K ∈ s, ∀ K' ∈ s, K ≠ K' → ∀ a ∈ K, ∀ b ∈ K', w s(a, b) = 0) :
    pm w (s.biUnion id) = ∏ K ∈ s, pm w K := by
  induction s using Finset.induction_on with
  | empty => rw [biUnion_empty, prod_empty, pm_empty']
  | @insert K s hK ih =>
    have sub : ∀ x ∈ s, x ∈ insert K s := fun x hx => mem_insert_of_mem hx
    rw [biUnion_insert, prod_insert hK, id, pm_union, ih]
    · exact fun x hx y hy => hd x (sub x hx) y (sub y hy)
    · exact fun x hx y hy => hno x (sub x hx) y (sub y hy)
    · rw [disjoint_biUnion_right]
      exact fun L hL => hd K (mem_insert_self K s) L (sub L hL) (fun e => hK (e ▸ hL))
    · intro a ha b hb
      obtain ⟨L, hL, hbL⟩ := mem_biUnion.1 hb
      exact hno K (mem_insert_self K s) L (sub L hL) (fun e => hK (e ▸ hL)) a ha b hbL

/-- `φ` of a union of parts with no edges between distinct parts is the product. -/
theorem phi_biUnion (s : Finset (Finset V)) (hd : ∀ K ∈ s, ∀ K' ∈ s, K ≠ K' → Disjoint K K')
    (hno : ∀ K ∈ s, ∀ K' ∈ s, K ≠ K' → ∀ a ∈ K, ∀ b ∈ K', w s(a, b) = 0) :
    phi w (s.biUnion id) = ∏ K ∈ s, phi w K := by
  induction s using Finset.induction_on with
  | empty => rw [biUnion_empty, prod_empty, phi_empty]
  | @insert K s hK ih =>
    have sub : ∀ x ∈ s, x ∈ insert K s := fun x hx => mem_insert_of_mem hx
    rw [biUnion_insert, prod_insert hK, id, phi_union, ih]
    · exact fun x hx y hy => hd x (sub x hx) y (sub y hy)
    · exact fun x hx y hy => hno x (sub x hx) y (sub y hy)
    · rw [disjoint_biUnion_right]
      exact fun L hL => hd K (mem_insert_self K s) L (sub L hL) (fun e => hK (e ▸ hL))
    · intro a ha b hb
      obtain ⟨L, hL, hbL⟩ := mem_biUnion.1 hb
      exact hno K (mem_insert_self K s) L (sub L hL) (fun e => hK (e ▸ hL)) a ha b hbL

/-! ### Components -/

/-- Adjacency in `(w, S)`. -/
def GAdj (w : Sym2 V → ℕ) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ w s(x, y) ≠ 0

/-- Reachability in `(w, S)`. -/
def GReach (w : Sym2 V → ℕ) (S : Finset V) : V → V → Prop := Relation.ReflTransGen (GAdj w S)

/-- `(w, S)` is **connected** (and nonempty). -/
def GConn (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, GReach w S a b

theorem gAdj_iff {S : Finset V} {x y : V} : GAdj w S x y ↔ x ∈ S ∧ y ∈ nbrs w S x := by
  rw [GAdj, mem_nbrs]
  constructor
  · rintro ⟨hx, hy, hne, hw⟩
    exact ⟨hx, Ne.symm hne, hy, hw⟩
  · rintro ⟨hx, hne, hy, hw⟩
    exact ⟨hx, hy, Ne.symm hne, hw⟩

theorem GAdj.symm {S : Finset V} {x y : V} (h : GAdj w S x y) : GAdj w S y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Sym2.eq_swap]; exact h.2.2.2⟩

theorem GAdj.mono {S S' : Finset V} (hS : S ⊆ S') {x y : V} (h : GAdj w S x y) : GAdj w S' x y :=
  ⟨hS h.1, hS h.2.1, h.2.2⟩

theorem GReach.symm {S : Finset V} {a b : V} (h : GReach w S a b) : GReach w S b a :=
  Relation.ReflTransGen.symmetric (fun _ _ => GAdj.symm) h

theorem GReach.trans {S : Finset V} {a b c : V} (h₁ : GReach w S a b) (h₂ : GReach w S b c) :
    GReach w S a c := Relation.ReflTransGen.trans h₁ h₂

theorem GReach.refl' {S : Finset V} (a : V) : GReach w S a a := Relation.ReflTransGen.refl

theorem GReach.mem {S : Finset V} {a b : V} (h : GReach w S a b) (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hadj _ => exact hadj.2.1

theorem GReach.mono {S S' : Finset V} (hS : S ⊆ S') {a b : V} (h : GReach w S a b) :
    GReach w S' a b := Relation.ReflTransGen.mono (fun _ _ => GAdj.mono hS) h

open Classical in
/-- The **component** of `v` in `(w, S)`. -/
noncomputable def compOf (w : Sym2 V → ℕ) (S : Finset V) (v : V) : Finset V :=
  S.filter (GReach w S v)

/-- The **components** of `(w, S)`. -/
noncomputable def comps (w : Sym2 V → ℕ) (S : Finset V) : Finset (Finset V) :=
  S.image (compOf w S)

theorem mem_compOf {S : Finset V} {v u : V} : u ∈ compOf w S v ↔ u ∈ S ∧ GReach w S v u := by
  classical
  unfold compOf
  exact mem_filter

theorem compOf_subset {S : Finset V} (v : V) : compOf w S v ⊆ S :=
  fun _ hu => (mem_compOf.1 hu).1

theorem self_mem_compOf {S : Finset V} {v : V} (hv : v ∈ S) : v ∈ compOf w S v :=
  mem_compOf.2 ⟨hv, GReach.refl' v⟩

theorem compOf_eq_of_reach {S : Finset V} {u v : V} (h : GReach w S u v) :
    compOf w S u = compOf w S v := by
  ext t
  rw [mem_compOf, mem_compOf]
  exact ⟨fun ⟨ht, hr⟩ => ⟨ht, h.symm.trans hr⟩, fun ⟨ht, hr⟩ => ⟨ht, h.trans hr⟩⟩

/-- A walk from `v` stays inside the component of `v`. -/
theorem reach_in_compOf {S : Finset V} {v u : V} (h : GReach w S v u) :
    GReach w (compOf w S v) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hadj ih =>
    exact ih.tail ⟨mem_compOf.2 ⟨hadj.1, hb⟩, mem_compOf.2 ⟨hadj.2.1, hb.tail hadj⟩, hadj.2.2⟩

/-- **Each component is connected.** -/
theorem gconn_compOf {S : Finset V} {v : V} (hv : v ∈ S) : GConn w (compOf w S v) := by
  refine ⟨⟨v, self_mem_compOf hv⟩, fun a ha b hb => ?_⟩
  exact (reach_in_compOf (mem_compOf.1 ha).2).symm.trans (reach_in_compOf (mem_compOf.1 hb).2)

theorem mem_comps {S K : Finset V} : K ∈ comps w S ↔ ∃ v ∈ S, compOf w S v = K := by
  unfold comps
  exact mem_image

theorem subset_of_mem_comps {S K : Finset V} (hK : K ∈ comps w S) : K ⊆ S := by
  obtain ⟨v, -, rfl⟩ := mem_comps.1 hK
  exact compOf_subset v

theorem nonempty_of_mem_comps {S K : Finset V} (hK : K ∈ comps w S) : K.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.1 hK
  exact ⟨v, self_mem_compOf hv⟩

theorem gconn_of_mem_comps {S K : Finset V} (hK : K ∈ comps w S) : GConn w K := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.1 hK
  exact gconn_compOf hv

/-- A component is the component of each of its vertices. -/
theorem eq_compOf_of_mem_comps {S K : Finset V} (hK : K ∈ comps w S) {v : V} (hv : v ∈ K) :
    K = compOf w S v := by
  obtain ⟨u, -, rfl⟩ := mem_comps.1 hK
  exact compOf_eq_of_reach (mem_compOf.1 hv).2

/-- **Distinct components are disjoint.** -/
theorem comps_disjoint {S K K' : Finset V} (hK : K ∈ comps w S) (hK' : K' ∈ comps w S)
    (hne : K ≠ K') : Disjoint K K' := by
  rw [disjoint_left]
  intro t htK htK'
  exact hne ((eq_compOf_of_mem_comps hK htK).trans (eq_compOf_of_mem_comps hK' htK').symm)

/-- **No edge joins two distinct components.** -/
theorem comps_noEdge {S K K' : Finset V} (hK : K ∈ comps w S) (hK' : K' ∈ comps w S)
    (hne : K ≠ K') : ∀ a ∈ K, ∀ b ∈ K', w s(a, b) = 0 := by
  intro a ha b hb
  by_contra hw
  have haS := subset_of_mem_comps hK ha
  have hbS := subset_of_mem_comps hK' hb
  by_cases hab : a = b
  · subst hab
    exact disjoint_left.1 (comps_disjoint hK hK' hne) ha hb
  · have hadj : GAdj w S a b := ⟨haS, hbS, hab, hw⟩
    have e1 := eq_compOf_of_mem_comps hK ha
    have e2 := eq_compOf_of_mem_comps hK' hb
    exact hne (e1.trans ((compOf_eq_of_reach (Relation.ReflTransGen.single hadj)).trans e2.symm))

/-- **The components cover `S`.** -/
theorem comps_biUnion (S : Finset V) : (comps w S).biUnion id = S := by
  ext t
  rw [mem_biUnion]
  constructor
  · rintro ⟨K, hK, ht⟩
    exact subset_of_mem_comps hK ht
  · intro ht
    exact ⟨compOf w S t, mem_comps.2 ⟨t, ht, rfl⟩, self_mem_compOf ht⟩

/-- A connected graph is its own unique component. -/
theorem comps_of_gconn {S : Finset V} (h : GConn w S) : comps w S = {S} := by
  have hc : ∀ v ∈ S, compOf w S v = S := fun v hv => by
    ext t
    rw [mem_compOf]
    exact ⟨fun h' => h'.1, fun ht => ⟨ht, h.2 v hv t ht⟩⟩
  ext K
  rw [mem_comps, mem_singleton]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hc v hv
  · rintro rfl
    obtain ⟨v, hv⟩ := h.1
    exact ⟨v, hv, hc v hv⟩

/-- **`pm` is multiplicative over the components.** -/
theorem pm_eq_prod_comps (S : Finset V) : pm w S = ∏ K ∈ comps w S, pm w K := by
  conv_lhs => rw [← comps_biUnion (w := w) S]
  exact pm_biUnion _ (fun K hK K' hK' hne => comps_disjoint hK hK' hne)
    (fun K hK K' hK' hne => comps_noEdge hK hK' hne)

/-- **`φ` is multiplicative over the components.** -/
theorem phi_eq_prod_comps (S : Finset V) : phi w S = ∏ K ∈ comps w S, phi w K := by
  conv_lhs => rw [← comps_biUnion (w := w) S]
  exact phi_biUnion _ (fun K hK K' hK' hne => comps_disjoint hK hK' hne)
    (fun K hK K' hK' hne => comps_noEdge hK hK' hne)

/-- **An odd component gives `pm = 0`.** -/
theorem pm_eq_zero_of_odd_comp {S K : Finset V} (hK : K ∈ comps w S) (hodd : Odd K.card) :
    pm w S = 0 := by
  rw [pm_eq_prod_comps]
  exact prod_eq_zero hK (pm_odd K hodd)

theorem phi_eq_zero_of_odd_comp {S K : Finset V} (hK : K ∈ comps w S) (hodd : Odd K.card) :
    phi w S = 0 :=
  phi_eq_zero_of_pm (pm_eq_zero_of_odd_comp hK hodd)

/-- **Boundary edges.** In a connected graph, a set `K` containing `a ∈ S` but missing `b ∈ S`
has a vertex adjacent to a vertex outside it. -/
theorem exists_boundary {S K : Finset V} (hconn : GConn w S) {a b : V} (ha : a ∈ K) (haS : a ∈ S)
    (hb : b ∈ S) (hbK : b ∉ K) : ∃ v ∈ K, ∃ u, u ∉ K ∧ GAdj w S v u := by
  have key : ∀ c, GReach w S a c → c ∈ K ∨ ∃ v ∈ K, ∃ u, u ∉ K ∧ GAdj w S v u := by
    intro c hc
    induction hc with
    | refl => exact Or.inl ha
    | @tail c d _ hcd ih =>
      rcases ih with hc | hex
      · by_cases hd : d ∈ K
        · exact Or.inl hd
        · exact Or.inr ⟨c, hc, d, hd, hcd⟩
      · exact Or.inr hex
  rcases key b (hconn.2 a haS b hb) with h | h
  · exact absurd h hbK
  · exact h

/-! ### Maximum degree at most 2: paths and cycles -/

theorem IsPM.edgesAt_eq {S : Finset V} {M : Finset (Sym2 V)} (h : IsPM w S M) {v t : V}
    (hv : v ∈ S) (ht : s(v, t) ∈ M) : edgesAt M v = {s(v, t)} := by
  obtain ⟨p, hp⟩ := card_eq_one.1 ((isPM_iff_edgesAt.1 h).2 v hv)
  have : s(v, t) ∈ edgesAt M v := mem_edgesAt.2 ⟨ht, Sym2.mem_mk_left v t⟩
  rw [hp, mem_singleton] at this
  rw [hp, this]

/-- In a connected graph of maximum degree at most 2, a perfect matching is determined by the
partner of one vertex: the set where two matchings agree is closed under adjacency. -/
theorem pm_eq_of_partner {S : Finset V} (hconn : GConn w S)
    (hdeg : ∀ v ∈ S, (nbrs w S v).card ≤ 2) {M₁ M₂ : Finset (Sym2 V)} (h₁ : IsPM w S M₁)
    (h₂ : IsPM w S M₂) {x y : V} (hx : x ∈ S) (hx₁ : s(x, y) ∈ M₁) (hx₂ : s(x, y) ∈ M₂) :
    M₁ = M₂ := by
  have agree : ∀ v, GReach w S x v → edgesAt M₁ v = edgesAt M₂ v := by
    intro v hv
    induction hv with
    | refl => rw [h₁.edgesAt_eq hx hx₁, h₂.edgesAt_eq hx hx₂]
    | @tail b c _ hadj ih =>
      obtain ⟨hbS, hcS, hbc, hw⟩ := hadj
      obtain ⟨t, -, hbt⟩ := h₁.exists_partner hbS
      have hbt₂ : s(b, t) ∈ M₂ := by
        have : s(b, t) ∈ edgesAt M₂ b := by
          rw [← ih]; exact mem_edgesAt.2 ⟨hbt, Sym2.mem_mk_left b t⟩
        exact (mem_edgesAt.1 this).1
      obtain ⟨π₁, hπ₁, hc₁⟩ := h₁.exists_partner hcS
      obtain ⟨π₂, hπ₂, hc₂⟩ := h₂.exists_partner hcS
      rw [h₁.edgesAt_eq hcS hc₁, h₂.edgesAt_eq hcS hc₂]
      suffices π₁ = π₂ by rw [this]
      by_cases e₁ : π₁ = b
      · subst e₁
        have : s(c, π₁) ∈ edgesAt M₂ π₁ := by
          rw [← ih]; exact mem_edgesAt.2 ⟨hc₁, Sym2.mem_mk_right c π₁⟩
        exact h₂.partner_unique hcS (mem_edgesAt.1 this).1 hc₂
      by_cases e₂ : π₂ = b
      · subst e₂
        have : s(c, π₂) ∈ edgesAt M₁ π₂ := by
          rw [ih]; exact mem_edgesAt.2 ⟨hc₂, Sym2.mem_mk_right c π₂⟩
        exact h₁.partner_unique hcS hc₁ (mem_edgesAt.1 this).1
      have hb : b ∈ nbrs w S c := mem_nbrs.2 ⟨hbc, hbS, by rw [Sym2.eq_swap]; exact hw⟩
      have hle : ((nbrs w S c).erase b).card ≤ 1 := by
        rw [card_erase_of_mem hb]; have := hdeg c hcS; omega
      exact card_le_one.1 hle π₁ (mem_erase.2 ⟨e₁, hπ₁⟩) π₂ (mem_erase.2 ⟨e₂, hπ₂⟩)
  have sub : ∀ {A B : Finset (Sym2 V)}, IsPM w S A →
      (∀ v ∈ S, edgesAt A v = edgesAt B v) → A ⊆ B := by
    intro A B hA hAB p hp
    induction p using Sym2.ind with
    | h a b =>
      have ha := hA.inside hp a (Sym2.mem_mk_left a b)
      have : s(a, b) ∈ edgesAt B a := by
        rw [← hAB a ha]; exact mem_edgesAt.2 ⟨hp, Sym2.mem_mk_left a b⟩
      exact (mem_edgesAt.1 this).1
  have hall : ∀ v ∈ S, edgesAt M₁ v = edgesAt M₂ v := fun v hv => agree v (hconn.2 x hx v hv)
  exact Subset.antisymm (sub h₁ hall) (sub h₂ fun v hv => (hall v hv).symm)

/-- **Maximum degree at most 2**: `pm(S) ≤ deg(x)` for a connected graph. -/
theorem pm_le_of_deg_le_two {S : Finset V} (hconn : GConn w S)
    (hdeg : ∀ v ∈ S, (nbrs w S v).card ≤ 2) {x : V} (hx : x ∈ S) :
    pm w S ≤ (nbrs w S x).card := by
  rw [pm_expand hx]
  calc ∑ y ∈ nbrs w S x, pm w ((S.erase x).erase y) ≤ ∑ _y ∈ nbrs w S x, 1 := by
        refine sum_le_sum fun y hy => ?_
        rw [pm, card_le_one]
        intro M₁ hM₁ M₂ hM₂
        have h₁ := mem_pmSet.1 hM₁
        have h₂ := mem_pmSet.1 hM₂
        have hxS : x ∉ (S.erase x).erase y := fun h' => (mem_erase.1 (mem_erase.1 h').2).1 rfl
        have e := pm_eq_of_partner hconn hdeg (h₁.insert_pair hx hy) (h₂.insert_pair hx hy) hx
          (mem_insert_self _ _) (mem_insert_self _ _)
        rw [← erase_insert (h₁.not_mem_of_not_mem (y := y) hxS),
          ← erase_insert (h₂.not_mem_of_not_mem (y := y) hxS), e]
    _ = (nbrs w S x).card := by rw [sum_const, smul_eq_mul, mul_one]

/-- **Cycles** (`proof.md` Case 3, `H = C_m`): a connected graph in which every vertex has two
neighbours has `pm ≤ 2` (and `pm = 0` for odd order, `pm_odd`). -/
theorem pm_cycle {S : Finset V} (hconn : GConn w S) (h2 : ∀ v ∈ S, (nbrs w S v).card = 2) :
    pm w S ≤ 2 := by
  obtain ⟨x, hx⟩ := hconn.1
  exact (pm_le_of_deg_le_two hconn (fun v hv => (h2 v hv).le) hx).trans (h2 x hx).le

/-- In a graph in which every vertex has two neighbours, `e = v`. -/
theorem card_edges_of_two {S : Finset V} (h2 : ∀ v ∈ S, (nbrs w S v).card = 2) :
    (edges w S).card = S.card := by
  have := sum_card_nbrs (w := w) S
  rw [sum_congr rfl h2, sum_const, smul_eq_mul] at this
  omega

/-- **`φ(C_{2j}) ≤ 2α^{−j}`.** -/
theorem phi_cycle_le {S : Finset V} (hconn : GConn w S) (h2 : ∀ v ∈ S, (nbrs w S v).card = 2)
    {j : ℕ} (hj : S.card = 2 * j) : phi w S ≤ 2 * (alpha ^ j)⁻¹ := by
  have hk : kk w S = j := by
    unfold kk
    rw [card_edges_of_two h2, hj]
    push_cast
    ring
  have hpm : (pm w S : ℝ) ≤ 2 := by exact_mod_cast pm_cycle hconn h2
  rw [phi, hk, Real.rpow_neg alpha_pos.le, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right hpm (inv_alpha_pow_pos j).le

/-! ### Girth and the class `𝒢_g` -/

/-- `a :: t` is (the vertex sequence of) a **cycle** of `(w, S)`: at least three distinct vertices
of `S`, consecutive ones adjacent, and the last one adjacent to `a`. Its length is `t.length + 1`. -/
def IsCycleL (w : Sym2 V → ℕ) (S : Finset V) (a : V) (t : List V) : Prop :=
  2 ≤ t.length ∧ (a :: t).Nodup ∧ (∀ v ∈ a :: t, v ∈ S) ∧ List.Chain (GAdj w S) a (t ++ [a])

/-- **Girth at least `g`**: every cycle has at least `g` vertices. -/
def GirthGe (g : ℕ) (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  ∀ a t, IsCycleL w S a t → g ≤ t.length + 1

theorem GirthGe.mono {g : ℕ} {S S' : Finset V} (h : GirthGe g w S) (hS : S' ⊆ S) :
    GirthGe g w S' :=
  fun a t ⟨h1, h2, h3, h4⟩ =>
    h a t ⟨h1, h2, fun v hv => hS (h3 v hv), h4.imp fun _ _ hxy => hxy.mono hS⟩

/-- **No triangles** at girth `≥ 4`. -/
theorem GirthGe.no_triangle {g : ℕ} {S : Finset V} (h : GirthGe g w S) (hg : 4 ≤ g) {a b c : V}
    (hab : b ∈ nbrs w S a) (hbc : c ∈ nbrs w S b) (hca : a ∈ nbrs w S c) : False := by
  obtain ⟨h1, hb, hw1⟩ := mem_nbrs.1 hab
  obtain ⟨h2, hc, hw2⟩ := mem_nbrs.1 hbc
  obtain ⟨h3, ha, hw3⟩ := mem_nbrs.1 hca
  have hcyc : IsCycleL w S a [b, c] := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun e => h1 e.symm, h3⟩, h2.symm, not_false⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil, and_true]
      exact ⟨⟨ha, hb, h1.symm, hw1⟩, ⟨hb, hc, h2.symm, hw2⟩, ⟨hc, ha, h3.symm, hw3⟩⟩
  have := h a [b, c] hcyc
  simp at this
  omega

/-- **No 4-cycles** at girth `≥ 5`. -/
theorem GirthGe.no_quad {g : ℕ} {S : Finset V} (h : GirthGe g w S) (hg : 5 ≤ g) {a b c d : V}
    (hab : b ∈ nbrs w S a) (hbc : c ∈ nbrs w S b) (hcd : d ∈ nbrs w S c) (hda : a ∈ nbrs w S d)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  obtain ⟨h1, hb, hw1⟩ := mem_nbrs.1 hab
  obtain ⟨h2, hc, hw2⟩ := mem_nbrs.1 hbc
  obtain ⟨h3, hd, hw3⟩ := mem_nbrs.1 hcd
  obtain ⟨h4, ha, hw4⟩ := mem_nbrs.1 hda
  have hcyc : IsCycleL w S a [b, c, d] := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun e => h1 e.symm, hac, h4⟩, ⟨h2.symm, hbd⟩, h3.symm, not_false⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil, and_true]
      exact ⟨⟨ha, hb, h1.symm, hw1⟩, ⟨hb, hc, h2.symm, hw2⟩, ⟨hc, hd, h3.symm, hw3⟩,
        ⟨hd, ha, h4.symm, hw4⟩⟩
  have := h a [b, c, d] hcyc
  simp at this
  omega

/-- **The class `𝒢_g`** (`proof.md` Part A): connected, maximum degree at most 3, girth at least
`g`, and minimum degree at most 2. (`K₁` belongs to it; its `φ` is `0`.) -/
structure InClass (g : ℕ) (w : Sym2 V → ℕ) (S : Finset V) : Prop where
  conn : GConn w S
  maxdeg : ∀ v ∈ S, (nbrs w S v).card ≤ 3
  girth : GirthGe g w S
  mindeg : ∃ v ∈ S, (nbrs w S v).card ≤ 2

/-! ### Children -/

/-- **Every component of a child meets the core.** If `(w, S)` is connected and `∅ ≠ T ⊆ S`, each
component of `S \ T` contains a vertex adjacent to a vertex of `T`. -/
theorem comp_adj_core {S T K : Finset V} (hconn : GConn w S) (hT : T ⊆ S) (hTne : T.Nonempty)
    (hK : K ∈ comps w (S \ T)) : ∃ v ∈ K, ∃ u ∈ T, GAdj w S v u := by
  have hKS : K ⊆ S \ T := subset_of_mem_comps hK
  obtain ⟨a, ha⟩ := nonempty_of_mem_comps hK
  obtain ⟨b, hb⟩ := hTne
  have hbK : b ∉ K := fun h => (mem_sdiff.1 (hKS h)).2 hb
  obtain ⟨v, hv, u, hu, hadj⟩ :=
    exists_boundary hconn ha (sdiff_subset (hKS ha)) (hT hb) hbK
  refine ⟨v, hv, u, ?_, hadj⟩
  by_contra huT
  have hu' : u ∈ S \ T := mem_sdiff.2 ⟨hadj.2.1, huT⟩
  have hadj' : GAdj w (S \ T) v u := ⟨hKS hv, hu', hadj.2.2⟩
  have e := eq_compOf_of_mem_comps hK hv
  exact hu (e ▸ mem_compOf.2 ⟨hu', Relation.ReflTransGen.single hadj'⟩)

/-- **Components of children are in the class** (`proof.md` Part A, "Children"). -/
theorem child_comp_mem {g : ℕ} {S T K : Finset V} (hH : InClass g w S) (hT : T ⊆ S)
    (hTne : T.Nonempty) (hK : K ∈ comps w (S \ T)) : InClass g w K := by
  have hKS' : K ⊆ S := (subset_of_mem_comps hK).trans sdiff_subset
  refine ⟨gconn_of_mem_comps hK, fun v hv => ?_, hH.girth.mono hKS', ?_⟩
  · exact (card_le_card (nbrs_subset_of_subset hKS' v)).trans (hH.maxdeg v (hKS' hv))
  obtain ⟨v, hv, u, huT, hadj⟩ := comp_adj_core hH.conn hT hTne hK
  refine ⟨v, hv, ?_⟩
  have hu : u ∉ K := fun h => (mem_sdiff.1 (subset_of_mem_comps hK h)).2 huT
  have hsub : nbrs w K v ⊆ (nbrs w S v).erase u := by
    intro t ht
    rw [mem_erase]
    exact ⟨fun e => hu (e ▸ (mem_nbrs.1 ht).2.1), nbrs_subset_of_subset hKS' v ht⟩
  have hu' : u ∈ nbrs w S v := (gAdj_iff.1 hadj).2
  calc (nbrs w K v).card ≤ ((nbrs w S v).erase u).card := card_le_card hsub
    _ = (nbrs w S v).card - 1 := card_erase_of_mem hu'
    _ ≤ 2 := by have := hH.maxdeg v (hKS' hv); omega

/-- Components of a child are smaller than `S`. -/
theorem card_lt_of_mem_comps_sdiff {S T K : Finset V} (hT : T ⊆ S) (hTne : T.Nonempty)
    (hK : K ∈ comps w (S \ T)) : K.card < S.card := by
  have h1 := card_le_card (subset_of_mem_comps hK)
  obtain ⟨b, hb⟩ := hTne
  have h2 : (S \ T).card < S.card :=
    card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.1 (h (hT hb))).2 hb⟩
  omega

/-! ### Integer tests for graphs -/

/-- Even order and `e ≥ v/2` when `pm ≠ 0`. -/
theorem even_and_le_of_pm_ne_zero {S : Finset V} (h0 : pm w S ≠ 0) :
    Even S.card ∧ S.card / 2 ≤ (edges w S).card := by
  refine ⟨?_, ?_⟩
  · by_contra h
    exact h0 (pm_odd S (Nat.not_even_iff_odd.1 h))
  · by_contra h
    push_neg at h
    exact h0 (pm_eq_zero_of_lt (by omega))

/-- **Theorem B's test for graphs**: `φ(X) ≤ α^{−1} ↔ 2·pm(X)³ ≤ 2^(e − v/2)`. -/
theorem phi_le_invAlpha_iff (S : Finset V) :
    phi w S ≤ alpha⁻¹ ↔ 2 * pm w S ^ 3 ≤ 2 ^ ((edges w S).card - S.card / 2) := by
  by_cases h0 : pm w S = 0
  · rw [phi_eq_zero_of_pm h0, h0]
    exact ⟨fun _ => by simp, fun _ => inv_alpha_pos.le⟩
  · obtain ⟨heven, hle⟩ := even_and_le_of_pm_ne_zero h0
    rw [phi_eq_nat heven hle, testB_iff]

/-- **Theorem B\*'s test for graphs**: `φ(X) ≤ α^{−2} ↔ 4·pm(X)³ ≤ 2^(e − v/2)`. -/
theorem phi_le_invAlphaSq_iff (S : Finset V) :
    phi w S ≤ (alpha ^ 2)⁻¹ ↔ 4 * pm w S ^ 3 ≤ 2 ^ ((edges w S).card - S.card / 2) := by
  by_cases h0 : pm w S = 0
  · rw [phi_eq_zero_of_pm h0, h0]
    exact ⟨fun _ => by simp, fun _ => (inv_alpha_pow_pos 2).le⟩
  · obtain ⟨heven, hle⟩ := even_and_le_of_pm_ne_zero h0
    rw [phi_eq_nat heven hle, testBStar_iff]

/-- **Theorem D5's test for graphs**: `φ(X) ≤ 0.529 ↔ 10⁹·pm(X)³ ≤ 529³·2^(e − v/2)`. -/
theorem phi_le_beta7_iff (S : Finset V) :
    phi w S ≤ beta7 ↔ 10 ^ 9 * pm w S ^ 3 ≤ 529 ^ 3 * 2 ^ ((edges w S).card - S.card / 2) := by
  by_cases h0 : pm w S = 0
  · rw [phi_eq_zero_of_pm h0, h0]
    exact ⟨fun _ => by simp, fun _ => beta7_pos.le⟩
  · obtain ⟨heven, hle⟩ := even_and_le_of_pm_ne_zero h0
    rw [phi_eq_nat heven hle, test7_iff]

/-- `α^x = 2^{x/3}`. -/
theorem alpha_rpow (x : ℝ) : alpha ^ x = (2 : ℝ) ^ (x / 3) := by
  unfold alpha
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

/-- **The real form of Theorem B's bound** (the shape of `PerfectMatchingBound`):
`φ(X) ≤ α^{−1} ↔ pm(X) ≤ 2^{(k(X) − 1)/3}`, with `k(X) = e − v/2`. -/
theorem phi_le_invAlpha_iff_real (S : Finset V) :
    phi w S ≤ alpha⁻¹ ↔ (pm w S : ℝ) ≤ (2 : ℝ) ^ ((kk w S - 1) / 3) := by
  have hpos : 0 < alpha ^ (-(kk w S)) := Real.rpow_pos_of_pos alpha_pos _
  have e : alpha⁻¹ / alpha ^ (-(kk w S)) = (2 : ℝ) ^ ((kk w S - 1) / 3) := by
    rw [← Real.rpow_neg_one alpha, ← Real.rpow_sub alpha_pos, alpha_rpow]
    congr 1
    ring
  rw [phi, ← le_div_iff₀ hpos, e]

end Eppstein
