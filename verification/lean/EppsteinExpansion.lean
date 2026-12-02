import EppsteinTheoremB
import EppsteinTheoremBStar
import EppsteinTotalTools

/-!
# Part E: configurations, the expansion inequality E2, the child bounds (Milestone 7)

`proof.md` Part E (E2), paper Lemma `expansion` and the child bound after it.

**Configurations** (`IsConf`, `confSet`). Let `S ⊆ T`. A configuration of `S` in `(w, T)` is a set
`P` of edges of `(w, T)` with an end in `S` (`touchE`) that
* is a matching (`matching`),
* covers every vertex of `S` exactly once (`cover`), and
* leaves the edges of `G[S]` outside `P` a forest (`forest`, `IsForestOn`: every nonempty `R ⊆ S`
  has a vertex with at most one neighbour in `R`).

Its edges inside `S` are the matching `μ` of the paper; its other edges are the chosen boundary
edges at the vertices of `L = S \ V(μ)`, and the set of vertices it covers is `S ∪ W`
(`confCov T P`), `W` the far ends. The paper assumes that the boundary edges of `S` end at distinct
outside vertices; since `P` is required to be a matching, the definition needs no such assumption,
and under it the two notions agree.

**E2** (`hcTot_le_expansion`). For a simple cubic `(w, T)` and `S ⊊ T`,
`h(G) ≤ ∑_P pm(G − S − W) = expSum w T S`. The complement `M` of a Hamilton cycle is a perfect
matching; its edges touching `S` form a configuration (a cycle of `G[S] − M` would be a closed part
of the Hamilton cycle inside `S`), and the rest of `M` is a perfect matching of the child.

**Child exponent** (`kk_sdiff_cubic`, `kk_child`). `k(T \ U) = n + e(U) − 5/2·|U|`; for a
configuration (boundary edges of `S` ending at distinct outside vertices),
`k(X) = n + e(S) − 5/2·|S| − 3/2·|W| + e(W)` with `|W| = |L|`, for every `W`, independent or not.

**Child bound** (`child_bound_bstar`). In the three non-excess cases (`ChildGood`: a component
outside `E*`; two components outside `{K₂, C₆, J}`; an odd component) the child has `φ ≤ α^{−2}`,
in integer form `4·pm(X)³ ≤ 2^{e(X) − |X|/2}`.

**Excess** (`Excess`). `X` is a single member of `E*`, or has exactly two components, a member of
`E*` and one of `K₂, C₆, J` (isomorphism to the library's member lists `MSBStar`, `MSB`).

**Dichotomy** (`childGood_or_excess`). In a 3-edge-connected simple cubic graph, if the frame `U`
sends at most 10 edges out (`3|U| ≤ 2e(U) + 10`), every nonempty child `T \ U` is good or excess:
an even component meets `U` in at least four edges (3-edge-connectivity and parity), so there are
at most two components (the clean-room component bound of `proof.md`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset Cl

variable {V : Type*} [DecidableEq V]

/-! ### Configurations and the expansion sum -/

/-- The edges of `(w, T)` with an end in `S`: the edges of `G[S]` and the boundary edges of `S`. -/
def touchE (w : Sym2 V → ℕ) (T S : Finset V) : Finset (Sym2 V) :=
  (edges w T).filter fun e => ∃ x ∈ S, x ∈ e

/-- The vertices of `T` covered by the pairs of `P` (for a configuration of `S`: `S ∪ W`). -/
def confCov (T : Finset V) (P : Finset (Sym2 V)) : Finset V :=
  T.filter fun x => ∃ e ∈ P, x ∈ e

/-- `(S, E)` is a **forest**: every nonempty `R ⊆ S` has a vertex with at most one `E`-neighbour
in `R`. (A graph has a cycle iff some nonempty vertex set induces minimum degree at least 2.) -/
def IsForestOn (E : Finset (Sym2 V)) (S : Finset V) : Prop :=
  ∀ R ∈ S.powerset, R.Nonempty → ∃ x ∈ R, (R.filter fun y => s(x, y) ∈ E).card ≤ 1

instance (E : Finset (Sym2 V)) (S : Finset V) : Decidable (IsForestOn E S) := by
  unfold IsForestOn; infer_instance

/-- **A configuration of `S`** in `(w, T)` (`proof.md` E2): a matching `P` of edges touching `S`
that covers every vertex of `S` exactly once and leaves `G[S] − P` a forest. -/
structure IsConf (w : Sym2 V → ℕ) (T S : Finset V) (P : Finset (Sym2 V)) : Prop where
  sub : P ⊆ touchE w T S
  matching : ∀ x ∈ T, (edgesAt P x).card ≤ 1
  cover : ∀ x ∈ S, (edgesAt P x).card = 1
  forest : IsForestOn (edges w S \ P) S

theorem isConf_iff {w : Sym2 V → ℕ} {T S : Finset V} {P : Finset (Sym2 V)} :
    IsConf w T S P ↔ P ⊆ touchE w T S ∧ (∀ x ∈ T, (edgesAt P x).card ≤ 1) ∧
      (∀ x ∈ S, (edgesAt P x).card = 1) ∧ IsForestOn (edges w S \ P) S :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

instance (w : Sym2 V → ℕ) (T S : Finset V) : DecidablePred (IsConf w T S) := fun _ =>
  decidable_of_iff _ isConf_iff.symm

/-- The **configurations** of `S` in `(w, T)`. -/
def confSet (w : Sym2 V → ℕ) (T S : Finset V) : Finset (Finset (Sym2 V)) :=
  (touchE w T S).powerset.filter (IsConf w T S)

theorem mem_confSet {w : Sym2 V → ℕ} {T S : Finset V} {P : Finset (Sym2 V)} :
    P ∈ confSet w T S ↔ IsConf w T S P := by
  simp only [confSet, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.sub, h⟩⟩

/-- **The expansion sum** `∑_{configurations P} pm(G − S − W)` (`proof.md` E2). -/
def expSum (w : Sym2 V → ℕ) (T S : Finset V) : ℕ :=
  ∑ P ∈ confSet w T S, pm w (T \ confCov T P)

/-! ### E2: the expansion inequality -/

section E2

variable {w : Sym2 V → ℕ} {T S : Finset V}

/-- The complement of a Hamilton cycle of a simple cubic graph is a perfect matching. -/
theorem isPM_compl_hc (hG : IsCubicMG w T) (hs : IsSimpleMG w T) {C : Finset (Sym2 V)}
    (hC : IsHC w T C) : IsPM w T (edges w T \ C) := by
  rw [isPM_iff_edgesAt]
  refine ⟨sdiff_subset, fun v hv => ?_⟩
  have hset : edgesAt (edges w T \ C) v = edgesAt (edges w T) v \ edgesAt C v := by
    ext p; simp only [mem_edgesAt, mem_sdiff]; tauto
  rw [hset, card_sdiff (edgesAt_mono hC.subset v), card_edgesAt_of_simple hG hs hv,
    hC.card_edgesAt hv]

/-- The pairs of `M` with an end in `S`. -/
def traceE (S : Finset V) (M : Finset (Sym2 V)) : Finset (Sym2 V) :=
  M.filter fun e => ∃ x ∈ S, x ∈ e

/-- **The trace of a Hamilton cycle's complement is a configuration.** -/
theorem hc_trace_isConf (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hST : S ⊆ T) {t : V}
    (ht : t ∈ T) (htS : t ∉ S) {C : Finset (Sym2 V)} (hC : IsHC w T C) :
    IsConf w T S (traceE S (edges w T \ C)) := by
  have hM1 := (isPM_iff_edgesAt.1 (isPM_compl_hc hG hs hC)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨(mem_sdiff.1 he1).1, he2⟩
  · intro x hx
    exact (card_le_card (edgesAt_mono (filter_subset _ _) x)).trans (hM1 x hx).le
  · intro x hx
    have : edgesAt (traceE S (edges w T \ C)) x = edgesAt (edges w T \ C) x := by
      ext e
      simp only [mem_edgesAt, traceE, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, x, hx, h.2⟩, h.2⟩⟩
    rw [this]
    exact hM1 x (hST hx)
  · intro R hR hRne
    rw [mem_powerset] at hR
    by_contra hcon
    push_neg at hcon
    have hsubC : edges w S \ traceE S (edges w T \ C) ⊆ C := by
      intro e he
      obtain ⟨heS, heP⟩ := mem_sdiff.1 he
      have heT : e ∈ edges w T := edges_subset_of_subset hST heS
      by_contra heC
      apply heP
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨heT, heC⟩, ?_⟩
      induction e using Sym2.ind with
      | h a b => exact ⟨a, edges_inside heS a (Sym2.mem_mk_left a b), Sym2.mem_mk_left a b⟩
    have hcl : ∀ x t', x ∈ R → s(x, t') ∈ C → t' ∈ R := by
      intro x t' hx hxt
      have hsub : R.filter (fun y => s(x, y) ∈ edges w S \ traceE S (edges w T \ C)) ⊆
          T.filter (fun y => s(x, y) ∈ C) := by
        intro y hy
        obtain ⟨hyR, hyE⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨hST (hR hyR), hsubC hyE⟩
      have hC2 : (T.filter fun y => s(x, y) ∈ C).card = 2 := hC.2.2.1 x (hST (hR hx))
      have h2 := hcon x hx
      have heq := eq_of_subset_of_card_le hsub (by omega)
      have hmem : t' ∈ T.filter (fun y => s(x, y) ∈ C) :=
        mem_filter.2 ⟨hC.inside hxt t' (Sym2.mem_mk_right x t'), hxt⟩
      rw [← heq] at hmem
      exact (mem_filter.1 hmem).1
    obtain ⟨a, ha⟩ := hRne
    exact htS (hR (hC.mem_of_closed (K := (· ∈ R)) (fun v t' hv ht' => hcl v t' hv ht')
      (hST (hR ha)) ha ht))

/-- **The rest of the complement is a perfect matching of the child.** -/
theorem hc_rest_isPM (hG : IsCubicMG w T) (hs : IsSimpleMG w T) {C : Finset (Sym2 V)}
    (hC : IsHC w T C) :
    IsPM w (T \ confCov T (traceE S (edges w T \ C)))
      ((edges w T \ C) \ traceE S (edges w T \ C)) := by
  have hM := isPM_compl_hc hG hs hC
  have key : ∀ e ∈ edges w T \ C, ∀ x ∈ e, x ∈ confCov T (traceE S (edges w T \ C)) →
      e ∈ traceE S (edges w T \ C) := by
    intro e he x hxe hx
    obtain ⟨hxT, f, hf, hxf⟩ := mem_filter.1 hx
    rw [hM.eq_of_mem hxT he hxe (mem_filter.1 hf).1 hxf]
    exact hf
  rw [isPM_iff_edgesAt]
  refine ⟨fun e he => ?_, fun x hx => ?_⟩
  · obtain ⟨heM, heP⟩ := mem_sdiff.1 he
    have heE := mem_edges.1 (mem_sdiff.1 heM).1
    refine mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz => mem_sdiff.2
      ⟨Finset.mem_sym2_iff.1 heE.1 z hz, fun hzc => heP (key e heM z hz hzc)⟩, heE.2⟩
  · obtain ⟨hxT, hxc⟩ := mem_sdiff.1 hx
    have : edgesAt ((edges w T \ C) \ traceE S (edges w T \ C)) x = edgesAt (edges w T \ C) x := by
      ext e
      simp only [mem_edgesAt, mem_sdiff]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun heP => hxc (mem_filter.2 ⟨hxT, e, heP, h2⟩)⟩, h2⟩
    rw [this]
    exact (isPM_iff_edgesAt.1 hM).2 x hxT

/-- **E2, the expansion inequality** (`proof.md` E2, paper Lemma `expansion`): for a simple cubic
`(w, T)` and `S ⊊ T`, `h(G) ≤ ∑_{configurations P} pm(G − S − W)`. -/
theorem hcTot_le_expansion (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hST : S ⊆ T) {t : V}
    (ht : t ∈ T) (htS : t ∉ S) : hcTot w T ≤ expSum w T S := by
  rw [hcTot_eq_card_of_simple hs, expSum]
  have e : ∑ P ∈ confSet w T S, pm w (T \ confCov T P) =
      ((confSet w T S).sigma fun P => pmSet w (T \ confCov T P)).card := by
    rw [card_sigma]; rfl
  rw [e]
  refine card_le_card_of_injOn
    (fun C => (⟨traceE S (edges w T \ C), (edges w T \ C) \ traceE S (edges w T \ C)⟩ :
      Σ _ : Finset (Sym2 V), Finset (Sym2 V))) ?_ ?_
  · intro C hC
    have hC' := mem_hcSet.1 (mem_coe.1 hC)
    exact mem_sigma.2 ⟨mem_confSet.2 (hc_trace_isConf hG hs hST ht htS hC'),
      mem_pmSet.2 (hc_rest_isPM hG hs hC')⟩
  · intro C₁ hC₁ C₂ hC₂ h
    have h1 := (mem_hcSet.1 (mem_coe.1 hC₁)).subset
    have h2 := (mem_hcSet.1 (mem_coe.1 hC₂)).subset
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨hP, hM'⟩ := h
    have hM : edges w T \ C₁ = edges w T \ C₂ := by
      have e1 : edges w T \ C₁ = traceE S (edges w T \ C₁) ∪
          ((edges w T \ C₁) \ traceE S (edges w T \ C₁)) :=
        (union_sdiff_of_subset (filter_subset _ _)).symm
      have e2 : edges w T \ C₂ = traceE S (edges w T \ C₂) ∪
          ((edges w T \ C₂) \ traceE S (edges w T \ C₂)) :=
        (union_sdiff_of_subset (filter_subset _ _)).symm
      rw [e1, e2]
      exact congrArg₂ (· ∪ ·) hP hM'
    rw [← sdiff_sdiff_eq_self h1, ← sdiff_sdiff_eq_self h2, hM]

end E2

/-! ### Edge counts -/

section Counts

variable {w : Sym2 V → ℕ} {T : Finset V}

/-- The neighbours inside a disjoint union. -/
theorem nbrs_union_eq (A B : Finset V) (v : V) :
    nbrs w (A ∪ B) v = nbrs w A v ∪ nbrs w B v := by
  ext t; simp only [mem_nbrs, mem_union]; tauto

theorem disjoint_nbrs_of_disjoint {A B : Finset V} (h : Disjoint A B) (v : V) :
    Disjoint (nbrs w A v) (nbrs w B v) :=
  disjoint_of_subset_left (nbrs_subset_self v) (disjoint_of_subset_right (nbrs_subset_self v) h)

/-- Double counting of the edges between `A` and `B`. -/
theorem sum_card_nbrs_comm (A B : Finset V) :
    ∑ a ∈ A, (nbrs w B a).card = ∑ b ∈ B, (nbrs w A b).card := by
  simp only [nbrs, card_eq_sum_ones, sum_filter]
  have e1 : ∀ a ∈ A, ∑ b ∈ B.erase a, (if w s(a, b) ≠ 0 then 1 else 0) =
      ∑ b ∈ B, (if w s(a, b) ≠ 0 ∧ a ≠ b then 1 else 0) := by
    intro a _
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext b; simp only [mem_filter, mem_erase]; tauto
  have e2 : ∀ b ∈ B, ∑ a ∈ A.erase b, (if w s(b, a) ≠ 0 then 1 else 0) =
      ∑ a ∈ A, (if w s(a, b) ≠ 0 ∧ a ≠ b then 1 else 0) := by
    intro b _
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext a; simp only [mem_filter, mem_erase, Sym2.eq_swap (a := b)]; tauto
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_comm]

/-- **Edges of a disjoint union**:
`e(A ∪ B) = e(A) + e(B) + ∑_{b ∈ B} #(neighbours of b in A)`. -/
theorem card_edges_union {A B : Finset V} (h : Disjoint A B) :
    (edges w (A ∪ B)).card = (edges w A).card + (edges w B).card +
      ∑ b ∈ B, (nbrs w A b).card := by
  have h1 := sum_card_nbrs (w := w) (A ∪ B)
  rw [sum_union h] at h1
  have hA : ∀ a ∈ A, (nbrs w (A ∪ B) a).card = (nbrs w A a).card + (nbrs w B a).card :=
    fun a _ => by rw [nbrs_union_eq, card_union_of_disjoint (disjoint_nbrs_of_disjoint h a)]
  have hB : ∀ b ∈ B, (nbrs w (A ∪ B) b).card = (nbrs w A b).card + (nbrs w B b).card :=
    fun b _ => by rw [nbrs_union_eq, card_union_of_disjoint (disjoint_nbrs_of_disjoint h b)]
  rw [sum_congr rfl hA, sum_congr rfl hB, sum_add_distrib, sum_add_distrib, sum_card_nbrs,
    sum_card_nbrs, sum_card_nbrs_comm A B] at h1
  omega

/-- **Handshake with the boundary**: in a simple cubic graph,
`|∂K| + 2e(K) = 3|K|` for `K ⊆ T`. -/
theorem cross_add_two_mul_edges (hG : IsCubicMG w T) (hs : IsSimpleMG w T) {K : Finset V}
    (hK : K ⊆ T) : (cross K (edges w T)).card + 2 * (edges w K).card = 3 * K.card := by
  have h1 := sum_card_edgesAt K (edges w T)
  rw [sum_congr rfl fun v hv => card_edgesAt_of_simple hG hs (hK hv), sum_const, smul_eq_mul]
    at h1
  have h2 : ∀ p ∈ edges w T, (K.filter (· ∈ p)).card =
      (if (K.filter (· ∈ p)).card = 1 then 1 else 0) +
        2 * (if (K.filter (· ∈ p)).card = 2 then 1 else 0) := by
    intro p _
    have := card_filter_mem_le_two K p
    interval_cases (K.filter (· ∈ p)).card <;> simp
  rw [sum_congr rfl h2, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter,
    ← card_eq_sum_ones, ← card_eq_sum_ones] at h1
  have h3 : (edges w T).filter (fun p => (K.filter (· ∈ p)).card = 2) = edges w K := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hp, h2⟩
      induction p using Sym2.ind with
      | h a b =>
        obtain ⟨-, -, hw, hab⟩ := mk_mem_edges.1 hp
        rw [card_filter_mk K hab] at h2
        refine mk_mem_edges.2 ⟨?_, ?_, hw, hab⟩
        · by_contra ha; rw [if_neg ha] at h2; split_ifs at h2 <;> omega
        · by_contra hb; rw [if_neg hb] at h2; split_ifs at h2 <;> omega
    · intro hp
      refine ⟨edges_subset_of_subset hK hp, ?_⟩
      induction p using Sym2.ind with
      | h a b =>
        obtain ⟨ha, hb, -, hab⟩ := mk_mem_edges.1 hp
        rw [card_filter_mk K hab, if_pos ha, if_pos hb]
  rw [h3] at h1
  change (cross K (edges w T)).card + 2 * (edges w K).card = 3 * K.card
  unfold cross
  omega

/-- `2e(T \ U) + 3|U| = 3|T \ U| + 2e(U)` in a simple cubic graph. -/
theorem two_mul_edges_sdiff (hG : IsCubicMG w T) (hs : IsSimpleMG w T) {U : Finset V}
    (hU : U ⊆ T) : 2 * (edges w (T \ U)).card + 3 * U.card = 3 * (T \ U).card + 2 * (edges w U).card := by
  have h1 := cross_add_two_mul_edges hG hs hU
  have h2 := cross_add_two_mul_edges hG hs (sdiff_subset : T \ U ⊆ T)
  rw [cross_sdiff] at h2
  omega

/-- **The exponent of a child** `X = T \ U` of a simple cubic graph:
`k(X) = n + e(U) − 5/2·|U|`. -/
theorem kk_sdiff_cubic (hG : IsCubicMG w T) (hs : IsSimpleMG w T) {U : Finset V} (hU : U ⊆ T) :
    kk w (T \ U) = (T.card : ℝ) + (edges w U).card - 5 / 2 * U.card := by
  have h := two_mul_edges_sdiff hG hs hU
  have hc := card_sdiff hU
  have hle := card_le_card hU
  unfold kk
  have h' : (2 * (edges w (T \ U)).card + 3 * U.card : ℝ) =
      3 * (T \ U).card + 2 * (edges w U).card := by exact_mod_cast h
  have hc' : ((T \ U).card : ℝ) = T.card - U.card := by
    rw [hc, Nat.cast_sub hle]
  rw [hc'] at h' ⊢
  linarith

end Counts

/-! ### The configuration's vertices and the child exponent -/

section Child

variable {w : Sym2 V → ℕ} {T S : Finset V} {P : Finset (Sym2 V)}

theorem confCov_subset (T : Finset V) (P : Finset (Sym2 V)) : confCov T P ⊆ T := filter_subset _ _

theorem IsConf.subset_confCov (hP : IsConf w T S P) (hST : S ⊆ T) : S ⊆ confCov T P := by
  intro x hx
  obtain ⟨e, he⟩ := card_eq_one.1 (hP.cover x hx)
  have hmem : e ∈ edgesAt P x := by rw [he]; exact mem_singleton_self e
  exact mem_filter.2 ⟨hST hx, e, (mem_edgesAt.1 hmem).1, (mem_edgesAt.1 hmem).2⟩

/-- A covered vertex outside `S` is adjacent to a vertex of `S` (through its edge of `P`). -/
theorem IsConf.exists_nbr (hP : IsConf w T S P) {y : V} (hy : y ∈ confCov T P) (hyS : y ∉ S) :
    ∃ x ∈ S, s(x, y) ∈ P := by
  obtain ⟨-, e, he, hye⟩ := mem_filter.1 hy
  obtain ⟨-, x, hx, hxe⟩ := mem_filter.1 (hP.sub he)
  have hxy : x ≠ y := fun h => hyS (h ▸ hx)
  refine ⟨x, hx, ?_⟩
  have : e = s(x, y) := (Sym2.mem_and_mem_iff hxy).1 ⟨hxe, hye⟩
  rw [← this]; exact he

/-- **The child exponent** (`proof.md` E2): if every outside vertex has at most one neighbour in
`S` (the boundary edges of `S` end at distinct vertices), then for a configuration `P` with
`W = confCov T P \ S` (so `|W| = |L|`),
`k(G − S − W) = n + e(S) − 5/2·|S| − 3/2·|W| + e(W)`. This holds for every `W`, independent or
not (PLAN §7.4). -/
theorem kk_child (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hST : S ⊆ T)
    (hdist : ∀ y ∈ T, y ∉ S → (nbrs w S y).card ≤ 1) (hP : IsConf w T S P) :
    kk w (T \ confCov T P) = (T.card : ℝ) + (edges w S).card - 5 / 2 * S.card -
      3 / 2 * (confCov T P \ S).card + (edges w (confCov T P \ S)).card := by
  have hU : confCov T P = S ∪ (confCov T P \ S) := (union_sdiff_of_subset (hP.subset_confCov hST)).symm
  have hdisj : Disjoint S (confCov T P \ S) := disjoint_sdiff
  have hone : ∀ y ∈ confCov T P \ S, (nbrs w S y).card = 1 := by
    intro y hy
    obtain ⟨hyc, hyS⟩ := mem_sdiff.1 hy
    obtain ⟨x, hx, hxy⟩ := hP.exists_nbr hyc hyS
    have hxyE := (mem_filter.1 (hP.sub hxy)).1
    have hxn : x ∈ nbrs w S y := by
      obtain ⟨-, -, hw, hne⟩ := mk_mem_edges.1 hxyE
      exact mem_nbrs.2 ⟨hne, hx, by rw [Sym2.eq_swap]; exact hw⟩
    have := hdist y (confCov_subset T P hyc) hyS
    have := card_pos.2 ⟨x, hxn⟩
    omega
  have he : (edges w (confCov T P)).card = (edges w S).card + (edges w (confCov T P \ S)).card +
      (confCov T P \ S).card := by
    conv_lhs => rw [hU]
    rw [card_edges_union hdisj, sum_congr rfl hone, sum_const, smul_eq_mul, mul_one]
  have hc : (confCov T P).card = S.card + (confCov T P \ S).card := by
    conv_lhs => rw [hU]
    rw [card_union_of_disjoint hdisj]
  rw [kk_sdiff_cubic hG hs (confCov_subset T P), he, hc]
  push_cast
  ring

end Child

/-! ### The child bound -/

section ChildBound

variable {w : Sym2 V → ℕ}

/-- **Components of a child are in the class** (for a connected graph of maximum degree 3, such as
a cubic graph, which itself is not in the class). -/
theorem comp_inClass {g : ℕ} {T U K : Finset V} (hconn : GConn w T)
    (hdeg : ∀ v ∈ T, (nbrs w T v).card ≤ 3) (hgirth : GirthGe g w T) (hU : U ⊆ T)
    (hUne : U.Nonempty) (hK : K ∈ comps w (T \ U)) : InClass g w K := by
  have hKS' : K ⊆ T := (subset_of_mem_comps hK).trans sdiff_subset
  refine ⟨gconn_of_mem_comps hK, fun v hv => ?_, hgirth.mono hKS', ?_⟩
  · exact (card_le_card (nbrs_subset_of_subset hKS' v)).trans (hdeg v (hKS' hv))
  obtain ⟨v, hv, u, huT, hadj⟩ := comp_adj_core hconn hU hUne hK
  refine ⟨v, hv, ?_⟩
  have hu : u ∉ K := fun h => (mem_sdiff.1 (subset_of_mem_comps hK h)).2 huT
  have hsub : nbrs w K v ⊆ (nbrs w T v).erase u := by
    intro t ht
    rw [mem_erase]
    exact ⟨fun e => hu (e ▸ (mem_nbrs.1 ht).2.1), nbrs_subset_of_subset hKS' v ht⟩
  have hu' : u ∈ nbrs w T v := (gAdj_iff.1 hadj).2
  calc (nbrs w K v).card ≤ ((nbrs w T v).erase u).card := card_le_card hsub
    _ = (nbrs w T v).card - 1 := card_erase_of_mem hu'
    _ ≤ 2 := by have := hdeg v (hKS' hv); omega

/-- **The child bound applies** (`proof.md` E2, the three non-excess cases):
* a component of `X` is not isomorphic to a member of `E*` (Theorem B\* for it, `φ ≤ 1` for the
  others);
* two distinct components are not isomorphic to `K₂`, `C₆` or `J` (Theorem B for both);
* a component of `X` has odd order (`pm(X) = 0`). -/
def ChildGood (w : Sym2 V → ℕ) (X : Finset V) : Prop :=
  (∃ K ∈ comps w X, ¬ IsoExc (memL MSBStar) w K) ∨
    (∃ K₁ ∈ comps w X, ∃ K₂ ∈ comps w X, K₁ ≠ K₂ ∧ ¬ IsoExc (memL MSB) w K₁ ∧
      ¬ IsoExc (memL MSB) w K₂) ∨
    (∃ K ∈ comps w X, Odd K.card)

/-- **An excess child** (`proof.md` E2): `X` is a single member of `E*`, or `X` has exactly two
components, a member of `E*` and one of `K₂, C₆, J` (up to isomorphism, `IsoExc` with the member
lists `MSBStar` and `MSB` of the library). -/
def Excess (w : Sym2 V → ℕ) (X : Finset V) : Prop :=
  (comps w X = {X} ∧ IsoExc (memL MSBStar) w X) ∨
    ∃ K₁ K₂ : Finset V, K₁ ≠ K₂ ∧ comps w X = {K₁, K₂} ∧ IsoExc (memL MSBStar) w K₁ ∧
      IsoExc (memL MSB) w K₂

/-- The child bound in real form: `φ(X) ≤ α^{−2}`. -/
theorem phi_child_le {T U : Finset V} (hconn : GConn w T) (hdeg : ∀ v ∈ T, (nbrs w T v).card ≤ 3)
    (hgirth : GirthGe 5 w T) (hU : U ⊆ T) (hUne : U.Nonempty) (hgood : ChildGood w (T \ U)) :
    phi w (T \ U) ≤ (alpha ^ 2)⁻¹ := by
  have hcl : ∀ K ∈ comps w (T \ U), InClass 5 w K :=
    fun K hK => comp_inClass hconn hdeg hgirth hU hUne hK
  have hle1 : ∀ K ∈ comps w (T \ U), phi w K ≤ 1 := fun K hK => phi_le_one_g5 w (hcl K hK)
  have hprod : ∀ s ⊆ comps w (T \ U), ∏ K ∈ s, phi w K ≤ 1 := fun s hs =>
    prod_le_one (fun K _ => phi_nonneg w K) (fun K hK => hle1 K (hs hK))
  have hprod0 : ∀ s : Finset (Finset V), 0 ≤ ∏ K ∈ s, phi w K :=
    fun s => prod_nonneg fun K _ => phi_nonneg w K
  rcases hgood with ⟨K, hK, hKe⟩ | ⟨K₁, hK₁, K₂, hK₂, hne, h₁, h₂⟩ | ⟨K, hK, hodd⟩
  · rw [phi_eq_prod_comps, ← mul_prod_erase _ _ hK]
    calc phi w K * ∏ K' ∈ (comps w (T \ U)).erase K, phi w K'
        ≤ (alpha ^ 2)⁻¹ * 1 :=
          mul_le_mul (thmBStar w K (hcl K hK) hKe) (hprod _ (erase_subset _ _)) (hprod0 _)
            (inv_alpha_pow_pos 2).le
      _ = (alpha ^ 2)⁻¹ := mul_one _
  · rw [phi_eq_prod_comps, ← mul_prod_erase _ _ hK₁,
      ← mul_prod_erase _ _ (mem_erase.2 ⟨hne.symm, hK₂⟩)]
    have hb1 := theoremB w K₁ (hcl K₁ hK₁) h₁
    have hb2 := theoremB w K₂ (hcl K₂ hK₂) h₂
    calc phi w K₁ * (phi w K₂ * ∏ K' ∈ ((comps w (T \ U)).erase K₁).erase K₂, phi w K')
        ≤ alpha⁻¹ * (alpha⁻¹ * 1) := by
          refine mul_le_mul hb1 (mul_le_mul hb2 (hprod _ ((erase_subset _ _).trans
            (erase_subset _ _))) (hprod0 _) inv_alpha_pos.le) (mul_nonneg (phi_nonneg w K₂)
            (hprod0 _)) inv_alpha_pos.le
      _ = (alpha ^ 2)⁻¹ := by rw [mul_one, ← mul_inv, sq]
  · rw [phi_eq_zero_of_odd_comp hK hodd]
    exact (inv_alpha_pow_pos 2).le

/-- **The child bound** (`proof.md` E2), in the integer form of Theorem B\*:
`4·pm(X)³ ≤ 2^{e(X) − |X|/2}`, i.e. `pm(X) ≤ α^{−2}·α^{k(X)}`, for a good child `X = T \ U` of a
connected graph `(w, T)` of maximum degree 3 and girth at least 5. -/
theorem child_bound_bstar {T U : Finset V} (hconn : GConn w T)
    (hdeg : ∀ v ∈ T, (nbrs w T v).card ≤ 3) (hgirth : GirthGe 5 w T) (hU : U ⊆ T)
    (hUne : U.Nonempty) (hgood : ChildGood w (T \ U)) :
    4 * pm w (T \ U) ^ 3 ≤ 2 ^ ((edges w (T \ U)).card - (T \ U).card / 2) :=
  (phi_le_invAlphaSq_iff _).1 (phi_child_le hconn hdeg hgirth hU hUne hgood)

/-- The child bound as a bound on `pm`: `pm(X) ≤ α^{k(X) − 2}` (real exponent). -/
theorem pm_child_le {T U : Finset V} (hconn : GConn w T) (hdeg : ∀ v ∈ T, (nbrs w T v).card ≤ 3)
    (hgirth : GirthGe 5 w T) (hU : U ⊆ T) (hUne : U.Nonempty) (hgood : ChildGood w (T \ U)) :
    (pm w (T \ U) : ℝ) ≤ alpha ^ (kk w (T \ U) - 2) := by
  have h := phi_child_le hconn hdeg hgirth hU hUne hgood
  have hpos : 0 < alpha ^ (-(kk w (T \ U))) := Real.rpow_pos_of_pos alpha_pos _
  rw [phi, ← le_div_iff₀ hpos] at h
  refine h.trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_neg alpha_pos.le, ← Real.rpow_sub alpha_pos]
  congr 1
  push_cast
  ring

end ChildBound

/-! ### Good or excess: the component bound -/

section Dichotomy

variable {w : Sym2 V → ℕ} {T : Finset V}

/-- The boundary of a component of a child lies in the boundary of the frame. -/
theorem cross_comp_subset {U K : Finset V} (hK : K ∈ comps w (T \ U)) :
    cross K (edges w T) ⊆ cross U (edges w T) := by
  intro p hp
  obtain ⟨hpE, hp1⟩ := mem_cross.1 hp
  have hKX : K ⊆ T \ U := subset_of_mem_comps hK
  refine mem_cross.2 ⟨hpE, ?_⟩
  induction p using Sym2.ind with
  | h a b =>
    obtain ⟨ha, hb, hw, hab⟩ := mk_mem_edges.1 hpE
    have key : ∀ x y, x ∈ T → y ∈ T → x ≠ y → w s(x, y) ≠ 0 → x ∈ K → y ∉ K → y ∈ U := by
      intro x y hx hy hxy hwxy hxK hyK
      by_contra hyU
      apply hyK
      have hxX := hKX hxK
      have hyX : y ∈ T \ U := mem_sdiff.2 ⟨hy, hyU⟩
      rw [eq_compOf_of_mem_comps hK hxK, same_comp_of_adj hxX hyX hxy hwxy]
      exact self_mem_compOf hyX
    rcases (cross_mk_iff K hab).1 hp1 with ⟨haK, hbK⟩ | ⟨haK, hbK⟩
    · have hbU := key a b ha hb hab hw haK hbK
      have haU : a ∉ U := (mem_sdiff.1 (hKX haK)).2
      exact (cross_mk_iff U hab).2 (Or.inr ⟨haU, hbU⟩)
    · have haU := key b a hb ha (Ne.symm hab) (by rw [Sym2.eq_swap]; exact hw) hbK haK
      have hbU : b ∉ U := (mem_sdiff.1 (hKX hbK)).2
      exact (cross_mk_iff U hab).2 (Or.inl ⟨haU, hbU⟩)

/-- Distinct components of a child have disjoint boundaries. -/
theorem cross_comps_disjoint {U K₁ K₂ : Finset V} (hK₁ : K₁ ∈ comps w (T \ U))
    (hK₂ : K₂ ∈ comps w (T \ U)) (hne : K₁ ≠ K₂) :
    Disjoint (cross K₁ (edges w T)) (cross K₂ (edges w T)) := by
  rw [disjoint_left]
  intro p hp₁ hp₂
  have hd := comps_disjoint hK₁ hK₂ hne
  have hX₁ : K₁ ⊆ T \ U := subset_of_mem_comps hK₁
  have hX₂ : K₂ ⊆ T \ U := subset_of_mem_comps hK₂
  obtain ⟨hpE, h₁⟩ := mem_cross.1 hp₁
  obtain ⟨-, h₂⟩ := mem_cross.1 hp₂
  have hU := mem_cross.1 (cross_comp_subset hK₁ hp₁)
  induction p using Sym2.ind with
  | h a b =>
    obtain ⟨-, -, -, hab⟩ := mk_mem_edges.1 hpE
    rcases (cross_mk_iff K₁ hab).1 h₁ with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
    rcases (cross_mk_iff K₂ hab).1 h₂ with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact disjoint_left.1 hd ha1 ha2
    · -- `a ∈ K₁`, `b ∈ K₂`: both ends outside `U`
      have := (cross_mk_iff U hab).1 hU.2
      rcases this with ⟨haU, -⟩ | ⟨-, hbU⟩
      · exact (mem_sdiff.1 (hX₁ ha1)).2 haU
      · exact (mem_sdiff.1 (hX₂ hb2)).2 hbU
    · have := (cross_mk_iff U hab).1 hU.2
      rcases this with ⟨haU, -⟩ | ⟨-, hbU⟩
      · exact (mem_sdiff.1 (hX₂ ha2)).2 haU
      · exact (mem_sdiff.1 (hX₁ hb1)).2 hbU
    · exact disjoint_left.1 hd hb1 hb2

/-- **The component bound** (`proof.md` E6, clean-room fix): in a 3-edge-connected simple cubic
graph, if the frame `U` sends at most 10 edges out and every component of `T \ U` is even, there
are at most two components. -/
theorem card_comps_le_two (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    {U : Finset V} (hU : U ⊆ T) (hUne : U.Nonempty) (hdef : 3 * U.card ≤ 2 * (edges w U).card + 10)
    (heven : ∀ K ∈ comps w (T \ U), Even K.card) : (comps w (T \ U)).card ≤ 2 := by
  have hfour : ∀ K ∈ comps w (T \ U), 4 ≤ (cross K (edges w T)).card := by
    intro K hK
    have hKT : K ⊆ T := (subset_of_mem_comps hK).trans sdiff_subset
    obtain ⟨a, ha⟩ := nonempty_of_mem_comps hK
    obtain ⟨u, hu⟩ := hUne
    have huK : u ∉ K := fun h => (mem_sdiff.1 (subset_of_mem_comps hK h)).2 hu
    have h3 := hec K hKT a ha u (hU hu) huK
    have hpar := cross_add_two_mul_edges hG hs hKT
    obtain ⟨j, hj⟩ := heven K hK
    omega
  have hsum : ∑ K ∈ comps w (T \ U), (cross K (edges w T)).card ≤ (cross U (edges w T)).card := by
    rw [← card_biUnion (fun K₁ hK₁ K₂ hK₂ hne => cross_comps_disjoint hK₁ hK₂ hne)]
    exact card_le_card (biUnion_subset.2 fun K hK => cross_comp_subset hK)
  have hU' := cross_add_two_mul_edges hG hs hU
  have h4 : 4 * (comps w (T \ U)).card ≤ ∑ K ∈ comps w (T \ U), (cross K (edges w T)).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hfour
  omega

/-- **Every child is good or excess** (`proof.md` E2/E6): in a 3-edge-connected simple cubic graph
of girth at least 5, for a frame `U` sending at most 10 edges out and a nonempty child `T \ U`. -/
theorem childGood_or_excess (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    {U : Finset V} (hU : U ⊆ T) (hUne : U.Nonempty) (hX : (T \ U).Nonempty)
    (hdef : 3 * U.card ≤ 2 * (edges w U).card + 10) :
    ChildGood w (T \ U) ∨ Excess w (T \ U) := by
  by_cases h1 : ∃ K ∈ comps w (T \ U), ¬ IsoExc (memL MSBStar) w K
  · exact Or.inl (Or.inl h1)
  by_cases h3 : ∃ K ∈ comps w (T \ U), Odd K.card
  · exact Or.inl (Or.inr (Or.inr h3))
  push_neg at h1 h3
  have heven : ∀ K ∈ comps w (T \ U), Even K.card := fun K hK => Nat.not_odd_iff_even.1 (h3 K hK)
  have hle := card_comps_le_two hG hs hec hU hUne hdef heven
  have hpos : 0 < (comps w (T \ U)).card := by
    obtain ⟨x, hx⟩ := hX
    exact card_pos.2 ⟨compOf w (T \ U) x, mem_comps.2 ⟨x, hx, rfl⟩⟩
  have hcover := comps_biUnion (w := w) (T \ U)
  interval_cases hc : (comps w (T \ U)).card
  · obtain ⟨K, hK⟩ := card_eq_one.1 hc
    have hKX : K = T \ U := by
      rw [hK, singleton_biUnion] at hcover
      exact hcover
    rw [hKX] at hK
    exact Or.inr (Or.inl ⟨hK, h1 _ (by rw [hK]; exact mem_singleton_self _)⟩)
  · obtain ⟨K₁, K₂, hne, hK⟩ := card_eq_two.1 hc
    have hK₁ : K₁ ∈ comps w (T \ U) := by rw [hK]; simp
    have hK₂ : K₂ ∈ comps w (T \ U) := by rw [hK]; simp
    by_cases e₂ : IsoExc (memL MSB) w K₂
    · exact Or.inr (Or.inr ⟨K₁, K₂, hne, hK, h1 K₁ hK₁, e₂⟩)
    by_cases e₁ : IsoExc (memL MSB) w K₁
    · exact Or.inr (Or.inr ⟨K₂, K₁, hne.symm, by rw [hK, pair_comm], h1 K₂ hK₂, e₁⟩)
    exact Or.inl (Or.inr (Or.inl ⟨K₁, hK₁, K₂, hK₂, hne, e₁, e₂⟩))

end Dichotomy

end Eppstein
