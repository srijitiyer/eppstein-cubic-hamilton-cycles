import EppsteinPentAdj
import EppsteinTheoremD5

/-!
# Corollary D6: girth at least 7 (Milestone 7)

`proof.md` Corollary D6, paper Proposition `girth7`. Every 3-edge-connected simple cubic graph of
girth at least 7 on `n ≥ 16` vertices has `pm(G) ≤ 2^{(n−2)/3}` (`pm_le_girth7`, integer form
`pm(G)³ ≤ 2^{n−2}`), hence `h(G) ≤ pm(G) ≤ 2^⌊n/3⌋` (`hcTot_le_girth7`).

*Proof.* For an edge `uv`, `pm(G) = pm(G − uv) + pm(G − u − v)` (`pm_eq_del_add`). Both graphs are
connected (`isConnMG_del`; `conn_del2`: 3-edge-connectivity), have maximum degree 3, girth at least
7 and a vertex of degree 2, so they are in `𝒢₇`; they have at least 14 vertices, while the members
of `E₇` have at most 12. Theorem D5 gives `φ ≤ 0.529` for both, with `k(G − uv) = n − 1` and
`k(G − u − v) = n − 4`, so `pm(G) ≤ 0.529(α^{n−1} + α^{n−4}) < α^{n−2}` (`ineq_D6`).

Also: `conn_del2` (3-edge-connected cubic `G`, `u ∼ v` ⇒ `G − u − v` connected) and
`hcTot_le_pm` (`h(G) ≤ pm(G)` for simple cubic `G`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset Cl

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {T : Finset V}

/-! ### `h(G) ≤ pm(G)` -/

/-- **`h(G) ≤ pm(G)`** for a simple cubic graph: the complement of a Hamilton cycle is a perfect
matching. -/
theorem hcTot_le_pm (hG : IsCubicMG w T) (hs : IsSimpleMG w T) : hcTot w T ≤ pm w T := by
  rw [hcTot_eq_card_of_simple hs, pm, pmSet]
  refine card_le_card_of_injOn (fun C => edges w T \ C) (fun C hC => ?_) (fun C₁ hC₁ C₂ hC₂ h => ?_)
  · have hpm := isPM_compl_hc hG hs (mem_hcSet.1 (mem_coe.1 hC))
    exact mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 hpm.1, hpm⟩)
  · have h1 := (mem_hcSet.1 (mem_coe.1 hC₁)).subset
    have h2 := (mem_hcSet.1 (mem_coe.1 hC₂)).subset
    simp only at h
    rw [← sdiff_sdiff_eq_self h1, ← sdiff_sdiff_eq_self h2, h]

/-! ### `pm(G) = pm(G − uv) + pm(G − u − v)` -/

theorem edges_delEdge_of_not_mem {e : Sym2 V} {S : Finset V} (h : e ∉ S.sym2) :
    edges (delEdge w e) S = edges w S := by
  ext p
  rw [mem_edges_delEdge]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', fun hp => h (hp ▸ (mem_edges.1 h').1)⟩⟩

theorem pm_delEdge_of_not_mem {e : Sym2 V} {S : Finset V} (h : e ∉ S.sym2) :
    pm (delEdge w e) S = pm w S := by
  have hE := edges_delEdge_of_not_mem (w := w) h
  unfold pm
  congr 1
  ext M
  rw [mem_pmSet, mem_pmSet]
  unfold IsPM
  rw [hE]

/-- **`pm(G) = pm(G − uv) + pm(G − u − v)`.** -/
theorem pm_eq_del_add {u v : V} (hu : u ∈ T) (hv : v ∈ nbrs w T u) :
    pm w T = pm (delEdge w s(u, v)) T + pm w ((T.erase u).erase v) := by
  have hnb : nbrs (delEdge w s(u, v)) T u = (nbrs w T u).erase v := by
    ext t
    simp only [mem_nbrs, mem_erase, delEdge]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have : s(u, t) ≠ s(u, v) := fun e => by rw [if_pos e] at h3; exact h3 rfl
      rw [if_neg this] at h3
      exact ⟨fun e => this (by rw [e]), h1, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      have : s(u, t) ≠ s(u, v) := fun e => h0 (Sym2.congr_right.1 e)
      exact ⟨h1, h2, by rw [if_neg this]; exact h3⟩
  rw [pm_expand hu, pm_expand (w := delEdge w s(u, v)) hu, hnb, ← add_sum_erase _ _ hv,
    add_comm]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  refine (pm_delEdge_of_not_mem ?_).symm
  intro h
  have := Finset.mem_sym2_iff.1 h u (Sym2.mem_mk_left u v)
  simp at this

/-! ### `G − u − v` is connected -/

/-- **`conn_del2`**: in a 3-edge-connected simple cubic graph, deleting the two ends of an edge
leaves a connected graph. (Each side of a split of `G − u − v` would be left by at most the four
edges at `u, v` in total, but 3-edge-connectivity needs at least three on each side.) -/
theorem conn_del2 (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T) {u v : V}
    (hu : u ∈ T) (hv : v ∈ nbrs w T u) (hbig : 3 ≤ T.card) : GConn w ((T.erase u).erase v) := by
  set T' := (T.erase u).erase v with hT'
  have hvT : v ∈ T := mem_S_of_nbrs hv
  have huv : u ≠ v := Ne.symm (ne_of_nbrs hv)
  have hT'T : T' ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have hcard : T'.card + 2 = T.card := by
    rw [hT', card_erase_of_mem (mem_erase.2 ⟨Ne.symm huv, hvT⟩), card_erase_of_mem hu]
    omega
  obtain ⟨x₀, hx₀⟩ : T'.Nonempty := card_pos.1 (by omega)
  refine ⟨⟨x₀, hx₀⟩, fun a ha b hb => ?_⟩
  by_contra hab
  -- the component `K` of `a` in `T'` and the rest `L`
  set K := compOf w T' a with hK
  set L := T' \ K with hL
  have hKT' : K ⊆ T' := compOf_subset a
  have haK : a ∈ K := self_mem_compOf ha
  have hbL : b ∈ L := mem_sdiff.2 ⟨hb, fun h => hab (mem_compOf.1 h).2⟩
  -- no edge between `K` and `L`
  have hKL : ∀ x ∈ K, ∀ y ∈ L, w s(x, y) = 0 := by
    intro x hxK y hyL
    by_contra hw
    obtain ⟨hyT', hyK⟩ := mem_sdiff.1 hyL
    have hxy : x ≠ y := fun e => hyK (e ▸ hxK)
    exact hyK (mem_compOf.2 ⟨hyT', (mem_compOf.1 hxK).2.tail ⟨hKT' hxK, hyT', hxy, hw⟩⟩)
  -- the edges leaving a part go to `u` or `v`
  have hcr : ∀ P ⊆ T', (∀ x ∈ P, ∀ y ∈ T' \ P, w s(x, y) = 0) →
      cross P (edges w T) ⊆ ((nbrs w T u ∩ P).image fun z => s(u, z)) ∪
        ((nbrs w T v ∩ P).image fun z => s(v, z)) := by
    intro P hP hno
    refine cross_subset_of fun x hx y hy hyP => ?_
    have hyT := mem_S_of_nbrs hy
    by_cases hyu : y = u
    · rw [hyu] at hy
      refine mem_union_left _ (mem_image.2 ⟨x, mem_inter.2 ⟨mem_nbrs_symm (hT'T (hP hx)) hy, hx⟩, ?_⟩)
      rw [hyu, Sym2.eq_swap]
    by_cases hyv : y = v
    · rw [hyv] at hy
      refine mem_union_right _ (mem_image.2 ⟨x, mem_inter.2 ⟨mem_nbrs_symm (hT'T (hP hx)) hy, hx⟩, ?_⟩)
      rw [hyv, Sym2.eq_swap]
    · have hyT' : y ∈ T' := mem_erase.2 ⟨hyv, mem_erase.2 ⟨hyu, hyT⟩⟩
      have h0 := hno x hx y (mem_sdiff.2 ⟨hyT', hyP⟩)
      exact absurd h0 (w_ne_zero_of_nbrs hy)
  have hcK := hcr K hKT' fun x hx y hy => hKL x hx y hy
  have hcL := hcr L sdiff_subset fun x hx y hy => by
    rw [Sym2.eq_swap]
    have : y ∈ K := by
      by_contra hyK
      exact (mem_sdiff.1 hy).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hy).1, hyK⟩)
    exact hKL y this x hx
  have h3K := hec K (hKT'.trans hT'T) a haK u hu (fun h => by
    have := hKT' h; rw [hT'] at this; simp at this)
  have h3L := hec L (sdiff_subset.trans hT'T) b hbL u hu (fun h => by
    have := (mem_sdiff.1 h).1; rw [hT'] at this; simp at this)
  have e1 := (card_le_card hcK).trans (card_union_le _ _)
  have e2 := (card_le_card hcL).trans (card_union_le _ _)
  have i1 := (card_image_le (s := nbrs w T u ∩ K) (f := fun z => s(u, z)))
  have i2 := (card_image_le (s := nbrs w T v ∩ K) (f := fun z => s(v, z)))
  have i3 := (card_image_le (s := nbrs w T u ∩ L) (f := fun z => s(u, z)))
  have i4 := (card_image_le (s := nbrs w T v ∩ L) (f := fun z => s(v, z)))
  -- `|N(u) ∩ T'| = |N(v) ∩ T'| = 2`
  have hKL' : Disjoint K L := disjoint_sdiff
  have hu2 : (nbrs w T u ∩ K).card + (nbrs w T u ∩ L).card ≤ 2 := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hKL'))]
    have hsub : nbrs w T u ∩ K ∪ nbrs w T u ∩ L ⊆ (nbrs w T u).erase v := by
      intro z hz
      have hzT' : z ∈ T' := by
        rcases mem_union.1 hz with h | h
        · exact hKT' (mem_inter.1 h).2
        · exact (mem_sdiff.1 (mem_inter.1 h).2).1
      have hzn : z ∈ nbrs w T u := by
        rcases mem_union.1 hz with h | h
        · exact (mem_inter.1 h).1
        · exact (mem_inter.1 h).1
      have hzv : z ≠ v := fun e => by rw [e, hT'] at hzT'; simp at hzT'
      exact mem_erase.2 ⟨hzv, hzn⟩
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem hv, card_nbrs_of_simple hG hs hu]
  have hv2 : (nbrs w T v ∩ K).card + (nbrs w T v ∩ L).card ≤ 2 := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hKL'))]
    have hu' : u ∈ nbrs w T v := mem_nbrs_symm hu hv
    have hsub : nbrs w T v ∩ K ∪ nbrs w T v ∩ L ⊆ (nbrs w T v).erase u := by
      intro z hz
      have hzT' : z ∈ T' := by
        rcases mem_union.1 hz with h | h
        · exact hKT' (mem_inter.1 h).2
        · exact (mem_sdiff.1 (mem_inter.1 h).2).1
      have hzn : z ∈ nbrs w T v := by
        rcases mem_union.1 hz with h | h
        · exact (mem_inter.1 h).1
        · exact (mem_inter.1 h).1
      have hzu : z ≠ u := fun e => by rw [e, hT'] at hzT'; simp at hzT'
      exact mem_erase.2 ⟨hzu, hzn⟩
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem hu', card_nbrs_of_simple hG hs hvT]
  omega

/-! ### Girth and the class for subgraphs -/

theorem GirthGe.of_delEdge {g : ℕ} {S : Finset V} (h : GirthGe g w S) (e : Sym2 V) :
    GirthGe g (delEdge w e) S := by
  intro a t ⟨h1, h2, h3, h4⟩
  refine h a t ⟨h1, h2, h3, h4.imp fun x y hxy => ⟨hxy.1, hxy.2.1, hxy.2.2.1, ?_⟩⟩
  have := hxy.2.2.2
  simp only [delEdge] at this
  split_ifs at this
  · exact absurd rfl this
  · exact this

/-- An exceptional member of `E₇` has at most 12 vertices. -/
theorem card_le_of_isoExc_D5 {w' : Sym2 V → ℕ} {S : Finset V} (h : IsoExc (memL MSD5) w' S) :
    S.card ≤ 12 := by
  obtain ⟨n, wM, hwM, e, he⟩ := h
  obtain ⟨M, hM, rfl, rfl⟩ := mem_memL hwM
  rw [he.card_eq, card_univ, Fintype.card_fin]
  have : ∀ M ∈ MSD5, M.n ≤ 12 := by decide
  exact this M hM

/-! ### Corollary D6 -/

/-- **Corollary D6** (`proof.md` D6, paper Proposition `girth7`): a 3-edge-connected simple cubic
graph of girth at least 7 on `n ≥ 16` vertices has `pm(G) ≤ 2^{(n−2)/3}`, in integer form
`pm(G)³ ≤ 2^{n−2}`. -/
theorem pm_le_girth7 (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hg : GirthGe 7 w T) (hn : 16 ≤ T.card) : pm w T ^ 3 ≤ 2 ^ (T.card - 2) := by
  obtain ⟨u, hu⟩ : T.Nonempty := card_pos.1 (by omega)
  have h3 : ∀ x ∈ T, (nbrs w T x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  obtain ⟨v, hv⟩ : (nbrs w T u).Nonempty := card_pos.1 (by rw [h3 u hu]; norm_num)
  have hvT := mem_S_of_nbrs hv
  have huv : u ≠ v := Ne.symm (ne_of_nbrs hv)
  have he : s(u, v) ∈ edges w T := mem_edges_of_nbrs hu hv
  set n := T.card with hn'
  -- the edge count
  have hE : 2 * (edges w T).card = 3 * n := by
    rw [← sum_card_nbrs, sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]
  -- `G − uv`
  have hdeg_del : ∀ x ∈ T, (nbrs (delEdge w s(u, v)) T x).card ≤ 3 := by
    intro x hx
    refine (card_le_card fun t ht => ?_).trans (h3 x hx).le
    obtain ⟨h1, h2, h3'⟩ := mem_nbrs.1 ht
    refine mem_nbrs.2 ⟨h1, h2, fun h0 => h3' ?_⟩
    simp only [delEdge]; split_ifs <;> simp [h0]
  have hconn₁ : GConn (delEdge w s(u, v)) T := by
    refine ⟨⟨u, hu⟩, fun a ha b hb => ?_⟩
    refine (isConnMG_del hec s(u, v) a ha b hb).mono fun x y hxy => ?_
    obtain ⟨hx, hy, hw, hne⟩ := mk_mem_edges.1 hxy
    exact ⟨hx, hy, hne, hw⟩
  have hu₁ : (nbrs (delEdge w s(u, v)) T u).card = 2 := by
    have : nbrs (delEdge w s(u, v)) T u = (nbrs w T u).erase v := by
      ext t
      simp only [mem_nbrs, mem_erase, delEdge]
      constructor
      · rintro ⟨h1, h2, h3'⟩
        have : s(u, t) ≠ s(u, v) := fun e => by rw [if_pos e] at h3'; exact h3' rfl
        rw [if_neg this] at h3'
        exact ⟨fun e => this (by rw [e]), h1, h2, h3'⟩
      · rintro ⟨h0, h1, h2, h3'⟩
        have : s(u, t) ≠ s(u, v) := fun e => h0 (Sym2.congr_right.1 e)
        exact ⟨h1, h2, by rw [if_neg this]; exact h3'⟩
    rw [this, card_erase_of_mem hv, h3 u hu]
  have hcls₁ : InClass 7 (delEdge w s(u, v)) T :=
    ⟨hconn₁, hdeg_del, hg.of_delEdge _, ⟨u, hu, by rw [hu₁]⟩⟩
  have hnexc₁ : ¬ IsoExc (memL MSD5) (delEdge w s(u, v)) T := fun h => by
    have := card_le_of_isoExc_D5 h; omega
  have hphi₁ := thmD5 _ T hcls₁ hnexc₁
  have hkk₁ : kk (delEdge w s(u, v)) T = (n : ℝ) - 1 := by
    have hcardE : (edges (delEdge w s(u, v)) T).card + 1 = (edges w T).card := by
      have : edges (delEdge w s(u, v)) T = (edges w T).erase s(u, v) := by
        ext p; rw [mem_edges_delEdge, Finset.mem_erase, and_comm]
      rw [this, Finset.card_erase_add_one he]
    unfold kk
    have h1 : ((edges (delEdge w s(u, v)) T).card : ℝ) + 1 = (edges w T).card := by
      exact_mod_cast hcardE
    have h2 : (2 * (edges w T).card : ℝ) = 3 * n := by exact_mod_cast hE
    linarith
  -- `G − u − v`
  have hS₂ : (T.erase u).erase v ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have hcard₂ : ((T.erase u).erase v).card + 2 = n := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm huv, hvT⟩), card_erase_of_mem hu]
    omega
  obtain ⟨a₁, ha₁⟩ : ((nbrs w T u).erase v).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem hv, h3 u hu]; norm_num)
  obtain ⟨ha₁v, ha₁u⟩ := mem_erase.1 ha₁
  have ha₁T := mem_S_of_nbrs ha₁u
  have ha₁S : a₁ ∈ (T.erase u).erase v := mem_erase.2 ⟨ha₁v, mem_erase.2 ⟨ne_of_nbrs ha₁u, ha₁T⟩⟩
  have hcls₂ : InClass 7 w ((T.erase u).erase v) := by
    refine ⟨conn_del2 hG hs hec hu hv (by omega), fun x hx => ?_, hg.mono hS₂, ⟨a₁, ha₁S, ?_⟩⟩
    · exact (card_le_card (nbrs_subset_of_subset hS₂ x)).trans (h3 x (hS₂ hx)).le
    · have hsub : nbrs w ((T.erase u).erase v) a₁ ⊆ (nbrs w T a₁).erase u := by
        intro t ht
        obtain ⟨h1, h2, h3'⟩ := mem_nbrs.1 ht
        obtain ⟨-, h2'⟩ := mem_erase.1 h2
        obtain ⟨htu, htT⟩ := mem_erase.1 h2'
        exact mem_erase.2 ⟨htu, mem_nbrs.2 ⟨h1, htT, h3'⟩⟩
      refine (card_le_card hsub).trans ?_
      rw [card_erase_of_mem (mem_nbrs_symm hu ha₁u), h3 a₁ ha₁T]
  have hnexc₂ : ¬ IsoExc (memL MSD5) w ((T.erase u).erase v) := fun h => by
    have := card_le_of_isoExc_D5 h; omega
  have hphi₂ := thmD5 w _ hcls₂ hnexc₂
  have hkk₂ : kk w ((T.erase u).erase v) = (n : ℝ) - 4 := by
    have e1 := card_edges_erase (w := w) hu
    have e2 := card_edges_erase (w := w) (S := T.erase u) (mem_erase.2 ⟨Ne.symm huv, hvT⟩)
    have hnv : (nbrs w (T.erase u) v).card = 2 := by
      rw [nbrs_erase_eq, card_erase_of_mem (mem_nbrs_symm hu hv), h3 v hvT]
    rw [h3 u hu] at e1
    rw [hnv] at e2
    unfold kk
    have h1 : ((edges w ((T.erase u).erase v)).card : ℝ) + 5 = (edges w T).card := by
      exact_mod_cast (by omega : (edges w ((T.erase u).erase v)).card + 5 = (edges w T).card)
    have h2 : (2 * (edges w T).card : ℝ) = 3 * n := by exact_mod_cast hE
    have h4 : (((T.erase u).erase v).card : ℝ) + 2 = n := by exact_mod_cast hcard₂
    linarith
  -- the bound
  have hpm : ∀ {w' : Sym2 V → ℕ} {S : Finset V}, phi w' S ≤ beta7 →
      (pm w' S : ℝ) ≤ beta7 * alpha ^ (kk w' S) := by
    intro w' S h
    have hpos : 0 < alpha ^ (-(kk w' S)) := Real.rpow_pos_of_pos alpha_pos _
    rw [phi, ← le_div_iff₀ hpos] at h
    refine h.trans (le_of_eq ?_)
    rw [Real.rpow_neg alpha_pos.le, div_inv_eq_mul]
  have b₁ := hpm hphi₁
  have b₂ := hpm hphi₂
  rw [hkk₁] at b₁
  rw [hkk₂] at b₂
  have hsplit := pm_eq_del_add (w := w) hu hv
  have hA : alpha ^ ((n : ℝ) - 2) = alpha ^ (n - 2) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast [show 2 ≤ n by omega]; ring
  have e1 : alpha ^ ((n : ℝ) - 1) = alpha ^ (n - 2) * alpha := by
    rw [← hA, ← Real.rpow_add_one alpha_pos.ne']; congr 1; ring
  have e4 : alpha ^ ((n : ℝ) - 4) = alpha ^ (n - 2) * (alpha ^ 2)⁻¹ := by
    rw [← hA, ← Real.rpow_natCast alpha 2, ← Real.rpow_neg alpha_pos.le, ← Real.rpow_add alpha_pos]
    congr 1; push_cast; ring
  rw [e1] at b₁
  rw [e4] at b₂
  have hlt : (pm w T : ℝ) < alpha ^ (n - 2) := by
    have hsum : (pm w T : ℝ) ≤ beta7 * (alpha ^ (n - 2) * alpha) +
        beta7 * (alpha ^ (n - 2) * (alpha ^ 2)⁻¹) := by
      rw [hsplit]; push_cast; linarith
    have hD := ineq_D6
    have hpos := alpha_pow_pos (n - 2)
    calc (pm w T : ℝ) ≤ alpha ^ (n - 2) * (beta7 * (alpha + (alpha ^ 2)⁻¹)) := by
          linarith [hsum]
      _ < alpha ^ (n - 2) * 1 := mul_lt_mul_of_pos_left hD hpos
      _ = alpha ^ (n - 2) := mul_one _
  have hcube : (pm w T : ℝ) ^ 3 < 2 ^ (n - 2) := by
    calc (pm w T : ℝ) ^ 3 < (alpha ^ (n - 2)) ^ 3 :=
          pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num)
      _ = 2 ^ (n - 2) := by rw [← pow_mul, mul_comm, pow_mul, alpha_cube]
  have : pm w T ^ 3 < 2 ^ (n - 2) := by exact_mod_cast hcube
  exact this.le

/-- **`h(G) ≤ 2^⌊n/3⌋` at girth 7** (`proof.md` D6, with `h ≤ pm`). -/
theorem hcTot_le_girth7 (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hg : GirthGe 7 w T) (hn : 16 ≤ T.card) : hcTot w T ≤ 2 ^ (T.card / 3) :=
  (hcTot_le_pm hG hs).trans (le_F_of_cube (pm_le_girth7 hG hs hec hg hn))

end Eppstein
