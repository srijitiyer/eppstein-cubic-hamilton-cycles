import EppsteinStep1

/-!
# Step 2 of Theorem M: 2-edge-cuts (Milestone 3)

`G` is a simple cubic multigraph without an edge cut of size at most one (`NoCut1`), and `K` is a
side of a 2-edge-cut. Then (`proof.md` Part B, Step 2):

* the cut edges `x₁y₁`, `x₂y₂` are disjoint and each side has a third vertex (`cut2Hyp_of`), so the
  exact product `Cut2Hyp` of Milestone 2 applies;
* **each side contributes at most `F(|X|)`** (`Cut2Hyp.side_le`): `G_X = G[X] + x₁x₂` is a cubic
  multigraph (`Cut2Hyp.cubicX`). If `x₁ ≁ x₂` it is simple and the induction hypothesis applies. If
  `x₁ ∼ x₂`, then `x₁x₂` is a digon of `G_X`; its outer neighbours `x₁', x₂'` are equal (then `G_X`
  has a bridge and the count is 0) or the digon path `x₁' x₁ x₂ x₂'` is contracted, and the count is
  at most `h(G_X', x₁'x₂') ≤ F(|X| - 1)`. This replaces the paper's peeling of the ladder.
* `step2`: `h(G, e) ≤ F(|X|)·F(|Y|) ≤ F(n)` for every edge `e` (inside a side, a cut edge, or
  `x₁x₂` itself, which lies on no Hamilton cycle).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- No edge cut of size at most one. -/
def NoCut1 (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  ∀ K ⊆ S, ∀ a ∈ K, ∀ b ∈ S, b ∉ K → 2 ≤ (cross K (edges w S)).card

theorem bigN_of_simple (hs : IsSimpleMG w S) : bigN w S = S.card := by
  have : digons w S = ∅ := by
    ext p; simp only [digons, mem_filter, Finset.not_mem_empty, iff_false, not_and]
    intro hp; rw [hs p hp]; norm_num
  rw [bigN, this, card_empty, add_zero]

theorem deg_sub {T : Finset V} (hT : T ⊆ S) {t : V} (ht : t ∈ T) :
    deg w S t = deg w T t + ∑ z ∈ S \ T, w s(t, z) := by
  rw [deg, deg]
  have h1 : T.erase t ⊆ S.erase t := erase_subset_erase t hT
  rw [← sum_sdiff h1, add_comm]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [mem_sdiff, mem_erase]
  constructor
  · rintro ⟨⟨hzt, hzS⟩, h⟩
    exact ⟨hzS, fun hzT => h ⟨hzt, hzT⟩⟩
  · rintro ⟨hzS, hzT⟩
    exact ⟨⟨fun e => hzT (e ▸ ht), hzS⟩, fun h => hzT h.2⟩

theorem cross_mk {K : Finset V} {f : Sym2 V} (hf : f ∈ cross K (edges w S)) :
    ∃ x y, x ∈ K ∧ y ∈ S ∧ y ∉ K ∧ f = s(x, y) ∧ w s(x, y) ≠ 0 := by
  obtain ⟨hfE, hf1⟩ := mem_cross.1 hf
  induction f using Sym2.ind with
  | h p q =>
    obtain ⟨hp, hq, hw, hpq⟩ := mk_mem_edges.1 hfE
    rcases (cross_mk_iff K hpq).1 hf1 with ⟨hpK, hqK⟩ | ⟨hpK, hqK⟩
    · exact ⟨p, q, hpK, hq, hqK, rfl, hw⟩
    · exact ⟨q, p, hqK, hp, hpK, Sym2.eq_swap, by rw [Sym2.eq_swap]; exact hw⟩

theorem mem_cross_of {K : Finset V} {a b : V} (ha : a ∈ K) (hb : b ∉ K) (haS : a ∈ S)
    (hab : b ∈ nbrs w S a) : s(a, b) ∈ cross K (edges w S) :=
  mem_cross.2 ⟨mem_edges_of_nbrs haS hab, (cross_mk_iff K (Ne.symm (ne_of_nbrs hab))).2
    (Or.inl ⟨ha, hb⟩)⟩

theorem exists_nbr_ne2 {v : V} (h3 : (nbrs w S v).card = 3) (p q : V) :
    ∃ t ∈ nbrs w S v, t ≠ p ∧ t ≠ q := by
  have h1 := pred_card_le_card_erase (s := nbrs w S v) (a := p)
  have h2 := pred_card_le_card_erase (s := (nbrs w S v).erase p) (a := q)
  obtain ⟨t, ht⟩ : (((nbrs w S v).erase p).erase q).Nonempty := card_pos.1 (by omega)
  obtain ⟨htq, ht'⟩ := mem_erase.1 ht
  obtain ⟨htp, htn⟩ := mem_erase.1 ht'
  exact ⟨t, htn, htp, htq⟩

theorem addEdge_swap (w : Sym2 V → ℕ) (x y : V) : addEdge w y x = addEdge w x y := by
  funext p
  simp only [addEdge, show s(y, x) = s(x, y) from Sym2.eq_swap]

theorem nbrs_addEdge_sub {T : Finset V} (hT : T ⊆ S) {x y v : V} (hxy : w s(x, y) ≠ 0) :
    nbrs (addEdge w x y) T v = (nbrs w S v).filter (· ∈ T) := by
  ext t
  simp only [mem_nbrs, mem_filter]
  constructor
  · rintro ⟨htv, htT, hw⟩
    refine ⟨⟨htv, hT htT, ?_⟩, htT⟩
    by_cases e : s(v, t) = s(x, y)
    · rw [e]; exact hxy
    · rwa [addEdge_ne e] at hw
  · rintro ⟨⟨htv, htS, hw⟩, htT⟩
    refine ⟨htv, htT, ?_⟩
    by_cases e : s(v, t) = s(x, y)
    · rw [e, addEdge_self]; omega
    · rwa [addEdge_ne e]

/-! ### The structure of a 2-edge-cut -/

/-- A vertex cannot carry both edges of a 2-edge-cut (else its third edge is a bridge). -/
theorem cut2_ne_of (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hnc : NoCut1 w S)
    {K : Finset V} (hK : K ⊆ S) {x y₁ y₂ : V} (hx : x ∈ K) (hy₁ : y₁ ∈ nbrs w S x)
    (hy₂ : y₂ ∈ nbrs w S x) (hy₁K : y₁ ∉ K) (hy₂K : y₂ ∉ K) (h12 : y₁ ≠ y₂)
    (hcut : cross K (edges w S) ⊆ {s(x, y₁), s(x, y₂)}) : False := by
  have hxS := hK hx
  obtain ⟨z, hz, hzy₁, hzy₂, hn⟩ := exists_third (card_nbrs_of_simple hG hs hxS) hy₁ hy₂ h12
  have hzK : z ∈ K := by
    by_contra hzK
    have := hcut (mem_cross_of hx hzK hxS hz)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact hzy₁ (Sym2.congr_right.1 h)
    · exact hzy₂ (Sym2.congr_right.1 h)
  have hzx : z ≠ x := ne_of_nbrs hz
  have h := hnc (K.erase x) ((erase_subset _ _).trans hK) z (mem_erase.2 ⟨hzx, hzK⟩) x hxS
    (fun h => (mem_erase.1 h).1 rfl)
  have hsub : cross (K.erase x) (edges w S) ⊆ {s(z, x)} := by
    refine cross_subset_of fun a ha b hb hbK => ?_
    obtain ⟨hax, haK⟩ := mem_erase.1 ha
    by_cases hbx : b = x
    · subst hbx
      have : a ∈ nbrs w S b := mem_nbrs_symm (hK haK) hb
      rw [hn] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd haK hy₁K
      · exact absurd haK hy₂K
      · exact mem_singleton_self _
    · have hbK' : b ∉ K := fun h => hbK (mem_erase.2 ⟨hbx, h⟩)
      have := hcut (mem_cross_of haK hbK' (hK haK) hb)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h <;> rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 hax
      · exact absurd (h1 ▸ haK) hy₁K
      · exact absurd h1 hax
      · exact absurd (h1 ▸ haK) hy₂K
  have := card_le_card hsub
  rw [card_singleton] at this
  omega

/-- **The data of Step 2 from a 2-edge-cut.** -/
theorem cut2Hyp_of (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hnc : NoCut1 w S)
    {K : Finset V} (hK : K ⊆ S) (h2 : (cross K (edges w S)).card = 2) :
    ∃ x₁ x₂ y₁ y₂, Cut2Hyp w S K x₁ x₂ y₁ y₂ ∧ w s(x₁, y₁) = 1 ∧ w s(x₂, y₂) = 1 := by
  obtain ⟨f₁, f₂, hf12, hcr⟩ := card_eq_two.1 h2
  obtain ⟨x₁, y₁, hx₁, hy₁S, hy₁K, rfl, hw₁⟩ := cross_mk (hcr ▸ mem_insert_self f₁ {f₂} :
    f₁ ∈ cross K (edges w S))
  obtain ⟨x₂, y₂, hx₂, hy₂S, hy₂K, rfl, hw₂⟩ := cross_mk (hcr ▸ mem_insert_of_mem
    (mem_singleton_self f₂) : f₂ ∈ cross K (edges w S))
  have hcut : cross K (edges w S) ⊆ {s(x₁, y₁), s(x₂, y₂)} := hcr.le
  have hx₁S := hK hx₁
  have hx₂S := hK hx₂
  have hn₁ : y₁ ∈ nbrs w S x₁ := nbrs_of_edge (mk_mem_edges.2 ⟨hx₁S, hy₁S, hw₁,
    fun e => hy₁K (e ▸ hx₁)⟩)
  have hn₂ : y₂ ∈ nbrs w S x₂ := nbrs_of_edge (mk_mem_edges.2 ⟨hx₂S, hy₂S, hw₂,
    fun e => hy₂K (e ▸ hx₂)⟩)
  have hx12 : x₁ ≠ x₂ := by
    rintro rfl
    have hy12 : y₁ ≠ y₂ := by rintro rfl; exact hf12 rfl
    exact cut2_ne_of hG hs hnc hK hx₁ hn₁ hn₂ hy₁K hy₂K hy12 hcut
  have hy12 : y₁ ≠ y₂ := by
    rintro rfl
    refine cut2_ne_of hG hs hnc (K := S \ K) sdiff_subset (mem_sdiff.2 ⟨hy₁S, hy₁K⟩)
      (mem_nbrs_symm hx₁S hn₁) (mem_nbrs_symm hx₂S hn₂) (fun h => (mem_sdiff.1 h).2 hx₁)
      (fun h => (mem_sdiff.1 h).2 hx₂) hx12 ?_
    rw [cross_sdiff, Sym2.eq_swap (a := y₁) (b := x₁), Sym2.eq_swap (a := y₁) (b := x₂)]
    exact hcut
  have h3₁ := card_nbrs_of_simple hG hs hx₁S
  have h3₂ := card_nbrs_of_simple hG hs hy₁S
  refine ⟨x₁, x₂, y₁, y₂, ⟨hK, hx₁, hx₂, mem_sdiff.2 ⟨hy₁S, hy₁K⟩, mem_sdiff.2 ⟨hy₂S, hy₂K⟩,
    hx12, hy12, hcut, hw₁, hw₂, ?_, ?_⟩, hs _ (mk_mem_edges.2 ⟨hx₁S, hy₁S, hw₁,
    fun e => hy₁K (e ▸ hx₁)⟩), hs _ (mk_mem_edges.2 ⟨hx₂S, hy₂S, hw₂, fun e => hy₂K (e ▸ hx₂)⟩)⟩
  · obtain ⟨t, ht, hty, htx⟩ := exists_nbr_ne2 h3₁ y₁ x₂
    refine ⟨t, ?_, ne_of_nbrs ht, htx⟩
    by_contra htK
    have := hcut (mem_cross_of hx₁ htK hx₁S ht)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact hty (Sym2.congr_right.1 h)
    · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hx12 h1
      · exact hy₂K (h1 ▸ hx₁)
  · obtain ⟨t, ht, htx, hty⟩ := exists_nbr_ne2 h3₂ x₁ y₂
    refine ⟨t, mem_sdiff.2 ⟨mem_S_of_nbrs ht, fun htK => ?_⟩, ne_of_nbrs ht, hty⟩
    have := hcut (mem_cross_of htK hy₁K (hK htK) (mem_nbrs_symm hy₁S ht))
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact htx h1
      · exact hy₁K (h1 ▸ htK)
    · rcases Sym2.eq_iff.1 h with ⟨-, h1⟩ | ⟨h1, h2⟩
      · exact hy12 h1
      · exact hy₂K (h1 ▸ htK)

namespace Cut2Hyp

variable {X : Finset V} {x₁ x₂ y₁ y₂ : V}

/-- The other side. -/
theorem compl (H : Cut2Hyp w S X x₁ x₂ y₁ y₂) : Cut2Hyp w S (S \ X) y₁ y₂ x₁ x₂ := by
  obtain ⟨t, ht, ht1, ht2⟩ := H.tX
  refine ⟨sdiff_subset, H.hy₁, H.hy₂, mem_sdiff.2 ⟨H.hX H.hx₁, fun h => (mem_sdiff.1 h).2 H.hx₁⟩,
    mem_sdiff.2 ⟨H.hX H.hx₂, fun h => (mem_sdiff.1 h).2 H.hx₂⟩, H.hy, H.hx, ?_,
    by rw [Sym2.eq_swap]; exact H.hw₁, by rw [Sym2.eq_swap]; exact H.hw₂, H.tY,
    ⟨t, mem_sdiff.2 ⟨H.hX ht, fun h => (mem_sdiff.1 h).2 ht⟩, ht1, ht2⟩⟩
  rw [cross_sdiff, Sym2.eq_swap (a := y₁), Sym2.eq_swap (a := y₂)]
  exact H.hcut

/-- The two cut edges in the other order. -/
theorem swap12 (H : Cut2Hyp w S X x₁ x₂ y₁ y₂) : Cut2Hyp w S X x₂ x₁ y₂ y₁ := by
  obtain ⟨t, ht, ht1, ht2⟩ := H.tX
  obtain ⟨t', ht', ht1', ht2'⟩ := H.tY
  exact ⟨H.hX, H.hx₂, H.hx₁, H.hy₂, H.hy₁, Ne.symm H.hx, Ne.symm H.hy,
    by rw [pair_comm]; exact H.hcut, H.hw₂, H.hw₁, ⟨t, ht, ht2, ht1⟩, ⟨t', ht', ht2', ht1'⟩⟩

theorem out_eq (H : Cut2Hyp w S X x₁ x₂ y₁ y₂) {v z : V} (hv : v ∈ X) (hz : z ∈ S \ X)
    (hw : w s(v, z) ≠ 0) : (v = x₁ ∧ z = y₁) ∨ (v = x₂ ∧ z = y₂) := by
  have hvz : z ∈ nbrs w S v :=
    mem_nbrs.2 ⟨fun e => (mem_sdiff.1 hz).2 (e ▸ hv), (mem_sdiff.1 hz).1, hw⟩
  have := H.hcut (mem_cross_of hv (mem_sdiff.1 hz).2 (H.hX hv) hvz)
  simp only [mem_insert, mem_singleton] at this
  rcases this with h | h <;> rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact absurd (h1 ▸ hv) (mem_sdiff.1 H.hy₁).2
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1 ▸ hv) (mem_sdiff.1 H.hy₂).2

theorem x₁S (H : Cut2Hyp w S X x₁ x₂ y₁ y₂) : x₁ ∈ S := H.hX H.hx₁
theorem x₂S (H : Cut2Hyp w S X x₁ x₂ y₁ y₂) : x₂ ∈ S := H.hX H.hx₂

/-- **`G_X = G[X] + x₁x₂` is a cubic multigraph.** -/
theorem cubicX (H : Cut2Hyp w S X x₁ x₂ y₁ y₂) (hG : IsCubicMG w S) (hs : IsSimpleMG w S) :
    IsCubicMG (addEdge w x₁ x₂) X := by
  refine ⟨fun v hv => ?_, fun p hp => ?_⟩
  · have hd := deg_sub (w := w) H.hX hv
    rw [hG.1 v (H.hX hv)] at hd
    rw [deg_addEdge H.hx H.hx₁ H.hx₂]
    by_cases h1 : v = x₁
    · subst h1
      have : ∑ z ∈ S \ X, w s(v, z) = 1 := by
        rw [sum_eq_single y₁ (fun z hz hzy => ?_) (fun h => absurd H.hy₁ h)]
        · exact hs _ (mk_mem_edges.2 ⟨H.hX hv, (mem_sdiff.1 H.hy₁).1, H.hw₁,
            fun e => (mem_sdiff.1 H.hy₁).2 (e ▸ hv)⟩)
        · by_contra hw
          rcases H.out_eq hv hz hw with ⟨-, h⟩ | ⟨h, -⟩
          exacts [hzy h, H.hx h]
      simp only [if_true, if_neg H.hx]
      omega
    by_cases h2 : v = x₂
    · subst h2
      have : ∑ z ∈ S \ X, w s(v, z) = 1 := by
        rw [sum_eq_single y₂ (fun z hz hzy => ?_) (fun h => absurd H.hy₂ h)]
        · exact hs _ (mk_mem_edges.2 ⟨H.hX hv, (mem_sdiff.1 H.hy₂).1, H.hw₂,
            fun e => (mem_sdiff.1 H.hy₂).2 (e ▸ hv)⟩)
        · by_contra hw
          rcases H.out_eq hv hz hw with ⟨h, -⟩ | ⟨-, h⟩
          exacts [h1 h, hzy h]
      simp only [if_true, if_neg h1]
      omega
    · have : ∑ z ∈ S \ X, w s(v, z) = 0 := sum_eq_zero fun z hz => by
        by_contra hw
        rcases H.out_eq hv hz hw with ⟨h, -⟩ | ⟨h, -⟩
        exacts [h1 h, h2 h]
      simp only [if_neg h1, if_neg h2]
      omega
  · have hp' := mem_edges.1 hp
    have hpS : p ∈ S.sym2 := Finset.mem_sym2_iff.2 fun z hz =>
      H.hX ((Finset.mem_sym2_iff.1 hp'.1) z hz)
    by_cases e : p = s(x₁, x₂)
    · rw [e, addEdge_self]
      by_cases h0 : w s(x₁, x₂) = 0
      · omega
      · have := hs _ (mk_mem_edges.2 ⟨H.x₁S, H.x₂S, h0, H.hx⟩); omega
    · rw [addEdge_ne e] at hp' ⊢
      have := hs p (mem_edges.2 ⟨hpS, hp'.2.1, hp'.2.2⟩); omega

/-- **One side of a 2-edge-cut contributes at most `F(|X|)`.** -/
theorem side_le {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S X : Finset V} {x₁ x₂ y₁ y₂ : V}
    (H : Cut2Hyp w S X x₁ x₂ y₁ y₂) (hG : IsCubicMG w S) (hs : IsSimpleMG w S)
    (IH : MIH V S.card) (E : Finset (Sym2 V)) :
    hcE (addEdge w x₁ x₂) X (insert s(x₁, x₂) E) ≤ F X.card := by
  have hcub := H.cubicX hG hs
  have hXlt : X.card < S.card :=
    card_lt_card ⟨H.hX, fun h => (mem_sdiff.1 H.hy₁).2 (h (mem_sdiff.1 H.hy₁).1)⟩
  have hx12E : s(x₁, x₂) ∈ edges (addEdge w x₁ x₂) X :=
    mk_mem_edges.2 ⟨H.hx₁, H.hx₂, by rw [addEdge_self]; omega, H.hx⟩
  have hw12 : w s(x₁, x₂) ≤ 1 := by
    by_cases h0 : w s(x₁, x₂) = 0
    · omega
    · exact (hs _ (mk_mem_edges.2 ⟨H.x₁S, H.x₂S, h0, H.hx⟩)).le
  by_cases h0 : w s(x₁, x₂) = 0
  · -- `x₁ ≁ x₂`: `G_X` is simple
    have hsX : IsSimpleMG (addEdge w x₁ x₂) X := by
      intro p hp
      have hp' := mem_edges.1 hp
      by_cases e : p = s(x₁, x₂)
      · rw [e, addEdge_self, h0]
      · rw [addEdge_ne e] at hp' ⊢
        exact hs p (mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz =>
          H.hX ((Finset.mem_sym2_iff.1 hp'.1) z hz), hp'.2.1, hp'.2.2⟩)
    calc hcE (addEdge w x₁ x₂) X (insert s(x₁, x₂) E)
        ≤ hcW (addEdge w x₁ x₂) X s(x₁, x₂) := hcE_le_hcW (mem_insert_self _ _)
      _ ≤ F (bigN (addEdge w x₁ x₂) X) := IH _ _ _ hcub hx12E hXlt
      _ = F X.card := by rw [bigN_of_simple hsX]
  -- `x₁ ∼ x₂`: the digon `x₁x₂` of `G_X`
  have hw1 : w s(x₁, x₂) = 1 := by omega
  have hn₁ : y₁ ∈ nbrs w S x₁ := mem_nbrs.2 ⟨fun e => (mem_sdiff.1 H.hy₁).2 (e ▸ H.hx₁),
    (mem_sdiff.1 H.hy₁).1, H.hw₁⟩
  have hn₂ : y₂ ∈ nbrs w S x₂ := mem_nbrs.2 ⟨fun e => (mem_sdiff.1 H.hy₂).2 (e ▸ H.hx₂),
    (mem_sdiff.1 H.hy₂).1, H.hw₂⟩
  have hx₂n : x₂ ∈ nbrs w S x₁ := mem_nbrs.2 ⟨Ne.symm H.hx, H.x₂S, h0⟩
  have hx₁n : x₁ ∈ nbrs w S x₂ := mem_nbrs_symm H.x₁S hx₂n
  have hy₁x₂ : y₁ ≠ x₂ := fun e => (mem_sdiff.1 H.hy₁).2 (e ▸ H.hx₂)
  have hy₂x₁ : y₂ ≠ x₁ := fun e => (mem_sdiff.1 H.hy₂).2 (e ▸ H.hx₁)
  obtain ⟨a, ha, hay₁, hax₂, hna⟩ := exists_third (card_nbrs_of_simple hG hs H.x₁S) hn₁ hx₂n hy₁x₂
  obtain ⟨b, hb, hby₂, hbx₁, hnb⟩ := exists_third (card_nbrs_of_simple hG hs H.x₂S) hn₂ hx₁n hy₂x₁
  have haX : a ∈ X := by
    by_contra haX
    rcases H.out_eq H.hx₁ (mem_sdiff.2 ⟨mem_S_of_nbrs ha, haX⟩) (w_ne_zero_of_nbrs ha) with
      ⟨-, h⟩ | ⟨h, -⟩
    exacts [hay₁ h, H.hx h]
  have hbX : b ∈ X := by
    by_contra hbX
    rcases H.out_eq H.hx₂ (mem_sdiff.2 ⟨mem_S_of_nbrs hb, hbX⟩) (w_ne_zero_of_nbrs hb) with
      ⟨h, -⟩ | ⟨-, h⟩
    exacts [H.hx h.symm, hby₂ h]
  have hax₁ : a ≠ x₁ := ne_of_nbrs ha
  have hbx₂ : b ≠ x₂ := ne_of_nbrs hb
  have nX₁ : nbrs (addEdge w x₁ x₂) X x₁ = {x₂, a} := by
    rw [nbrs_addEdge_sub H.hX h0, hna]
    ext t; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, ht⟩
      · exact absurd ht (mem_sdiff.1 H.hy₁).2
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), H.hx₂⟩
      · exact ⟨Or.inr (Or.inr rfl), haX⟩
  have nX₂ : nbrs (addEdge w x₁ x₂) X x₂ = {x₁, b} := by
    rw [nbrs_addEdge_sub H.hX h0, hnb]
    ext t; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, ht⟩
      · exact absurd ht (mem_sdiff.1 H.hy₂).2
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), H.hx₁⟩
      · exact ⟨Or.inr (Or.inr rfl), hbX⟩
  have hwX12 : addEdge w x₁ x₂ s(x₁, x₂) = 2 := by rw [addEdge_self, hw1]
  have hwXa : addEdge w x₁ x₂ s(x₁, a) = 1 := by
    rw [addEdge_ne (fun e => hax₂ (Sym2.congr_right.1 e))]
    exact w_eq_one_of_nbrs hs H.x₁S ha
  have hwXb : addEdge w x₁ x₂ s(x₂, b) = 1 := by
    rw [addEdge_ne (fun e => by
      rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, h2⟩
      exacts [H.hx h1.symm, hbx₁ h2])]
    exact w_eq_one_of_nbrs hs H.x₂S hb
  by_cases hab : a = b
  · -- `x₁' = x₂'`: a bridge in `G_X`
    subst hab
    obtain ⟨z, hz, hzx₁, hzx₂, hnz⟩ := exists_third (card_nbrs_of_simple hG hs (H.hX haX))
      (mem_nbrs_symm H.x₁S ha) (mem_nbrs_symm H.x₂S hb) H.hx
    have hzX : z ∈ X := by
      by_contra hzX
      rcases H.out_eq haX (mem_sdiff.2 ⟨mem_S_of_nbrs hz, hzX⟩) (w_ne_zero_of_nbrs hz) with
        ⟨h, -⟩ | ⟨h, -⟩
      exacts [hax₁ h, hbx₂ h]
    have hza : z ≠ a := ne_of_nbrs hz
    have hK : ({x₁, x₂, a} : Finset V) ⊆ X := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [H.hx₁, H.hx₂, haX]
    have hempty := hcSet_eq_empty_of_cross_le_one (w := addEdge w x₁ x₂) hK (mem_insert_self x₁ _)
      hzX (by simp [hzx₁, hzx₂, hza])
      ((card_le_card (cross_subset_of (L := {s(a, z)}) ?_)).trans (by simp))
    · have hz0 : hcE (addEdge w x₁ x₂) X (insert s(x₁, x₂) E) = 0 := by
        refine hcE_eq_zero fun C hC _ => ?_
        rw [← mem_hcSet, hempty] at hC
        exact Finset.not_mem_empty _ hC
      rw [hz0]
      exact Nat.zero_le _
    intro c hc d hd hdK
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · rw [nX₁] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp at hdK
    · rw [nX₂] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp at hdK
    · rw [nbrs_addEdge_sub H.hX h0, hnz] at hd
      simp only [mem_filter, mem_insert, mem_singleton] at hd
      rcases hd with ⟨rfl | rfl | rfl, -⟩
      · simp at hdK
      · simp at hdK
      · exact mem_singleton_self _
  -- `x₁' ≠ x₂'`: contract the digon path `x₁' x₁ x₂ x₂'` of `G_X`
  have hnd : [x₁, x₂, a, b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨H.hx, Ne.symm hax₁, fun e => hbx₁ e.symm⟩, ⟨fun e => hax₂ e.symm, Ne.symm hbx₂⟩, hab⟩
  have HP : DigonPath (addEdge w x₁ x₂) X x₁ x₂ a b := ⟨H.hx₁, H.hx₂, nX₁, nX₂, hnd⟩
  have hwab : addEdge w x₁ x₂ s(a, b) ≤ 1 := by
    rw [addEdge_ne (fun e => by
      rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [hax₁ h1, hax₂ h1])]
    by_cases h0' : w s(a, b) = 0
    · omega
    · exact (hs _ (mk_mem_edges.2 ⟨H.hX haX, H.hX hbX, h0', hab⟩)).le
  have hcub' := digonPath_cubic hcub HP hwXa hwXb hwab
  -- a fifth vertex of `X`: a neighbour of `a` other than `x₁` and `b`
  obtain ⟨t, ht, htx₁, htb⟩ := exists_nbr_ne2 (card_nbrs_of_simple hG hs (H.hX haX)) x₁ b
  have htx₂ : t ≠ x₂ := by
    rintro rfl
    have : a ∈ nbrs w S t := mem_nbrs_symm (H.hX haX) ht
    rw [hnb] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact (mem_sdiff.1 H.hy₂).2 (h ▸ haX)
    · exact hax₁ h
    · exact hab h
  have hta : t ≠ a := ne_of_nbrs ht
  have htX : t ∈ X := by
    by_contra htX
    rcases H.out_eq haX (mem_sdiff.2 ⟨mem_S_of_nbrs ht, htX⟩) (w_ne_zero_of_nbrs ht) with
      ⟨h, -⟩ | ⟨h, -⟩
    exacts [hax₁ h, hax₂ h]
  -- the count through the path equals that of the contracted graph
  have hP : hcE (addEdge w x₁ x₂) X {s(x₁, a), s(x₁, x₂), s(x₂, b)} =
      hcW (addEdge (addEdge w x₁ x₂) a b) ((X.erase x₁).erase x₂) s(a, b) := by
    have h1 := HP.hcE_eq htX htx₁ htx₂ hta htb (E := ∅)
      (fun p hp => absurd hp (Finset.not_mem_empty p)) (Finset.not_mem_empty _)
    rw [LawfulSingleton.insert_empty_eq, ← hcW_eq_hcE, hwXa, hwX12, hwXb] at h1
    have h2 := hcE_split1 (w := addEdge w x₁ x₂) (S := X) ∅ {s(x₁, a), s(x₁, x₂), s(x₂, b)}
      (fun C hC _ => HP.forced hC)
    have hne1 : s(x₁, a) ≠ s(x₁, x₂) := fun e => hax₂ (Sym2.congr_right.1 e)
    have hne2 : s(x₁, a) ≠ s(x₂, b) := fun e => by
      rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, h'⟩
      exacts [H.hx h, hbx₁ h.symm]
    have hne3 : s(x₁, x₂) ≠ s(x₂, b) := fun e => by
      rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, h'⟩
      exacts [H.hx h, hbx₁ h.symm]
    rw [sdiff_empty, union_empty, prod_three hne1 hne2 hne3, hwXa, hwX12, hwXb] at h2
    omega
  have hab' : s(a, b) ∈ edges (addEdge (addEdge w x₁ x₂) a b) ((X.erase x₁).erase x₂) :=
    mk_mem_edges.2 ⟨mem_erase.2 ⟨fun e => hax₂ e, mem_erase.2 ⟨hax₁, haX⟩⟩,
      mem_erase.2 ⟨hbx₂, mem_erase.2 ⟨fun e => hbx₁ e, hbX⟩⟩, by rw [addEdge_self]; omega, hab⟩
  have hlt' : ((X.erase x₁).erase x₂).card < S.card := (card_erase₂_lt H.hx₁).trans hXlt
  -- `N(G_X') ≤ |X| - 1`: its only possible digon is `ab`
  have hN' : bigN (addEdge (addEdge w x₁ x₂) a b) ((X.erase x₁).erase x₂) ≤ X.card - 1 := by
    have hsub : digons (addEdge (addEdge w x₁ x₂) a b) ((X.erase x₁).erase x₂) ⊆ {s(a, b)} := by
      intro p hp
      have hp' := mem_filter.1 hp
      have hpe := mem_edges.1 hp'.1
      by_contra hpab
      rw [mem_singleton] at hpab
      rw [addEdge_ne hpab] at hp' hpe
      have hpx : p ≠ s(x₁, x₂) := by
        rintro rfl
        have := (Finset.mem_sym2_iff.1 hpe.1) x₁ (Sym2.mem_mk_left _ _)
        exact (mem_erase.1 (mem_erase.1 this).2).1 rfl
      rw [addEdge_ne hpx] at hp' hpe
      have := hs p (mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz => H.hX
        (mem_erase.1 (mem_erase.1 ((Finset.mem_sym2_iff.1 hpe.1) z hz)).2).2, hpe.2.1, hpe.2.2⟩)
      omega
    have h1 := card_le_card hsub
    rw [card_singleton] at h1
    have h2 : ((X.erase x₁).erase x₂).card + 2 = X.card := by
      rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm H.hx, H.hx₂⟩), card_erase_of_mem H.hx₁]
      have : 2 ≤ X.card := by
        have := card_le_card (show ({x₁, x₂} : Finset V) ⊆ X by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exacts [H.hx₁, H.hx₂])
        rwa [card_pair H.hx] at this
      omega
    unfold bigN
    omega
  calc hcE (addEdge w x₁ x₂) X (insert s(x₁, x₂) E)
      = (∏ p ∈ {s(x₁, a), s(x₁, x₂), s(x₂, b)} \ insert s(x₁, x₂) E, addEdge w x₁ x₂ p) *
          hcE (addEdge w x₁ x₂) X ({s(x₁, a), s(x₁, x₂), s(x₂, b)} ∪ insert s(x₁, x₂) E) :=
        hcE_split1 _ _ fun C hC _ => HP.forced hC
    _ ≤ 1 * hcE (addEdge w x₁ x₂) X {s(x₁, a), s(x₁, x₂), s(x₂, b)} := by
        refine Nat.mul_le_mul (le_of_eq (prod_eq_one fun p hp => ?_)) (hcE_mono subset_union_left)
        obtain ⟨hpP, hpE⟩ := mem_sdiff.1 hp
        simp only [mem_insert, mem_singleton] at hpP hpE
        push_neg at hpE
        rcases hpP with rfl | rfl | rfl
        · exact hwXa
        · exact absurd rfl hpE.1
        · exact hwXb
    _ = hcW (addEdge (addEdge w x₁ x₂) a b) ((X.erase x₁).erase x₂) s(a, b) := by rw [one_mul, hP]
    _ ≤ F (bigN (addEdge (addEdge w x₁ x₂) a b) ((X.erase x₁).erase x₂)) := IH _ _ _ hcub' hab' hlt'
    _ ≤ F X.card := F_mono (by omega)

end Cut2Hyp

/-- **Step 2 (2-edge-cuts)**: `h(G, e) ≤ F(N)` when `G` (simple, no bridge) has a 2-edge-cut. -/
theorem step2 {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V} (hG : IsCubicMG w S)
    (hs : IsSimpleMG w S) (hnc : NoCut1 w S) (IH : MIH V S.card) {K : Finset V} (hK : K ⊆ S)
    (h2 : (cross K (edges w S)).card = 2) {e : Sym2 V} (he : e ∈ edges w S) :
    hcW w S e ≤ F (bigN w S) := by
  obtain ⟨x₁, x₂, y₁, y₂, H, w₁, w₂⟩ := cut2Hyp_of hG hs hnc hK h2
  have H' := H.compl
  have hsd : S \ (S \ K) = K := Finset.sdiff_sdiff_eq_self hK
  have hcard : K.card + (S \ K).card = S.card := by
    rw [add_comm, card_sdiff hK, Nat.sub_add_cancel (card_le_card hK)]
  have hF : F K.card * F (S \ K).card ≤ F (bigN w S) := by
    rw [bigN_of_simple hs]; exact F_step_prod hcard.le
  have PX0 : hcW (addEdge w x₁ x₂) K s(x₁, x₂) ≤ F K.card := by
    rw [hcW_eq_hcE]; exact H.side_le hG hs IH ∅
  have PY0 : hcW (addEdge w y₁ y₂) (S \ K) s(y₁, y₂) ≤ F (S \ K).card := by
    rw [hcW_eq_hcE]; exact H'.side_le hG hs IH ∅
  induction e using Sym2.ind with
  | h p q =>
    obtain ⟨hp, hq, hw, hpq⟩ := mk_mem_edges.1 he
    by_cases hpK : p ∈ K <;> by_cases hqK : q ∈ K
    · -- inside `K`
      by_cases hx : s(p, q) = s(x₁, x₂)
      · rw [hx, hcW_eq_zero_of_forall fun C hC h => (H.restrictX hC).1 h]
        exact Nat.zero_le _
      rw [H.hcW_eq_left (Finset.mk_mem_sym2_iff.2 ⟨hpK, hqK⟩) hx, w₁, w₂, one_mul, one_mul]
      exact (Nat.mul_le_mul (H.side_le hG hs IH {s(p, q)}) PY0).trans hF
    · -- a cut edge
      have hc := H.hcut (mem_cross.2 ⟨he, (cross_mk_iff K hpq).2 (Or.inl ⟨hpK, hqK⟩)⟩)
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with hc | hc
      · rw [hc, H.hcW_cut, w₂, one_mul]
        exact (Nat.mul_le_mul PX0 PY0).trans hF
      · rw [hc, H.swap12.hcW_cut, w₁, one_mul, addEdge_swap, addEdge_swap w y₁,
          Sym2.eq_swap (a := x₂), Sym2.eq_swap (a := y₂)]
        exact (Nat.mul_le_mul PX0 PY0).trans hF
    · have hc := H.hcut (mem_cross.2 ⟨he, (cross_mk_iff K hpq).2 (Or.inr ⟨hpK, hqK⟩)⟩)
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with hc | hc
      · rw [hc, H.hcW_cut, w₂, one_mul]
        exact (Nat.mul_le_mul PX0 PY0).trans hF
      · rw [hc, H.swap12.hcW_cut, w₁, one_mul, addEdge_swap, addEdge_swap w y₁,
          Sym2.eq_swap (a := x₂), Sym2.eq_swap (a := y₂)]
        exact (Nat.mul_le_mul PX0 PY0).trans hF
    · -- inside `S \ K`
      have hpY : s(p, q) ∈ (S \ K).sym2 :=
        Finset.mk_mem_sym2_iff.2 ⟨mem_sdiff.2 ⟨hp, hpK⟩, mem_sdiff.2 ⟨hq, hqK⟩⟩
      by_cases hy : s(p, q) = s(y₁, y₂)
      · rw [hy, hcW_eq_zero_of_forall fun C hC h => (H'.restrictX hC).1 h]
        exact Nat.zero_le _
      rw [H'.hcW_eq_left hpY hy, Sym2.eq_swap (a := y₁), Sym2.eq_swap (a := y₂), w₁, w₂, one_mul,
        one_mul, hsd]
      exact (Nat.mul_le_mul (H'.side_le hG hs IH {s(p, q)}) PX0).trans (by rw [mul_comm]; exact hF)

end Eppstein
