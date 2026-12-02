import EppsteinSmallM

/-!
# Step 1 of Theorem M: digons (Milestone 3)

Let `uv` be a digon of a cubic multigraph `G`, with outer neighbours `x` of `u` and `y` of `v`
(`digon_nbrs`). Every case of `proof.md` Part B, Step 1 is a full induction step here, for every
pinned edge `e`:

* `x = y`: the third edge at `x` is a bridge, `h = 0` (`step1_bridge`);
* `x ≁ y`: `G' = G - u - v + xy` is a cubic multigraph with `N(G') + 3 ≤ N(G)`
  (`digonPath_cubic`, `digonPath_bigN`), and `h(G, e) ≤ 2·h(G', e')` (`step1_path`);
* `xy` doubled: `G = D₄` (`step1_D4`);
* `x ∼ y` single (`step1_adj`, the bound `F(N - 1)`): `x₂ = y₂` gives a bridge; `x₂y₂` a digon gives
  `D₆`; otherwise `G'' = G - {x,u,v,y} + x₂y₂` is cubic with `N(G'') + 4 ≤ N(G)`, and
  `h(G, e) ≤ 2·h(G'', e'')` (`DigonAdj.hcW_path`, `DigonAdj.hcW_le_outside`).

`step1` combines them: `h(G, e) ≤ F(N)` whenever `G` has a digon. The sharper `step1_adj` is also
used for the graph `G₁` of Lemma 5c when two opposite sides of the square are covered.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-! ### Neighbours from degree sums -/

theorem nbrs_eq_of_sum3 (hG : IsCubicMG w S) {x : V} (hx : x ∈ S) {K : Finset V}
    (hK : K ⊆ S.erase x) (hKw : ∀ t ∈ K, w s(x, t) ≠ 0) (h3 : ∑ t ∈ K, w s(x, t) = 3) :
    nbrs w S x = K := by
  have hd := hG.1 x hx
  rw [deg_split hK, h3] at hd
  have hrest : ∀ t ∈ (S.erase x) \ K, w s(x, t) = 0 := by
    have : ∑ t ∈ (S.erase x) \ K, w s(x, t) = 0 := by omega
    exact sum_eq_zero_iff.1 this
  ext t
  rw [mem_nbrs]
  constructor
  · rintro ⟨htx, htS, hw⟩
    by_contra htK
    exact hw (hrest t (mem_sdiff.2 ⟨mem_erase.2 ⟨htx, htS⟩, htK⟩))
  · intro htK
    obtain ⟨htx, htS⟩ := mem_erase.1 (hK htK)
    exact ⟨htx, htS, hKw t htK⟩

theorem exists_nbr_of_sum2 (hG : IsCubicMG w S) {x : V} (hx : x ∈ S) {K : Finset V}
    (hK : K ⊆ S.erase x) (hKw : ∀ t ∈ K, w s(x, t) ≠ 0) (h2 : ∑ t ∈ K, w s(x, t) = 2) :
    ∃ z, z ∈ S ∧ z ≠ x ∧ z ∉ K ∧ w s(x, z) = 1 ∧ nbrs w S x = insert z K := by
  have hd := hG.1 x hx
  rw [deg_split hK, h2] at hd
  have hrest : ∑ t ∈ (S.erase x) \ K, w s(x, t) = 1 := by omega
  obtain ⟨z, hz, hz1, hz0⟩ := sum_eq_one_unique hrest
  obtain ⟨hzS', hzK⟩ := mem_sdiff.1 hz
  obtain ⟨hzx, hzS⟩ := mem_erase.1 hzS'
  refine ⟨z, hzS, hzx, hzK, hz1, ?_⟩
  ext t
  rw [mem_nbrs, mem_insert]
  constructor
  · rintro ⟨htx, htS, hw⟩
    by_contra h
    push_neg at h
    exact hw (hz0 t (mem_sdiff.2 ⟨mem_erase.2 ⟨htx, htS⟩, h.2⟩) h.1)
  · rintro (rfl | htK)
    · exact ⟨hzx, hzS, by omega⟩
    · obtain ⟨htx, htS⟩ := mem_erase.1 (hK htK)
      exact ⟨htx, htS, hKw t htK⟩

theorem exists_nbr_of_sum_lt (hG : IsCubicMG w S) {x : V} (hx : x ∈ S) {K : Finset V}
    (hK : K ⊆ S.erase x) (hlt : ∑ t ∈ K, w s(x, t) < 3) :
    ∃ z, z ∈ S ∧ z ≠ x ∧ z ∉ K ∧ w s(x, z) ≠ 0 := by
  have hd := hG.1 x hx
  rw [deg_split hK] at hd
  have hpos : ∑ t ∈ (S.erase x) \ K, w s(x, t) ≠ 0 := by omega
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_of_sum_ne_zero hpos
  obtain ⟨hzS', hzK⟩ := mem_sdiff.1 hz
  obtain ⟨hzx, hzS⟩ := mem_erase.1 hzS'
  exact ⟨z, hzS, hzx, hzK, hz0⟩

/-- **The outer neighbour of a digon vertex.** -/
theorem digon_nbrs (hG : IsCubicMG w S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (h2 : w s(u, v) = 2) :
    ∃ x, x ∈ S ∧ x ≠ u ∧ x ≠ v ∧ w s(u, x) = 1 ∧ nbrs w S u = {v, x} := by
  obtain ⟨x, hxS, hxu, hxK, hx1, hn⟩ := exists_nbr_of_sum2 hG hu (K := {v})
    (by simp [Ne.symm huv, hv]) (by simp [h2]) (by simp [h2])
  refine ⟨x, hxS, hxu, by simpa using hxK, hx1, ?_⟩
  rw [hn, pair_comm]

theorem edge_at {e : Sym2 V} (he : e ∈ edges w S) {u : V} (hu : u ∈ e) :
    ∃ t ∈ nbrs w S u, e = s(u, t) := by
  induction e using Sym2.ind with
  | h p q =>
    rcases Sym2.mem_iff.1 hu with rfl | rfl
    · exact ⟨q, nbrs_of_edge he, rfl⟩
    · exact ⟨p, nbrs_of_edge (by rw [Sym2.eq_swap]; exact he), Sym2.eq_swap⟩

theorem card_le_of_nodup {l : List V} (hl : l.Nodup) (hS : ∀ t ∈ l, t ∈ S) : l.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup hl]
  exact card_le_card fun t ht => hS t (List.mem_toFinset.1 ht)

theorem mem_digons {p : Sym2 V} (hp : p ∈ edges w S) (h2 : w p = 2) : p ∈ digons w S :=
  mem_filter.2 ⟨hp, h2⟩

/-! ### Step 1 with `x = y`: a bridge -/

/-- **`x = y`**: the third edge at `x` is a bridge, so `h(G, e) = 0`. -/
theorem step1_bridge (hG : IsCubicMG w S) {u v x : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (nu : nbrs w S u = {v, x}) (nv : nbrs w S v = {u, x}) (wux : w s(u, x) = 1)
    (wvx : w s(v, x) = 1) (hxu : x ≠ u) (hxv : x ≠ v) (e : Sym2 V) : hcW w S e = 0 := by
  have hxS : x ∈ S := mem_S_of_nbrs (by rw [nu]; simp : x ∈ nbrs w S u)
  obtain ⟨z, hzS, hzx, hzK, -, hnz⟩ := exists_nbr_of_sum2 hG hxS (K := {u, v})
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [mem_erase.2 ⟨Ne.symm hxu, hu⟩, mem_erase.2 ⟨Ne.symm hxv, hv⟩])
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [Sym2.eq_swap, wux]; norm_num
        · rw [Sym2.eq_swap, wvx]; norm_num)
    (by rw [sum_pair huv, Sym2.eq_swap, wux, Sym2.eq_swap, wvx])
  simp only [mem_insert, mem_singleton, not_or] at hzK
  have hK : ({u, v, x} : Finset V) ⊆ S := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  refine hcW_eq_zero_of_cross_le_one hK (mem_insert_self u _) hzS (by simp [hzK.1, hzK.2, hzx])
    ((card_le_card (cross_subset_of (L := {s(x, z)}) ?_)).trans (by simp)) e
  intro a ha b hb hbK
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rw [nu] at hb; simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp at hbK
  · rw [nv] at hb; simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp at hbK
  · rw [hnz] at hb; simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact mem_singleton_self _
    · simp at hbK
    · simp at hbK

/-! ### Step 1 with `x ≁ y`: the digon path -/

theorem digonPath_cubic (hG : IsCubicMG w S) {u v x y : V} (H : DigonPath w S u v x y)
    (wux : w s(u, x) = 1) (wvy : w s(v, y) = 1) (wxy : w s(x, y) ≤ 1) :
    IsCubicMG (addEdge w x y) ((S.erase u).erase v) := by
  obtain ⟨huv, hux, huy, hvx, hvy, hxy⟩ := H.dist
  have hxS' : x ∈ (S.erase u).erase v := mem_erase.2 ⟨Ne.symm hvx, mem_erase.2 ⟨Ne.symm hux, H.hx⟩⟩
  have hyS' : y ∈ (S.erase u).erase v := mem_erase.2 ⟨Ne.symm hvy, mem_erase.2 ⟨Ne.symm huy, H.hy⟩⟩
  refine ⟨fun t ht => ?_, fun p hp => ?_⟩
  · obtain ⟨htv, ht'⟩ := mem_erase.1 ht
    obtain ⟨htu, htS⟩ := mem_erase.1 ht'
    have e1 := deg_erase (w := w) (S := S.erase u) (mem_erase.2 ⟨Ne.symm huv, H.hv⟩) (Ne.symm htv)
    have e2 := deg_erase (w := w) (S := S) H.hu (Ne.symm htu)
    have h3 := hG.1 t htS
    rw [deg_addEdge hxy hxS' hyS']
    by_cases htx : t = x
    · subst htx
      have : w s(t, v) = 0 := w_eq_zero_of_not_nbr htS htv (by rw [H.nv]; simp [htu, hxy])
      rw [this] at e1; rw [Sym2.eq_swap, wux] at e2
      simp only [if_true, if_neg hxy]
      omega
    by_cases hty : t = y
    · subst hty
      have : w s(t, u) = 0 := w_eq_zero_of_not_nbr htS htu (by rw [H.nu]; simp [Ne.symm hxy, Ne.symm hvy])
      rw [this] at e2; rw [Sym2.eq_swap, wvy] at e1
      simp only [if_true, if_neg htx]
      omega
    · have h1 : w s(t, u) = 0 := w_eq_zero_of_not_nbr htS htu (by rw [H.nu]; simp [htv, htx])
      have h2 : w s(t, v) = 0 := w_eq_zero_of_not_nbr htS htv (by rw [H.nv]; simp [htu, hty])
      rw [h2] at e1; rw [h1] at e2
      simp only [if_neg htx, if_neg hty]
      omega
  · by_cases e : p = s(x, y)
    · rw [e, addEdge_self]; omega
    · have hp' := mem_edges.1 hp
      rw [addEdge_ne e] at hp' ⊢
      exact hG.2 p (mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz =>
        (mem_erase.1 (mem_erase.1 ((Finset.mem_sym2_iff.1 hp'.1) z hz)).2).2, hp'.2.1, hp'.2.2⟩)

theorem digonPath_bigN {u v x y : V} (H : DigonPath w S u v x y) (wuv : w s(u, v) = 2)
    (wxy : w s(x, y) = 0) : bigN (addEdge w x y) ((S.erase u).erase v) + 3 ≤ bigN w S := by
  obtain ⟨huv, hux, huy, hvx, hvy, hxy⟩ := H.dist
  have huvD : s(u, v) ∈ digons w S :=
    mem_digons (mem_edges_of_nbrs H.hu (by rw [H.nu]; simp)) wuv
  have hsub : digons (addEdge w x y) ((S.erase u).erase v) ⊆ (digons w S).erase s(u, v) := by
    intro p hp
    have hp' := mem_filter.1 hp
    have hpe := mem_edges.1 hp'.1
    have hpxy : p ≠ s(x, y) := by rintro rfl; rw [addEdge_self, wxy] at hp'; omega
    rw [addEdge_ne hpxy] at hp'
    refine mem_erase.2 ⟨?_, mem_digons (mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz =>
      (mem_erase.1 (mem_erase.1 ((Finset.mem_sym2_iff.1 hpe.1) z hz)).2).2,
      by rw [addEdge_ne hpxy] at hpe; exact hpe.2.1, hpe.2.2⟩) hp'.2⟩
    rintro rfl
    have := (Finset.mem_sym2_iff.1 hpe.1) u (Sym2.mem_mk_left _ _)
    exact (mem_erase.1 (mem_erase.1 this).2).1 rfl
  have h1 := card_le_card hsub
  rw [card_erase_of_mem huvD] at h1
  have h2 : ((S.erase u).erase v).card + 2 = S.card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm huv, H.hv⟩), card_erase_of_mem H.hu]
    have : 2 ≤ S.card := by
      have := card_le_card (show ({u, v} : Finset V) ⊆ S by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exacts [H.hu, H.hv])
      rwa [card_pair huv] at this
    omega
  have h3 : 1 ≤ (digons w S).card := card_pos.2 ⟨_, huvD⟩
  unfold bigN
  omega

/-- **Step 1, `x ≁ y`**: `h(G, e) ≤ F(N)`. -/
theorem step1_path {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (IH : MIH V S.card) {u v x y : V} (H : DigonPath w S u v x y)
    (wuv : w s(u, v) = 2) (wux : w s(u, x) = 1) (wvy : w s(v, y) = 1) (wxy : w s(x, y) = 0)
    {e : Sym2 V} (he : e ∈ edges w S) : hcW w S e ≤ F (bigN w S) := by
  obtain ⟨huv, hux, huy, hvx, hvy, hxy⟩ := H.dist
  have hcub := digonPath_cubic hG H wux wvy (by omega)
  have hN := digonPath_bigN H wuv wxy
  have hlt : ((S.erase u).erase v).card < S.card := card_erase₂_lt H.hu
  -- a fifth vertex: a further neighbour of `x`
  obtain ⟨t, htS, htx, htK, ht0⟩ := exists_nbr_of_sum_lt hG H.hx (K := {u})
    (by simp [hux, H.hu]) (by simp [Sym2.eq_swap, wux])
  simp only [mem_singleton] at htK
  have htv : t ≠ v := by
    rintro rfl
    exact ht0 (w_eq_zero_of_not_nbr H.hx (Ne.symm hvx) (by rw [H.nv]; simp [Ne.symm hux, hxy]))
  have hty : t ≠ y := by rintro rfl; exact ht0 wxy
  have hw2 : w s(u, x) * w s(u, v) * w s(v, y) = 2 := by rw [wux, wuv, wvy]
  have hxyE : s(x, y) ∈ edges (addEdge w x y) ((S.erase u).erase v) :=
    mk_mem_edges.2 ⟨mem_erase.2 ⟨Ne.symm hvx, mem_erase.2 ⟨Ne.symm hux, H.hx⟩⟩,
      mem_erase.2 ⟨Ne.symm hvy, mem_erase.2 ⟨Ne.symm huy, H.hy⟩⟩, by rw [addEdge_self]; omega, hxy⟩
  by_cases hue : u ∈ e ∨ v ∈ e
  · -- `e` is an edge of the forced path `x u v y`
    have hP : e ∈ ({s(u, x), s(u, v), s(v, y)} : Finset (Sym2 V)) := by
      rcases hue with hue | hve
      · obtain ⟨t', ht', rfl⟩ := edge_at he hue
        rw [H.nu] at ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl <;> simp
      · obtain ⟨t', ht', rfl⟩ := edge_at he hve
        rw [H.nv] at ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · simp [Sym2.eq_swap]
        · simp
    have h1 := H.hcW_path htS htK htv htx hty hP
    have hwe : 1 ≤ w e := Nat.one_le_iff_ne_zero.2 (mem_edges.1 he).2.1
    have h2 := IH _ _ _ hcub hxyE hlt
    calc hcW w S e ≤ hcW w S e * w e := Nat.le_mul_of_pos_right _ hwe
      _ = 2 * hcW (addEdge w x y) ((S.erase u).erase v) s(x, y) := by rw [h1, hw2]
      _ ≤ 2 * F (bigN (addEdge w x y) ((S.erase u).erase v)) := Nat.mul_le_mul_left _ h2
      _ ≤ F (bigN w S) := F_step_two hN
  · push_neg at hue
    have hexy : e ≠ s(x, y) := by
      rintro rfl; exact (mem_edges.1 he).2.1 wxy
    have he' : e ∈ edges (addEdge w x y) ((S.erase u).erase v) := by
      have := mem_edges.1 he
      refine mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz => ?_, by rw [addEdge_ne hexy]; exact this.2.1,
        this.2.2⟩
      refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, (Finset.mem_sym2_iff.1 this.1) z hz⟩⟩
      · rintro rfl; exact hue.2 hz
      · rintro rfl; exact hue.1 hz
    have h1 := H.hcW_le_outside htS htK htv htx hty hue.1 hue.2 hexy
    rw [hw2] at h1
    exact h1.trans ((Nat.mul_le_mul_left _ (IH _ _ _ hcub he' hlt)).trans (F_step_two hN))

/-! ### Step 1 with `x ∼ y`: the adjacent digon -/

namespace DigonAdj

variable {u v x y x₂ y₂ : V} (H : DigonAdj w S u v x y x₂ y₂)
include H

theorem prodP (wux : w s(u, x) = 1) (wuv : w s(u, v) = 2) (wvy : w s(v, y) = 1)
    (wxx : w s(x, x₂) = 1) (wyy : w s(y, y₂) = 1) :
    ∏ p ∈ ({s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} : Finset (Sym2 V)), w p = 2 := by
  obtain ⟨huv, hux, huy, hux₂, huy₂, hvx, hvy, hvx₂, hvy₂, hxy, hxx₂, hxy₂, hyx₂, hyy₂,
    hx₂y₂⟩ := H.dist
  rw [prod_insert (by simp only [mem_insert, mem_singleton, not_or]; exact
      ⟨by sym2_ne, by sym2_ne, by sym2_ne, by sym2_ne⟩),
    prod_insert (by simp only [mem_insert, mem_singleton, not_or]; exact
      ⟨by sym2_ne, by sym2_ne, by sym2_ne⟩),
    prod_insert (by simp only [mem_insert, mem_singleton, not_or]; exact
      ⟨by sym2_ne, by sym2_ne⟩),
    prod_pair (by sym2_ne), wxx, wux, wuv, wvy, wyy]
  norm_num

/-- Pinned at a pair of the forced path `x₂ x u v y y₂`. -/
theorem hcW_path {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) (htx : t ≠ x) (hty : t ≠ y)
    (htx₂ : t ≠ x₂) (hty₂ : t ≠ y₂) {e : Sym2 V}
    (he : e ∈ ({s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} : Finset (Sym2 V))) :
    hcW w S e * w e =
      (∏ p ∈ ({s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} : Finset (Sym2 V)), w p) *
        hcW (addEdge w x₂ y₂) (adjS S x u v y) s(x₂, y₂) := by
  have h1 := H.hcE_eq ht htu htv htx hty htx₂ hty₂ (E := ∅)
    (fun p hp => absurd hp (Finset.not_mem_empty p)) (Finset.not_mem_empty _)
  rw [LawfulSingleton.insert_empty_eq, ← hcW_eq_hcE, ← hcTot_eq_hcE] at h1
  rw [← h1, hcW_eq_hcE, hcTot_eq_hcE, hcE_split1 ∅ {e} (fun C hC _ =>
    singleton_subset_iff.2 (H.forced hC he)), sdiff_empty, prod_singleton, union_empty, mul_comm]

/-- Pinned away from `x, u, v, y`. -/
theorem hcW_le_outside {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) (htx : t ≠ x)
    (hty : t ≠ y) (htx₂ : t ≠ x₂) (hty₂ : t ≠ y₂) {e : Sym2 V} (hex : x ∉ e) (heu : u ∉ e)
    (hev : v ∉ e) (hey : y ∉ e) (he₂ : e ≠ s(x₂, y₂)) :
    hcW w S e ≤
      (∏ p ∈ ({s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} : Finset (Sym2 V)), w p) *
        hcW (addEdge w x₂ y₂) (adjS S x u v y) e := by
  rw [hcW_eq_hcE, hcW_eq_hcE, H.hcE_eq ht htu htv htx hty htx₂ hty₂ (fun p hp => by
    rw [mem_singleton] at hp; subst hp; exact ⟨hex, heu, hev, hey⟩)
    (fun h => he₂ (mem_singleton.1 h).symm)]
  exact Nat.mul_le_mul_left _ (hcE_mono (subset_insert _ _))

/-- `h(G, x₂y₂) = 0`: the path `x₂ x u v y y₂` and `x₂y₂` would close a 6-cycle. -/
theorem hcW_x₂y₂ {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) (htx : t ≠ x) (hty : t ≠ y)
    (htx₂ : t ≠ x₂) (hty₂ : t ≠ y₂) : hcW w S s(x₂, y₂) = 0 := by
  obtain ⟨huv, hux, huy, hux₂, huy₂, hvx, hvy, hvx₂, hvy₂, hxy, hxx₂, hxy₂, hyx₂, hyy₂,
    hx₂y₂⟩ := H.dist
  apply hcW_eq_zero_of_forall
  intro C hC hxyC
  refine hC.not_closed_path H.path (H.forced hC) hxyC ?_ ht htx₂ hty₂ ?_
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by sym2_ne, by sym2_ne, by sym2_ne, by sym2_ne, by sym2_ne⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨htx, htu, htv, hty⟩

theorem mem_adjS' {t : V} (ht : t ∈ S) (htx : t ≠ x) (htu : t ≠ u) (htv : t ≠ v) (hty : t ≠ y) :
    t ∈ adjS S x u v y := mem_adjS.2 ⟨ht, htx, htu, htv, hty⟩

theorem cubic (hG : IsCubicMG w S) (wux : w s(u, x) = 1) (wvy : w s(v, y) = 1)
    (wxx : w s(x, x₂) = 1) (wyy : w s(y, y₂) = 1) (w₂ : w s(x₂, y₂) ≤ 1) :
    IsCubicMG (addEdge w x₂ y₂) (adjS S x u v y) := by
  obtain ⟨huv, hux, huy, hux₂, huy₂, hvx, hvy, hvx₂, hvy₂, hxy, hxx₂, hxy₂, hyx₂, hyy₂,
    hx₂y₂⟩ := H.dist
  have hx₂S := H.mem_adjS' H.hx₂ (Ne.symm hxx₂) (Ne.symm hux₂) (Ne.symm hvx₂) (Ne.symm hyx₂)
  have hy₂S := H.mem_adjS' H.hy₂ (Ne.symm hxy₂) (Ne.symm huy₂) (Ne.symm hvy₂) (Ne.symm hyy₂)
  refine ⟨fun t ht => ?_, fun p hp => ?_⟩
  · obtain ⟨htS, htx, htu, htv, hty⟩ := mem_adjS.1 ht
    have e1 := deg_erase (w := w) (S := ((S.erase x).erase u).erase v)
      (mem_erase.2 ⟨Ne.symm hvy, mem_erase.2 ⟨Ne.symm huy, mem_erase.2 ⟨Ne.symm hxy, H.hy⟩⟩⟩)
      (Ne.symm hty)
    have e2 := deg_erase (w := w) (S := (S.erase x).erase u)
      (mem_erase.2 ⟨Ne.symm huv, mem_erase.2 ⟨hvx, H.hv⟩⟩) (Ne.symm htv)
    have e3 := deg_erase (w := w) (S := S.erase x) (mem_erase.2 ⟨hux, H.hu⟩) (Ne.symm htu)
    have e4 := deg_erase (w := w) (S := S) H.hx (Ne.symm htx)
    have h3 := hG.1 t htS
    have zu : w s(t, u) = 0 := w_eq_zero_of_not_nbr htS htu (by rw [H.nu]; simp [htv, htx])
    have zv : w s(t, v) = 0 := w_eq_zero_of_not_nbr htS htv (by rw [H.nv]; simp [htu, hty])
    rw [deg_addEdge hx₂y₂ hx₂S hy₂S, adjS]
    rw [zv] at e2; rw [zu] at e3
    by_cases h1 : t = x₂
    · subst h1
      have zy : w s(t, y) = 0 := w_eq_zero_of_not_nbr htS hty (by rw [H.ny]; simp [htx, hx₂y₂, htv])
      rw [zy] at e1; rw [Sym2.eq_swap, wxx] at e4
      simp only [if_true, if_neg hx₂y₂]
      omega
    by_cases h2 : t = y₂
    · subst h2
      have zx : w s(t, x) = 0 := w_eq_zero_of_not_nbr htS htx (by rw [H.nx]; simp [hty, htu, Ne.symm hx₂y₂])
      rw [zx] at e4; rw [Sym2.eq_swap, wyy] at e1
      simp only [if_true, if_neg h1]
      omega
    · have zx : w s(t, x) = 0 := w_eq_zero_of_not_nbr htS htx (by rw [H.nx]; simp [hty, htu, h1])
      have zy : w s(t, y) = 0 := w_eq_zero_of_not_nbr htS hty (by rw [H.ny]; simp [htx, htv, h2])
      rw [zy] at e1; rw [zx] at e4
      simp only [if_neg h1, if_neg h2]
      omega
  · by_cases e : p = s(x₂, y₂)
    · rw [e, addEdge_self]; omega
    · have hp' := mem_edges.1 hp
      rw [addEdge_ne e] at hp' ⊢
      exact hG.2 p (mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz =>
        (mem_adjS.1 ((Finset.mem_sym2_iff.1 hp'.1) z hz)).1, hp'.2.1, hp'.2.2⟩)

theorem bigN_le (wuv : w s(u, v) = 2) (w₂ : w s(x₂, y₂) ≤ 1) :
    bigN (addEdge w x₂ y₂) (adjS S x u v y) + 4 ≤ bigN w S := by
  obtain ⟨huv, hux, huy, hux₂, huy₂, hvx, hvy, hvx₂, hvy₂, hxy, hxx₂, hxy₂, hyx₂, hyy₂,
    hx₂y₂⟩ := H.dist
  have huvD : s(u, v) ∈ digons w S :=
    mem_digons (mem_edges_of_nbrs H.hu (by rw [H.nu]; simp)) wuv
  have hsub : digons (addEdge w x₂ y₂) (adjS S x u v y) ⊆
      insert s(x₂, y₂) ((digons w S).erase s(u, v)) := by
    intro p hp
    by_cases hp2 : p = s(x₂, y₂)
    · exact hp2 ▸ mem_insert_self _ _
    refine mem_insert_of_mem ?_
    have hp' := mem_filter.1 hp
    have hpe := mem_edges.1 hp'.1
    rw [addEdge_ne hp2] at hp' hpe
    refine mem_erase.2 ⟨?_, mem_digons (mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz =>
      (mem_adjS.1 ((Finset.mem_sym2_iff.1 hpe.1) z hz)).1, hpe.2.1, hpe.2.2⟩) hp'.2⟩
    rintro rfl
    exact (mem_adjS.1 ((Finset.mem_sym2_iff.1 hpe.1) u (Sym2.mem_mk_left _ _))).2.2.1 rfl
  have h1 := (card_le_card hsub).trans (card_insert_le _ _)
  rw [card_erase_of_mem huvD] at h1
  have h2 : (adjS S x u v y).card + 4 = S.card := by
    have hsub4 : ({x, u, v, y} : Finset V) ⊆ S := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [H.hx, H.hu, H.hv, H.hy]
    have hc4 : ({x, u, v, y} : Finset V).card = 4 := by
      rw [card_insert_of_not_mem (by simp [Ne.symm hux, Ne.symm hvx, hxy]),
        card_insert_of_not_mem (by simp [huv, huy]), card_pair hvy]
    have := congrArg Finset.card H.union
    rw [card_union_of_disjoint H.disj, hc4] at this
    exact this
  have h3 : 1 ≤ (digons w S).card := card_pos.2 ⟨_, huvD⟩
  unfold bigN
  omega

end DigonAdj

/-- **`F(N - 1)` from a step of factor 2 dropping `N` by 4.** -/
theorem F_step_two_sub {N' N : ℕ} (h : N' + 4 ≤ N) : 2 * F N' ≤ F (N - 1) := by
  rw [two_mul_F]; exact F_mono (by omega)

/-- **Step 1 with `x ∼ y` single**: `h(G, e) ≤ F(N - 1)` (bridge, `D₆`, or the contraction of
`x₂ x u v y y₂`). -/
theorem step1_adj {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V} (hG : IsCubicMG w S)
    (IH : MIH V S.card) {u v x y : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (nu : nbrs w S u = {v, x}) (nv : nbrs w S v = {u, y}) (wuv : w s(u, v) = 2)
    (wux : w s(u, x) = 1) (wvy : w s(v, y) = 1) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u)
    (hyv : y ≠ v) (hxy : x ≠ y) (wxy : w s(x, y) = 1) {e : Sym2 V} (he : e ∈ edges w S) :
    hcW w S e ≤ F (bigN w S - 1) := by
  have hxS : x ∈ S := mem_S_of_nbrs (by rw [nu]; simp : x ∈ nbrs w S u)
  have hyS : y ∈ S := mem_S_of_nbrs (by rw [nv]; simp : y ∈ nbrs w S v)
  -- the third neighbours `x₂` of `x` and `y₂` of `y`
  obtain ⟨x₂, hx₂S, hx₂x, hx₂K, wxx, nx⟩ := exists_nbr_of_sum2 hG hxS (K := {u, y})
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [mem_erase.2 ⟨Ne.symm hxu, hu⟩, mem_erase.2 ⟨Ne.symm hxy, hyS⟩])
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [Sym2.eq_swap, wux]; norm_num
        · rw [wxy]; norm_num)
    (by rw [sum_pair (Ne.symm hyu), Sym2.eq_swap, wux, wxy])
  obtain ⟨y₂, hy₂S, hy₂y, hy₂K, wyy, ny⟩ := exists_nbr_of_sum2 hG hyS (K := {v, x})
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [mem_erase.2 ⟨Ne.symm hyv, hv⟩, mem_erase.2 ⟨hxy, hxS⟩])
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [Sym2.eq_swap, wvy]; norm_num
        · rw [Sym2.eq_swap, wxy]; norm_num)
    (by rw [sum_pair (Ne.symm hxv), Sym2.eq_swap, wvy, Sym2.eq_swap, wxy])
  simp only [mem_insert, mem_singleton, not_or] at hx₂K hy₂K
  obtain ⟨hx₂u, hx₂y⟩ := hx₂K
  obtain ⟨hy₂v, hy₂x⟩ := hy₂K
  have nx' : nbrs w S x = {u, y, x₂} := by rw [nx]; ext t; simp only [mem_insert, mem_singleton]; tauto
  have ny' : nbrs w S y = {v, x, y₂} := by rw [ny]; ext t; simp only [mem_insert, mem_singleton]; tauto
  have hx₂v : x₂ ≠ v := by
    rintro rfl
    have : x ∈ nbrs w S x₂ := mem_nbrs_symm hxS (by rw [nx]; simp)
    rw [nv] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    exacts [hxu h, hxy h]
  have hy₂u : y₂ ≠ u := by
    rintro rfl
    have : y ∈ nbrs w S y₂ := mem_nbrs_symm hyS (by rw [ny]; simp)
    rw [nu] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    exacts [hyv h, hxy h.symm]
  by_cases h22 : x₂ = y₂
  · -- `x₂ = y₂`: the third edge at `x₂` is a bridge
    subst h22
    obtain ⟨z, hzS, hzx₂, hzK, -, nz⟩ := exists_nbr_of_sum2 hG hx₂S (K := {x, y})
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          exacts [mem_erase.2 ⟨Ne.symm hx₂x, hxS⟩, mem_erase.2 ⟨Ne.symm hy₂y, hyS⟩])
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · rw [Sym2.eq_swap, wxx]; norm_num
          · rw [Sym2.eq_swap, wyy]; norm_num)
      (by rw [sum_pair hxy, Sym2.eq_swap, wxx, Sym2.eq_swap, wyy])
    simp only [mem_insert, mem_singleton, not_or] at hzK
    have hzu : z ≠ u := by
      rintro rfl
      have : x₂ ∈ nbrs w S z := mem_nbrs_symm hx₂S (by rw [nz]; simp)
      rw [nu] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      exacts [hx₂v h, hx₂x h]
    have hzv : z ≠ v := by
      rintro rfl
      have : x₂ ∈ nbrs w S z := mem_nbrs_symm hx₂S (by rw [nz]; simp)
      rw [nv] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      exacts [hx₂u h, hx₂y h]
    have hK : ({u, v, x, y, x₂} : Finset V) ⊆ S := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    rw [hcW_eq_zero_of_cross_le_one hK (mem_insert_self u _) hzS
      (by simp [hzu, hzv, hzK.1, hzK.2, hzx₂])
      ((card_le_card (cross_subset_of (L := {s(x₂, z)}) ?_)).trans (by simp)) e]
    · exact Nat.zero_le _
    intro a ha b hb hbK
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · rw [nu] at hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp at hbK
    · rw [nv] at hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp at hbK
    · rw [nx'] at hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp at hbK
    · rw [ny'] at hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp at hbK
    · rw [nz] at hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact mem_singleton_self _
      · simp at hbK
      · simp at hbK
  have hw₂ : w s(x₂, y₂) ≤ 2 := by
    by_cases h0 : w s(x₂, y₂) = 0
    · omega
    · exact hG.2 _ (mk_mem_edges.2 ⟨hx₂S, hy₂S, h0, h22⟩)
  have hnd6 : [u, v, x, y, x₂, y₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨huv, Ne.symm hxu, Ne.symm hyu, Ne.symm hx₂u, Ne.symm hy₂u⟩,
      ⟨Ne.symm hxv, Ne.symm hyv, Ne.symm hx₂v, Ne.symm hy₂v⟩,
      ⟨hxy, Ne.symm hx₂x, Ne.symm hy₂x⟩, ⟨Ne.symm hx₂y, Ne.symm hy₂y⟩, h22⟩
  by_cases hD6 : w s(x₂, y₂) = 2
  · -- `D₆`
    have nx₂ : nbrs w S x₂ = {x, y₂} := nbrs_eq_of_sum3 hG hx₂S
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          exacts [mem_erase.2 ⟨Ne.symm hx₂x, hxS⟩, mem_erase.2 ⟨Ne.symm h22, hy₂S⟩])
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · rw [Sym2.eq_swap, wxx]; norm_num
          · rw [hD6]; norm_num)
      (by rw [sum_pair (Ne.symm hy₂x), Sym2.eq_swap, wxx, hD6])
    have ny₂ : nbrs w S y₂ = {y, x₂} := nbrs_eq_of_sum3 hG hy₂S
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          exacts [mem_erase.2 ⟨Ne.symm hy₂y, hyS⟩, mem_erase.2 ⟨h22, hx₂S⟩])
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · rw [Sym2.eq_swap, wyy]; norm_num
          · rw [Sym2.eq_swap, hD6]; norm_num)
      (by rw [sum_pair (Ne.symm hx₂y), Sym2.eq_swap, wyy, Sym2.eq_swap, hD6])
    have h4 := hcW_le_D6 hu hv hx₂S hy₂S hnd6 nu nv nx' ny' nx₂ ny₂ wuv wux wvy wxx wyy hD6 e
    have hN : 8 ≤ bigN w S := by
      have hS6 := card_le_of_nodup hnd6 (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      have hD : 2 ≤ (digons w S).card := by
        have hsub : ({s(u, v), s(x₂, y₂)} : Finset (Sym2 V)) ⊆ digons w S := by
          intro p hp; simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact mem_digons (mk_mem_edges.2 ⟨hu, hv, by omega, huv⟩) wuv
          · exact mem_digons (mk_mem_edges.2 ⟨hx₂S, hy₂S, by omega, h22⟩) hD6
        have := card_le_card hsub
        rwa [card_pair (by sym2_ne)] at this
      unfold bigN; simp at hS6; omega
    exact h4.trans ((show 4 = F 7 by rfl) ▸ F_mono (by omega))
  -- the contraction of `x₂ x u v y y₂`
  have w₂ : w s(x₂, y₂) ≤ 1 := by omega
  have H : DigonAdj w S u v x y x₂ y₂ := ⟨hu, hv, nu, nv, nx', ny', hnd6⟩
  obtain ⟨huv', hux', huy', hux₂', huy₂', hvx', hvy', hvx₂', hvy₂', hxy', hxx₂', hxy₂', hyx₂', hyy₂',
    hx₂y₂'⟩ := H.dist
  -- a seventh vertex: a further neighbour of `x₂`
  obtain ⟨t, htS, htx₂, htK, -⟩ := exists_nbr_of_sum_lt hG hx₂S (K := {x, u, v, y, y₂})
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        exacts [mem_erase.2 ⟨hxx₂', hxS⟩, mem_erase.2 ⟨hux₂', hu⟩, mem_erase.2 ⟨hvx₂', hv⟩,
          mem_erase.2 ⟨hyx₂', hyS⟩, mem_erase.2 ⟨Ne.symm hx₂y₂', hy₂S⟩])
    (by
      have zu : w s(x₂, u) = 0 := w_eq_zero_of_not_nbr hx₂S (Ne.symm hux₂') (by rw [nu]; simp [hx₂v, hx₂x])
      have zv : w s(x₂, v) = 0 := w_eq_zero_of_not_nbr hx₂S (Ne.symm hvx₂') (by rw [nv]; simp [hx₂u, hx₂y])
      have zy : w s(x₂, y) = 0 := w_eq_zero_of_not_nbr hx₂S (Ne.symm hyx₂') (by rw [ny']; simp [hx₂v, hx₂x, h22])
      rw [sum_insert (by simp [hxu, hxv, hxy', hxy₂']), sum_insert (by simp [huv', huy', huy₂']),
        sum_insert (by simp [hvy', hvy₂']), sum_pair hyy₂', Sym2.eq_swap, wxx, zu, zv, zy]
      omega)
  simp only [mem_insert, mem_singleton, not_or] at htK
  obtain ⟨htx, htu, htv, hty, hty₂⟩ := htK
  have hcub := H.cubic hG wux wvy wxx wyy w₂
  have hN := H.bigN_le wuv w₂
  have hlt : (adjS S x u v y).card < S.card := by
    have h := congrArg Finset.card H.union
    rw [card_union_of_disjoint H.disj] at h
    have : 0 < ({x, u, v, y} : Finset V).card := card_pos.2 ⟨x, mem_insert_self _ _⟩
    omega
  have hprod := H.prodP wux wuv wvy wxx wyy
  have hx₂y₂E : s(x₂, y₂) ∈ edges (addEdge w x₂ y₂) (adjS S x u v y) :=
    mk_mem_edges.2 ⟨H.mem_adjS' hx₂S hx₂x hx₂u hx₂v hx₂y, H.mem_adjS' hy₂S hy₂x hy₂u hy₂v hy₂y,
      by rw [addEdge_self]; omega, h22⟩
  by_cases hex : e = s(x₂, y₂)
  · rw [hex, H.hcW_x₂y₂ htS htu htv htx hty htx₂ hty₂]; exact Nat.zero_le _
  by_cases hexy : e = s(x, y)
  · rw [hexy, H.hcW_xy htS htu htv htx hty]; exact Nat.zero_le _
  by_cases hon : x ∈ e ∨ u ∈ e ∨ v ∈ e ∨ y ∈ e
  · -- `e` lies on the forced path
    have hP : e ∈ ({s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} : Finset (Sym2 V)) := by
      rcases hon with h | h | h | h
      · obtain ⟨t', ht', rfl⟩ := edge_at he h
        rw [nx'] at ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl | rfl
        · simp [Sym2.eq_swap]
        · exact absurd rfl hexy
        · simp
      · obtain ⟨t', ht', rfl⟩ := edge_at he h
        rw [nu] at ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl <;> simp
      · obtain ⟨t', ht', rfl⟩ := edge_at he h
        rw [nv] at ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · simp [Sym2.eq_swap]
        · simp
      · obtain ⟨t', ht', rfl⟩ := edge_at he h
        rw [ny'] at ht'; simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl | rfl
        · simp [Sym2.eq_swap]
        · exact absurd Sym2.eq_swap hexy
        · simp
    have h1 := H.hcW_path htS htu htv htx hty htx₂ hty₂ hP
    have hwe : 1 ≤ w e := Nat.one_le_iff_ne_zero.2 (mem_edges.1 he).2.1
    have h2 := IH _ _ _ hcub hx₂y₂E hlt
    calc hcW w S e ≤ hcW w S e * w e := Nat.le_mul_of_pos_right _ hwe
      _ = 2 * hcW (addEdge w x₂ y₂) (adjS S x u v y) s(x₂, y₂) := by rw [h1, hprod]
      _ ≤ 2 * F (bigN (addEdge w x₂ y₂) (adjS S x u v y)) := Nat.mul_le_mul_left _ h2
      _ ≤ F (bigN w S - 1) := F_step_two_sub hN
  · push_neg at hon
    obtain ⟨hex', heu, hev, hey⟩ := hon
    have he' : e ∈ edges (addEdge w x₂ y₂) (adjS S x u v y) := by
      have := mem_edges.1 he
      refine mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz => ?_, by rw [addEdge_ne hex]; exact this.2.1,
        this.2.2⟩
      refine mem_adjS.2 ⟨(Finset.mem_sym2_iff.1 this.1) z hz, ?_, ?_, ?_, ?_⟩
      · rintro rfl; exact hex' hz
      · rintro rfl; exact heu hz
      · rintro rfl; exact hev hz
      · rintro rfl; exact hey hz
    have h1 := H.hcW_le_outside htS htu htv htx hty htx₂ hty₂ hex' heu hev hey hex
    rw [hprod] at h1
    exact h1.trans ((Nat.mul_le_mul_left _ (IH _ _ _ hcub he' hlt)).trans (F_step_two_sub hN))

/-! ### Step 1 -/

/-- **Step 1 (digons)**: if `G` has a digon `uv`, then `h(G, e) ≤ F(N)`. -/
theorem step1 {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V} (hG : IsCubicMG w S)
    (IH : MIH V S.card) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (wuv : w s(u, v) = 2)
    {e : Sym2 V} (he : e ∈ edges w S) : hcW w S e ≤ F (bigN w S) := by
  obtain ⟨x, hxS, hxu, hxv, wux, nu⟩ := digon_nbrs hG hu hv huv wuv
  obtain ⟨y, hyS, hyv, hyu, wvy, nv⟩ := digon_nbrs hG hv hu (Ne.symm huv) (by rw [Sym2.eq_swap]; exact wuv)
  by_cases hxy : x = y
  · subst hxy
    rw [step1_bridge hG hu hv huv nu nv wux wvy hxu hxv e]
    exact Nat.zero_le _
  have hw : w s(x, y) ≤ 2 := by
    by_cases h0 : w s(x, y) = 0
    · omega
    · exact hG.2 _ (mk_mem_edges.2 ⟨hxS, hyS, h0, hxy⟩)
  by_cases h0 : w s(x, y) = 0
  · exact step1_path hG IH ⟨hu, hv, nu, nv, by nodup_tac⟩ wuv wux wvy h0 he
  by_cases h1 : w s(x, y) = 1
  · exact (step1_adj hG IH hu hv huv nu nv wuv wux wvy hxu hxv hyu hyv hxy h1 he).trans
      (F_mono (by omega))
  -- `xy` doubled: `D₄`
  have h2 : w s(x, y) = 2 := by omega
  have nx : nbrs w S x = {u, y} := nbrs_eq_of_sum3 hG hxS
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [mem_erase.2 ⟨Ne.symm hxu, hu⟩, mem_erase.2 ⟨Ne.symm hxy, hyS⟩])
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [Sym2.eq_swap, wux]; norm_num
        · rw [h2]; norm_num)
    (by rw [sum_pair (Ne.symm hyu), Sym2.eq_swap, wux, h2])
  have ny : nbrs w S y = {v, x} := nbrs_eq_of_sum3 hG hyS
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [mem_erase.2 ⟨Ne.symm hyv, hv⟩, mem_erase.2 ⟨hxy, hxS⟩])
    (by intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [Sym2.eq_swap, wvy]; norm_num
        · rw [Sym2.eq_swap, h2]; norm_num)
    (by rw [sum_pair (Ne.symm hxv), Sym2.eq_swap, wvy, Sym2.eq_swap, h2])
  have hnd : [u, v, x, y].Nodup := by nodup_tac
  have h4 := hcW_le_D4 hu hv hnd nu nv nx ny wuv wux wvy h2 e
  have hN : 6 ≤ bigN w S := by
    have hS4 := card_le_of_nodup hnd (by
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption)
    have hD : 2 ≤ (digons w S).card := by
      have hsub : ({s(u, v), s(x, y)} : Finset (Sym2 V)) ⊆ digons w S := by
        intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact mem_digons (mk_mem_edges.2 ⟨hu, hv, by omega, huv⟩) wuv
        · exact mem_digons (mk_mem_edges.2 ⟨hxS, hyS, by omega, hxy⟩) h2
      have := card_le_card hsub
      rwa [card_pair (by sym2_ne)] at this
    unfold bigN; simp at hS4; omega
  exact h4.trans ((show 4 = F 6 by rfl) ▸ F_mono hN)

end Eppstein
