import EppsteinSuppress

/-!
# The digon reduction (Step 1 of Theorem M, case `x ≁ y`)

Let `uv` be a digon of `(w, S)`, with third neighbours `x` of `u` and `y` of `v`, where `x ≠ y`
and `x ≁ y`. Suppressing `u` (neighbours `v, x`) and then `v` (neighbours `x, y`) turns the path
`x u v y` into the single edge `xy` of `G' = (addEdge (addEdge w v x) x y, S - u - v)`
(`proof.md` Part B, Step 1). The counts:

* `hcTot_digon`: `h(G) = w(uv) · w(ux) · w(vy) · h(G', xy)`; for a cubic multigraph
  `w(uv) = 2`, `w(ux) = w(vy) = 1`, so `h(G) = 2·h(G', xy)` (the two-to-one correspondence);
* `hcW_digon_copy`: `h(G, uv) = w(ux) · w(vy) · h(G', xy)`, the one-to-one case "`e` is one of the
  parallel edges".

Both rest on `SuppHyp.hcW_suppress_edge`: pinning a suppressed edge `ua` gives
`h(G, ua) = w(ub) · h(G', ab)`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

namespace SuppHyp

variable {u a b : V} (H : SuppHyp w S u a b)
include H

/-- **Suppression pinned at a suppressed edge**: `h(G, ua) = w(ub) · h(G', ab)`. -/
theorem hcW_suppress_edge :
    hcW w S s(u, a) = w s(u, b) * hcW (addEdge w a b) (S.erase u) s(a, b) := by
  rw [hcW, hcW, mul_sum]
  refine sum_nbij' (fun C => supp C u a b) (fun C' => unsupp C' u a b) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    have h := mem_hcSet.1 (mem_filter.1 hC).1
    exact mem_filter.2 ⟨mem_hcSet.2 (H.isHC_supp h), mem_supp.2 (Or.inl rfl)⟩
  · intro C' hC'
    obtain ⟨h1, h2⟩ := mem_filter.1 hC'
    exact mem_filter.2 ⟨mem_hcSet.2 (H.isHC_unsupp (mem_hcSet.1 h1) h2),
      mem_unsupp.2 (Or.inl rfl)⟩
  · intro C hC
    exact H.unsupp_supp (mem_hcSet.1 (mem_filter.1 hC).1)
  · intro C' hC'
    obtain ⟨h1, h2⟩ := mem_filter.1 hC'
    exact H.supp_unsupp (mem_hcSet.1 h1) h2
  · intro C hC
    have h := mem_hcSet.1 (mem_filter.1 hC).1
    obtain ⟨-, hub⟩ := h.forced H.hu H.hnb
    have hab := H.ab_not_mem h
    have hne : s(u, a) ≠ s(u, b) := fun e => H.hab (Sym2.congr_right.1 e)
    have herase : (supp C u a b).erase s(a, b) = (C.erase s(u, a)).erase s(u, b) := by
      rw [supp, erase_insert]
      intro hmem
      exact hab (mem_of_mem_erase (mem_of_mem_erase hmem))
    rw [herase, ← mul_prod_erase (C.erase s(u, a)) w (mem_erase.2 ⟨Ne.symm hne, hub⟩)]
    congr 1
    refine prod_congr rfl fun p hp => (H.addEdge_of_ne ?_).symm
    rintro rfl
    exact hab (mem_of_mem_erase (mem_of_mem_erase hp))

end SuppHyp

/-! ### The digon -/

/-- The data of Step 1 with `x ≁ y`: `u, v ∈ S`, the neighbours of `u` are `v, x`, those of `v`
are `u, y`, the four vertices are distinct, and `xv`, `xy` are not edges. (For a cubic multigraph, `uv` is then a digon.) -/
structure DigonHyp (w : Sym2 V → ℕ) (S : Finset V) (u v x y : V) : Prop where
  hu : u ∈ S
  hv : v ∈ S
  hnu : nbrs w S u = {v, x}
  hnv : nbrs w S v = {u, y}
  hxy : x ≠ y
  hvx : v ≠ x
  huy : u ≠ y
  hwvx : w s(v, x) = 0
  hwxy : w s(x, y) = 0

namespace DigonHyp

variable {u v x y : V} (D : DigonHyp w S u v x y)
include D

/-- The first suppression: `u`, with neighbours `v` and `x`. -/
theorem supp1 : SuppHyp w S u v x := ⟨D.hu, D.hnu, D.hvx, D.hwvx⟩

theorem mem_x : x ≠ u ∧ x ∈ S ∧ w s(u, x) ≠ 0 :=
  mem_nbrs.1 (by rw [D.hnu]; exact mem_insert_of_mem (mem_singleton_self x))

theorem mem_y : y ≠ v ∧ y ∈ S ∧ w s(v, y) ≠ 0 :=
  mem_nbrs.1 (by rw [D.hnv]; exact mem_insert_of_mem (mem_singleton_self y))

theorem v_ne_u : v ≠ u :=
  (mem_nbrs.1 (by rw [D.hnu]; exact mem_insert_self v {x})).1

/-- After the first suppression, the neighbours of `v` are `x` and `y`. -/
theorem nbrs_after : nbrs (addEdge w v x) (S.erase u) v = {x, y} := by
  obtain ⟨hxu, hxS, -⟩ := D.mem_x
  ext t
  rw [mem_nbrs, mem_insert, mem_singleton, mem_erase]
  constructor
  · rintro ⟨htv, ⟨htu, htS⟩, hw⟩
    by_cases htx : t = x
    · exact Or.inl htx
    · right
      have hne : s(v, t) ≠ s(v, x) := fun e => htx (Sym2.congr_right.1 e)
      rw [addEdge, if_neg hne] at hw
      have : t ∈ nbrs w S v := mem_nbrs.2 ⟨htv, htS, hw⟩
      rw [D.hnv, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd rfl htu
      · rfl
  · rintro (htx | hty)
    · rw [htx]
      refine ⟨Ne.symm D.hvx, ⟨hxu, hxS⟩, ?_⟩
      rw [addEdge, if_pos rfl]
      omega
    · rw [hty]
      obtain ⟨hyv, hyS, hwy⟩ := D.mem_y
      refine ⟨hyv, ⟨Ne.symm D.huy, hyS⟩, ?_⟩
      have hne : s(v, y) ≠ s(v, x) := fun e => D.hxy (Sym2.congr_right.1 e).symm
      rw [addEdge, if_neg hne]
      exact hwy

/-- The second suppression: `v`, with neighbours `x` and `y`, after the first. -/
theorem supp2 : SuppHyp (addEdge w v x) (S.erase u) v x y := by
  refine ⟨mem_erase.2 ⟨D.v_ne_u, D.hv⟩, D.nbrs_after, D.hxy, ?_⟩
  have hne : s(x, y) ≠ s(v, x) := by
    intro e
    have hv : v ∈ s(x, y) := e ▸ Sym2.mem_mk_left v x
    rcases Sym2.mem_iff.1 hv with h | h
    · exact D.hvx h
    · exact D.mem_y.1 h.symm
  rw [addEdge, if_neg hne]
  exact D.hwxy

theorem addEdge_vy : addEdge w v x s(v, y) = w s(v, y) := by
  have hne : s(v, y) ≠ s(v, x) := fun e => D.hxy (Sym2.congr_right.1 e).symm
  rw [addEdge, if_neg hne]

/-- **Digon reduction, total count**: `h(G) = w(uv) · w(ux) · w(vy) · h(G', xy)` with
`G' = G - u - v + xy`. -/
theorem hcTot_digon :
    hcTot w S = w s(u, v) * w s(u, x) * w s(v, y) *
      hcW (addEdge (addEdge w v x) x y) ((S.erase u).erase v) s(x, y) := by
  rw [D.supp1.hcTot_suppress, D.supp2.hcW_suppress_edge, D.addEdge_vy]
  ring

/-- **Digon reduction pinned at a parallel edge**: `h(G, uv) = w(ux) · w(vy) · h(G', xy)`. -/
theorem hcW_digon_copy :
    hcW w S s(u, v) = w s(u, x) * w s(v, y) *
      hcW (addEdge (addEdge w v x) x y) ((S.erase u).erase v) s(x, y) := by
  rw [D.supp1.hcW_suppress_edge, D.supp2.hcW_suppress_edge, D.addEdge_vy]
  ring

end DigonHyp

end Eppstein
