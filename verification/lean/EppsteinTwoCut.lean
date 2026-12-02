import EppsteinSwap

/-!
# The 2-edge-cut product identity (Step 2 of Theorem M, exact)

Let `X ⊆ S` with complement `Y = S \ X`, and suppose the only edges of `(w, S)` between `X` and
`Y` are `x₁y₁` and `x₂y₂` (`x₁ ≠ x₂` in `X`, `y₁ ≠ y₂` in `Y`), each side having a third vertex.
Every Hamilton cycle `C` of `G` uses both cut edges (cut parity), and

* `C ∩ X` plus a new edge `x₁x₂` is a Hamilton cycle of `G_X = (w + x₁x₂, X)` (`restrict_isHC`);
* conversely two Hamilton cycles of `G_X` and `G_Y = (w + y₁y₂, Y)` through the new edges glue,
  across the two cut edges, to a Hamilton cycle of `G` (`glue_isHC`).

So the Hamilton cycles of `G` are in bijection with pairs, and (`Cut2Hyp.hcE_eq`)

  `hcE G (E_X ∪ E_Y) = w(x₁y₁)·w(x₂y₂)·hcE G_X (E_X + x₁x₂)·hcE G_Y (E_Y + y₁y₂)`

for pinned pairs `E_X` inside `X` and `E_Y` inside `Y`. In particular `h(G) = P_X·P_Y`
(`hcTot_eq`), and `h(G, e) = P_X(e)·P_Y` for an edge `e` inside `X` (`hcW_eq_left`), where
`P_X = hcW G_X x₁x₂` counts the Hamilton paths of `G[X]` from `x₁` to `x₂` (`proof.md` Part B,
Step 2; Part C, fact (2)).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- The pairs of a Hamilton cycle across a cut: inside `K`, inside `S \ K`, or one of two edges. -/
def CutSplit (S K : Finset V) (C : Finset (Sym2 V)) (f₁ f₂ : Sym2 V) : Prop :=
  ∀ p ∈ C, p ∈ K.sym2 ∨ p ∈ (S \ K).sym2 ∨ p = f₁ ∨ p = f₂

/-- **Restricting a Hamilton cycle to one side of a 2-edge-cut.** -/
theorem restrict_isHC {C : Finset (Sym2 V)} {K : Finset V} {k₁ k₂ o₁ o₂ t : V}
    (h : IsHC w S C) (hK : K ⊆ S) (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (ho₁ : o₁ ∉ K) (ho₂ : o₂ ∉ K)
    (hk : k₁ ≠ k₂) (hsplit : CutSplit S K C s(k₁, o₁) s(k₂, o₂)) (h₁ : s(k₁, o₁) ∈ C)
    (h₂ : s(k₂, o₂) ∈ C) (ht : t ∈ K) (htk₁ : t ≠ k₁) (htk₂ : t ≠ k₂) :
    s(k₁, k₂) ∉ C ∧ IsHC (addEdge w k₁ k₂) K (insert s(k₁, k₂) (C ∩ K.sym2)) := by
  have hk₁S := hK hk₁
  have hk₂S := hK hk₂
  have hk₁o₂ : k₁ ≠ o₂ := fun e => ho₂ (e ▸ hk₁)
  have hk₂o₁ : k₂ ≠ o₁ := fun e => ho₁ (e ▸ hk₂)
  have hk₁o₁ : k₁ ≠ o₁ := fun e => ho₁ (e ▸ hk₁)
  have hk₂o₂ : k₂ ≠ o₂ := fun e => ho₂ (e ▸ hk₂)
  -- the new pair is not in `C`
  have hnot : s(k₁, k₂) ∉ C := by
    intro hkk
    have hcl : ∀ v u, (v ∉ K ∨ v = k₁ ∨ v = k₂) → s(v, u) ∈ C → (u ∉ K ∨ u = k₁ ∨ u = k₂) := by
      intro v u hv hvu
      rcases hv with hv | hv | hv
      · rcases hsplit _ hvu with hp | hp | hp | hp
        · exact absurd ((Finset.mem_sym2_iff.1 hp) v (Sym2.mem_mk_left _ _)) hv
        · exact Or.inl (mem_sdiff.1 ((Finset.mem_sym2_iff.1 hp) u (Sym2.mem_mk_right _ _))).2
        · rcases Sym2.eq_iff.1 hp with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd (h1 ▸ hk₁) hv
          · exact Or.inr (Or.inl h2)
        · rcases Sym2.eq_iff.1 hp with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd (h1 ▸ hk₂) hv
          · exact Or.inr (Or.inr h2)
      · rw [hv] at hvu
        rcases h.nbr_of_two hk₁S h₁ hkk (Ne.symm hk₂o₁) hvu with h1 | h1
        · exact Or.inl (h1 ▸ ho₁)
        · exact Or.inr (Or.inr h1)
      · rw [hv] at hvu
        rcases h.nbr_of_two hk₂S h₂ (show s(k₂, k₁) ∈ C by rw [Sym2.eq_swap]; exact hkk)
          (Ne.symm hk₁o₂) hvu with h1 | h1
        · exact Or.inl (h1 ▸ ho₂)
        · exact Or.inr (Or.inl h1)
    rcases h.mem_of_closed (K := fun v => v ∉ K ∨ v = k₁ ∨ v = k₂) hcl hk₁S
      (Or.inr (Or.inl rfl)) (hK ht) with e | e | e
    · exact e ht
    · exact htk₁ e
    · exact htk₂ e
  refine ⟨hnot, ?_⟩
  set C' := insert s(k₁, k₂) (C ∩ K.sym2) with hC'
  -- pairs
  have hsub : C' ⊆ edges (addEdge w k₁ k₂) K := by
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact mk_mem_edges.2 ⟨hk₁, hk₂, by rw [addEdge_self]; omega, hk⟩
    · obtain ⟨hpC, hpK⟩ := mem_inter.1 hp
      have := mem_edges.1 (h.subset hpC)
      refine mem_edges.2 ⟨hpK, ?_, this.2.2⟩
      by_cases e : p = s(k₁, k₂)
      · rw [e, addEdge_self]; omega
      · rw [addEdge_ne e]; exact this.2.1
  -- the pairs of `C` at a vertex of `K`
  have hat : ∀ v ∈ K, edgesAt C v =
      edgesAt (C ∩ K.sym2) v ∪ (({s(k₁, o₁), s(k₂, o₂)} : Finset (Sym2 V)).filter (v ∈ ·)) := by
    intro v hv
    ext p
    simp only [mem_edgesAt, mem_union, mem_inter, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hpC, hvp⟩
      rcases hsplit p hpC with hp | hp | rfl | rfl
      · exact Or.inl ⟨⟨hpC, hp⟩, hvp⟩
      · exact absurd hv (mem_sdiff.1 ((Finset.mem_sym2_iff.1 hp) v hvp)).2
      · exact Or.inr ⟨Or.inl rfl, hvp⟩
      · exact Or.inr ⟨Or.inr rfl, hvp⟩
    · rintro (⟨⟨hpC, -⟩, hvp⟩ | ⟨rfl | rfl, hvp⟩)
      exacts [⟨hpC, hvp⟩, ⟨h₁, hvp⟩, ⟨h₂, hvp⟩]
  have hdisj : ∀ v, Disjoint (edgesAt (C ∩ K.sym2) v)
      (({s(k₁, o₁), s(k₂, o₂)} : Finset (Sym2 V)).filter (v ∈ ·)) := by
    intro v
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨⟨-, hpK⟩, -⟩ := mem_edgesAt.1 hp |>.imp_left mem_inter.1
    simp only [mem_filter, mem_insert, mem_singleton] at hp'
    rcases hp'.1 with rfl | rfl
    · exact ho₁ ((Finset.mem_sym2_iff.1 hpK) o₁ (Sym2.mem_mk_right _ _))
    · exact ho₂ ((Finset.mem_sym2_iff.1 hpK) o₂ (Sym2.mem_mk_right _ _))
  have hdeg : ∀ v ∈ K, (edgesAt C' v).card = 2 := by
    intro v hv
    have h2 := h.card_edgesAt (hK hv)
    rw [hat v hv, card_union_of_disjoint (hdisj v)] at h2
    have hnotin : s(k₁, k₂) ∉ edgesAt (C ∩ K.sym2) v := fun hm =>
      hnot (mem_inter.1 (mem_edgesAt.1 hm).1).1
    by_cases hv1 : v = k₁
    · subst hv1
      have : (({s(v, o₁), s(k₂, o₂)} : Finset (Sym2 V)).filter (v ∈ ·)) = {s(v, o₁)} := by
        ext p; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hp⟩
          · rfl
          · rcases Sym2.mem_iff.1 hp with e | e
            · exact absurd e hk
            · exact absurd e hk₁o₂
        · rintro rfl; exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
      rw [this, card_singleton] at h2
      rw [hC', edgesAt_insert_of_mem (Sym2.mem_mk_left _ _), card_insert_of_not_mem hnotin]
      omega
    by_cases hv2 : v = k₂
    · subst hv2
      have : (({s(k₁, o₁), s(v, o₂)} : Finset (Sym2 V)).filter (v ∈ ·)) = {s(v, o₂)} := by
        ext p; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hp⟩
          · rcases Sym2.mem_iff.1 hp with e | e
            · exact absurd e.symm hk
            · exact absurd e hk₂o₁
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, Sym2.mem_mk_left _ _⟩
      rw [this, card_singleton] at h2
      rw [hC', edgesAt_insert_of_mem (Sym2.mem_mk_right _ _), card_insert_of_not_mem hnotin]
      omega
    · have : (({s(k₁, o₁), s(k₂, o₂)} : Finset (Sym2 V)).filter (v ∈ ·)) = ∅ := by
        ext p; simp only [mem_filter, mem_insert, mem_singleton, Finset.not_mem_empty, iff_false,
          not_and]
        rintro (rfl | rfl) hp
        · rcases Sym2.mem_iff.1 hp with e | e
          · exact hv1 e
          · exact ho₁ (e ▸ hv)
        · rcases Sym2.mem_iff.1 hp with e | e
          · exact hv2 e
          · exact ho₂ (e ▸ hv)
      rw [this, card_empty, add_zero] at h2
      rw [hC', edgesAt_insert_of_not_mem (fun hm => by
        rcases Sym2.mem_iff.1 hm with e | e
        · exact hv1 e
        · exact hv2 e)]
      exact h2
  refine ⟨hsub, ⟨k₁, hk₁⟩, fun v hv => ?_, ?_⟩
  · rw [card_cnbr_eq (fun p hp => edges_inside (hsub hp))]
    exact hdeg v hv
  · intro a ha b hb
    have hc := rtg_contract (r := fun c d => s(c, d) ∈ C) (R := fun v => v ∉ K) (x := k₁)
      (y := k₂)
      (fun c d hcd hc hd => by
        have hc' : c ∈ K := not_not.1 hc
        rcases hsplit _ hcd with hp | hp | hp | hp
        · exact absurd ((Finset.mem_sym2_iff.1 hp) d (Sym2.mem_mk_right _ _)) hd
        · exact absurd hc' (mem_sdiff.1 ((Finset.mem_sym2_iff.1 hp) c (Sym2.mem_mk_left _ _))).2
        · rcases Sym2.eq_iff.1 hp with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inl h1
          · exact absurd (h1 ▸ hc') ho₁
        · rcases Sym2.eq_iff.1 hp with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inr h1
          · exact absurd (h1 ▸ hc') ho₂)
      (fun c d hcd hc hd => by
        have hd' : d ∈ K := not_not.1 hd
        rcases hsplit _ hcd with hp | hp | hp | hp
        · exact absurd ((Finset.mem_sym2_iff.1 hp) c (Sym2.mem_mk_left _ _)) hc
        · exact absurd hd' (mem_sdiff.1 ((Finset.mem_sym2_iff.1 hp) d (Sym2.mem_mk_right _ _))).2
        · rcases Sym2.eq_iff.1 hp with ⟨-, h2⟩ | ⟨-, h2⟩
          · exact absurd (h2 ▸ hd') ho₁
          · exact Or.inl h2
        · rcases Sym2.eq_iff.1 hp with ⟨-, h2⟩ | ⟨-, h2⟩
          · exact absurd (h2 ▸ hd') ho₂
          · exact Or.inr h2)
      (not_not.2 ha) (not_not.2 hb) (h.conn (hK ha) (hK hb))
    refine hc.mono fun c d hcd => ?_
    rcases hcd with ⟨hcdC, hc, hd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine mem_insert_of_mem (mem_inter.2 ⟨hcdC, ?_⟩)
      rw [Finset.mem_sym2_iff]
      intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      exacts [not_not.1 hc, not_not.1 hd]
    · exact mem_insert_self _ _
    · rw [Sym2.eq_swap]; exact mem_insert_self _ _

theorem edgesAt_erase (C : Finset (Sym2 V)) (f : Sym2 V) (v : V) :
    edgesAt (C.erase f) v = (edgesAt C v).erase f := by
  ext p; simp only [mem_edgesAt, mem_erase]; tauto

theorem not_mem_sym2_of {K : Finset V} {p : Sym2 V} {z : V} (hz : z ∈ p) (hzK : z ∉ K) :
    p ∉ K.sym2 := fun h => hzK ((Finset.mem_sym2_iff.1 h) z hz)

theorem card_edgesAt_insert {D : Finset (Sym2 V)} {f : Sym2 V} (hf : f ∉ D) (v : V) :
    (edgesAt (insert f D) v).card = (edgesAt D v).card + if v ∈ f then 1 else 0 := by
  by_cases hv : v ∈ f
  · rw [edgesAt_insert_of_mem hv, card_insert_of_not_mem (fun h => hf (mem_edgesAt.1 h).1),
      if_pos hv]
  · rw [edgesAt_insert_of_not_mem hv, if_neg hv, add_zero]

theorem card_edgesAt_erase {C : Finset (Sym2 V)} {f : Sym2 V} (hf : f ∈ C) (v : V) :
    (edgesAt (C.erase f) v).card + (if v ∈ f then 1 else 0) = (edgesAt C v).card := by
  rw [edgesAt_erase]
  by_cases hv : v ∈ f
  · have hm : f ∈ edgesAt C v := mem_edgesAt.2 ⟨hf, hv⟩
    rw [card_erase_of_mem hm, if_pos hv]
    have := card_pos.2 ⟨f, hm⟩
    omega
  · rw [erase_eq_of_not_mem (fun h => hv (mem_edgesAt.1 h).2), if_neg hv, add_zero]

/-- **Gluing two sides of a 2-edge-cut.** -/
theorem glue_isHC {X : Finset V} {C₁ C₂ : Finset (Sym2 V)} {x₁ x₂ y₁ y₂ : V}
    (hX : X ⊆ S) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ S \ X) (hy₂ : y₂ ∈ S \ X)
    (hx : x₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) (hw₁ : w s(x₁, y₁) ≠ 0) (hw₂ : w s(x₂, y₂) ≠ 0)
    (h₁ : IsHC (addEdge w x₁ x₂) X C₁) (hm₁ : s(x₁, x₂) ∈ C₁)
    (h₂ : IsHC (addEdge w y₁ y₂) (S \ X) C₂) (hm₂ : s(y₁, y₂) ∈ C₂) :
    IsHC w S (insert s(x₁, y₁) (insert s(x₂, y₂) (C₁.erase s(x₁, x₂) ∪ C₂.erase s(y₁, y₂)))) := by
  obtain ⟨hy₁S, hy₁X⟩ := mem_sdiff.1 hy₁
  obtain ⟨hy₂S, hy₂X⟩ := mem_sdiff.1 hy₂
  have hx₁y₁ : x₁ ≠ y₁ := fun e => hy₁X (e ▸ hx₁)
  have hx₂y₂ : x₂ ≠ y₂ := fun e => hy₂X (e ▸ hx₂)
  have hx₁y₂ : x₁ ≠ y₂ := fun e => hy₂X (e ▸ hx₁)
  have hx₂y₁ : x₂ ≠ y₁ := fun e => hy₁X (e ▸ hx₂)
  set D₁ := C₁.erase s(x₁, x₂) with hD₁
  set D₂ := C₂.erase s(y₁, y₂) with hD₂
  set C := insert s(x₁, y₁) (insert s(x₂, y₂) (D₁ ∪ D₂)) with hC
  have hD₁X : ∀ p ∈ D₁, p ∈ X.sym2 := fun p hp => (mem_edges.1 (h₁.subset (mem_of_mem_erase hp))).1
  have hD₂Y : ∀ p ∈ D₂, p ∈ (S \ X).sym2 := fun p hp =>
    (mem_edges.1 (h₂.subset (mem_of_mem_erase hp))).1
  have hf₁D : s(x₁, y₁) ∉ D₁ ∪ D₂ := by
    intro h
    rcases mem_union.1 h with h | h
    · exact not_mem_sym2_of (Sym2.mem_mk_right _ _) hy₁X (hD₁X _ h)
    · exact not_mem_sym2_of (Sym2.mem_mk_left _ _) (fun h => (mem_sdiff.1 h).2 hx₁) (hD₂Y _ h)
  have hf₂D : s(x₂, y₂) ∉ D₁ ∪ D₂ := by
    intro h
    rcases mem_union.1 h with h | h
    · exact not_mem_sym2_of (Sym2.mem_mk_right _ _) hy₂X (hD₁X _ h)
    · exact not_mem_sym2_of (Sym2.mem_mk_left _ _) (fun h => (mem_sdiff.1 h).2 hx₂) (hD₂Y _ h)
  have hf₁₂ : s(x₁, y₁) ≠ s(x₂, y₂) := fun e => by
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
    · exact hx h
    · exact hx₁y₂ h
  have hf₁ : s(x₁, y₁) ∉ insert s(x₂, y₂) (D₁ ∪ D₂) := by
    rw [mem_insert, not_or]; exact ⟨hf₁₂, hf₁D⟩
  -- pairs
  have hsub : C ⊆ edges w S := by
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact mk_mem_edges.2 ⟨hX hx₁, hy₁S, hw₁, hx₁y₁⟩
    rcases mem_insert.1 hp with rfl | hp
    · exact mk_mem_edges.2 ⟨hX hx₂, hy₂S, hw₂, hx₂y₂⟩
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨hne, hpC⟩ := mem_erase.1 hp
      have := mem_edges.1 (h₁.subset hpC)
      rw [addEdge_ne hne] at this
      exact mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz => hX ((Finset.mem_sym2_iff.1 this.1) z hz),
        this.2.1, this.2.2⟩
    · obtain ⟨hne, hpC⟩ := mem_erase.1 hp
      have := mem_edges.1 (h₂.subset hpC)
      rw [addEdge_ne hne] at this
      exact mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz =>
        (mem_sdiff.1 ((Finset.mem_sym2_iff.1 this.1) z hz)).1, this.2.1, this.2.2⟩
  -- degrees
  have hD₂X : ∀ v ∈ X, edgesAt D₂ v = ∅ := by
    intro v hv
    ext p; simp only [mem_edgesAt, Finset.not_mem_empty, iff_false, not_and]
    intro hp hvp
    exact (mem_sdiff.1 ((Finset.mem_sym2_iff.1 (hD₂Y p hp)) v hvp)).2 hv
  have hD₁Y : ∀ v ∈ S \ X, edgesAt D₁ v = ∅ := by
    intro v hv
    ext p; simp only [mem_edgesAt, Finset.not_mem_empty, iff_false, not_and]
    intro hp hvp
    exact (mem_sdiff.1 hv).2 ((Finset.mem_sym2_iff.1 (hD₁X p hp)) v hvp)
  have hdisj : Disjoint D₁ D₂ := by
    rw [disjoint_left]
    intro p h1 h2
    induction p using Sym2.ind with
    | h c d =>
      exact (mem_sdiff.1 ((Finset.mem_sym2_iff.1 (hD₂Y _ h2)) c (Sym2.mem_mk_left _ _))).2
        ((Finset.mem_sym2_iff.1 (hD₁X _ h1)) c (Sym2.mem_mk_left _ _))
  have hdeg : ∀ v ∈ S, (edgesAt C v).card = 2 := by
    intro v hv
    rw [hC, card_edgesAt_insert hf₁ v, card_edgesAt_insert hf₂D v, edgesAt_union,
      card_union_of_disjoint (edgesAt_disjoint hdisj v)]
    by_cases hvX : v ∈ X
    · rw [hD₂X v hvX, card_empty, add_zero]
      have e1 := card_edgesAt_erase hm₁ v
      rw [← hD₁, h₁.card_edgesAt hvX] at e1
      have hvy₁ : v ≠ y₁ := fun e => hy₁X (e ▸ hvX)
      have hvy₂ : v ≠ y₂ := fun e => hy₂X (e ▸ hvX)
      have key : (if v ∈ s(x₂, y₂) then 1 else 0) + (if v ∈ s(x₁, y₁) then 1 else 0) =
          (if v ∈ s(x₁, x₂) then 1 else 0) := by
        simp only [Sym2.mem_iff, hvy₁, hvy₂, or_false]
        by_cases h1 : v = x₁
        · subst h1; simp [hx]
        · by_cases h2 : v = x₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      omega
    · have hvY : v ∈ S \ X := mem_sdiff.2 ⟨hv, hvX⟩
      rw [hD₁Y v hvY, card_empty, zero_add]
      have e1 := card_edgesAt_erase hm₂ v
      rw [← hD₂, h₂.card_edgesAt hvY] at e1
      have hvx₁ : v ≠ x₁ := fun e => hvX (e ▸ hx₁)
      have hvx₂ : v ≠ x₂ := fun e => hvX (e ▸ hx₂)
      have key : (if v ∈ s(x₂, y₂) then 1 else 0) + (if v ∈ s(x₁, y₁) then 1 else 0) =
          (if v ∈ s(y₁, y₂) then 1 else 0) := by
        simp only [Sym2.mem_iff, hvx₁, hvx₂, false_or]
        by_cases h1 : v = y₁
        · subst h1; simp [hy₁y₂]
        · by_cases h2 : v = y₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      omega
  refine ⟨hsub, ⟨x₁, hX hx₁⟩, fun v hv => ?_, ?_⟩
  · rw [card_cnbr_eq (fun p hp => edges_inside (hsub hp))]
    exact hdeg v hv
  -- connectivity: everything reaches `x₁`
  have hsymm : ∀ c d, s(c, d) ∈ C → s(d, c) ∈ C := fun c d h => by rw [Sym2.eq_swap]; exact h
  have hy12 : Relation.ReflTransGen (fun c d => s(c, d) ∈ C) y₁ y₂ :=
    rtg_mono_set (fun p hp => mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hp)))
      (h₂.rtg_erase hm₂ hy₁ hy₂)
  have hx12 : Relation.ReflTransGen (fun c d => s(c, d) ∈ C) x₁ x₂ :=
    ((Relation.ReflTransGen.single (mem_insert_self _ _)).trans hy12).tail
      (hsymm _ _ (mem_insert_of_mem (mem_insert_self _ _)))
  have hall : ∀ a ∈ S, Relation.ReflTransGen (fun c d => s(c, d) ∈ C) a x₁ := by
    intro a ha
    by_cases haX : a ∈ X
    · refine rtg_lift hx12 hsymm ((h₁.conn haX hx₁).mono fun c d hcd => ?_)
      by_cases e : s(c, d) = s(x₁, x₂)
      · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_erase.2 ⟨e, hcd⟩))))
    · have haY : a ∈ S \ X := mem_sdiff.2 ⟨ha, haX⟩
      exact (rtg_mono_set (fun p hp => mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hp)))
        (h₂.rtg_erase hm₂ haY hy₁)).tail (hsymm _ _ (mem_insert_self _ _))
  intro a ha b hb
  exact (hall a ha).trans (rtg_symm (hall b hb))

/-! ### The product identity -/

/-- The data of Step 2: the only edges between `X` and `S \ X` are `x₁y₁` and `x₂y₂`, with
`x₁ ≠ x₂`, `y₁ ≠ y₂`, and each side has a third vertex. -/
structure Cut2Hyp (w : Sym2 V → ℕ) (S X : Finset V) (x₁ x₂ y₁ y₂ : V) : Prop where
  hX : X ⊆ S
  hx₁ : x₁ ∈ X
  hx₂ : x₂ ∈ X
  hy₁ : y₁ ∈ S \ X
  hy₂ : y₂ ∈ S \ X
  hx : x₁ ≠ x₂
  hy : y₁ ≠ y₂
  hcut : cross X (edges w S) ⊆ {s(x₁, y₁), s(x₂, y₂)}
  hw₁ : w s(x₁, y₁) ≠ 0
  hw₂ : w s(x₂, y₂) ≠ 0
  tX : ∃ t ∈ X, t ≠ x₁ ∧ t ≠ x₂
  tY : ∃ t ∈ S \ X, t ≠ y₁ ∧ t ≠ y₂

namespace Cut2Hyp

variable {X : Finset V} {x₁ x₂ y₁ y₂ : V} (H : Cut2Hyp w S X x₁ x₂ y₁ y₂)
include H

theorem split {C : Finset (Sym2 V)} (hC : IsHC w S C) : CutSplit S X C s(x₁, y₁) s(x₂, y₂) := by
  intro p hp
  induction p using Sym2.ind with
  | h u v =>
    have huS := hC.inside hp u (Sym2.mem_mk_left _ _)
    have hvS := hC.inside hp v (Sym2.mem_mk_right _ _)
    have huv : u ≠ v := fun e => hC.nodiag hp (by rw [e]; exact Sym2.mk_isDiag_iff.2 rfl)
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · exact Or.inl (Finset.mk_mem_sym2_iff.2 ⟨hu, hv⟩)
    · have : s(u, v) ∈ cross X (edges w S) :=
        mem_cross.2 ⟨hC.subset hp, (cross_mk_iff X huv).2 (Or.inl ⟨hu, hv⟩)⟩
      have := H.hcut this
      simp only [mem_insert, mem_singleton] at this
      exact Or.inr (Or.inr this)
    · have : s(u, v) ∈ cross X (edges w S) :=
        mem_cross.2 ⟨hC.subset hp, (cross_mk_iff X huv).2 (Or.inr ⟨hu, hv⟩)⟩
      have := H.hcut this
      simp only [mem_insert, mem_singleton] at this
      exact Or.inr (Or.inr this)
    · exact Or.inr (Or.inl (Finset.mk_mem_sym2_iff.2 ⟨mem_sdiff.2 ⟨huS, hu⟩,
        mem_sdiff.2 ⟨hvS, hv⟩⟩))

theorem mem_cut {C : Finset (Sym2 V)} (hC : IsHC w S C) : s(x₁, y₁) ∈ C ∧ s(x₂, y₂) ∈ C :=
  hC.mem_of_cross_two H.hX H.hx₁ (mem_sdiff.1 H.hy₁).1 (mem_sdiff.1 H.hy₁).2 H.hcut

theorem restrictX {C : Finset (Sym2 V)} (hC : IsHC w S C) :
    s(x₁, x₂) ∉ C ∧ IsHC (addEdge w x₁ x₂) X (insert s(x₁, x₂) (C ∩ X.sym2)) := by
  obtain ⟨t, ht, htx₁, htx₂⟩ := H.tX
  exact restrict_isHC hC H.hX H.hx₁ H.hx₂ (mem_sdiff.1 H.hy₁).2 (mem_sdiff.1 H.hy₂).2 H.hx
    (H.split hC) (H.mem_cut hC).1 (H.mem_cut hC).2 ht htx₁ htx₂

theorem restrictY {C : Finset (Sym2 V)} (hC : IsHC w S C) :
    s(y₁, y₂) ∉ C ∧ IsHC (addEdge w y₁ y₂) (S \ X) (insert s(y₁, y₂) (C ∩ (S \ X).sym2)) := by
  obtain ⟨t, ht, hty₁, hty₂⟩ := H.tY
  have hsplit : CutSplit S (S \ X) C s(y₁, x₁) s(y₂, x₂) := by
    intro p hp
    rw [sdiff_sdiff_eq_self H.hX, Sym2.eq_swap (a := y₁), Sym2.eq_swap (a := y₂)]
    rcases H.split hC p hp with h | h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have h₁ : s(y₁, x₁) ∈ C := by rw [Sym2.eq_swap]; exact (H.mem_cut hC).1
  have h₂ : s(y₂, x₂) ∈ C := by rw [Sym2.eq_swap]; exact (H.mem_cut hC).2
  exact restrict_isHC hC sdiff_subset H.hy₁ H.hy₂ (fun h => (mem_sdiff.1 h).2 H.hx₁)
    (fun h => (mem_sdiff.1 h).2 H.hx₂) H.hy hsplit h₁ h₂ ht hty₁ hty₂

theorem glue {C₁ C₂ : Finset (Sym2 V)} (h₁ : IsHC (addEdge w x₁ x₂) X C₁) (hm₁ : s(x₁, x₂) ∈ C₁)
    (h₂ : IsHC (addEdge w y₁ y₂) (S \ X) C₂) (hm₂ : s(y₁, y₂) ∈ C₂) :
    IsHC w S (insert s(x₁, y₁) (insert s(x₂, y₂) (C₁.erase s(x₁, x₂) ∪ C₂.erase s(y₁, y₂)))) :=
  glue_isHC H.hX H.hx₁ H.hx₂ H.hy₁ H.hy₂ H.hx H.hy H.hw₁ H.hw₂ h₁ hm₁ h₂ hm₂

theorem f₁_not_X : s(x₁, y₁) ∉ X.sym2 :=
  not_mem_sym2_of (Sym2.mem_mk_right _ _) (mem_sdiff.1 H.hy₁).2

theorem f₂_not_X : s(x₂, y₂) ∉ X.sym2 :=
  not_mem_sym2_of (Sym2.mem_mk_right _ _) (mem_sdiff.1 H.hy₂).2

theorem f₁_not_Y : s(x₁, y₁) ∉ (S \ X).sym2 :=
  not_mem_sym2_of (Sym2.mem_mk_left _ _) (fun h => (mem_sdiff.1 h).2 H.hx₁)

theorem f₂_not_Y : s(x₂, y₂) ∉ (S \ X).sym2 :=
  not_mem_sym2_of (Sym2.mem_mk_left _ _) (fun h => (mem_sdiff.1 h).2 H.hx₂)

theorem XY_disj {p : Sym2 V} (h₁ : p ∈ X.sym2) (h₂ : p ∈ (S \ X).sym2) : False := by
  induction p using Sym2.ind with
  | h c d =>
    exact (mem_sdiff.1 ((Finset.mem_sym2_iff.1 h₂) c (Sym2.mem_mk_left _ _))).2
      ((Finset.mem_sym2_iff.1 h₁) c (Sym2.mem_mk_left _ _))

theorem f₁₂ : s(x₁, y₁) ≠ s(x₂, y₂) := fun e => by
  rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
  · exact H.hx h
  · exact (mem_sdiff.1 H.hy₂).2 (h ▸ H.hx₁)

/-- **The 2-edge-cut product identity.** For pinned pairs `E₁` inside `X` and `E₂` inside
`S \ X`,
`hcE G (E₁ ∪ E₂) = w(x₁y₁)·w(x₂y₂)·hcE G_X (E₁ + x₁x₂)·hcE G_Y (E₂ + y₁y₂)`. -/
theorem hcE_eq {E₁ E₂ : Finset (Sym2 V)} (hE₁ : E₁ ⊆ X.sym2) (hE₂ : E₂ ⊆ (S \ X).sym2)
    (h₁ : s(x₁, x₂) ∉ E₁) (h₂ : s(y₁, y₂) ∉ E₂) :
    hcE w S (E₁ ∪ E₂) = w s(x₁, y₁) * w s(x₂, y₂) *
      (hcE (addEdge w x₁ x₂) X (insert s(x₁, x₂) E₁) *
        hcE (addEdge w y₁ y₂) (S \ X) (insert s(y₁, y₂) E₂)) := by
  rw [hcE, hcE, hcE, sum_mul_sum, ← sum_product', mul_sum]
  refine sum_nbij' (fun C => (insert s(x₁, x₂) (C ∩ X.sym2), insert s(y₁, y₂) (C ∩ (S \ X).sym2)))
    (fun q => insert s(x₁, y₁) (insert s(x₂, y₂) (q.1.erase s(x₁, x₂) ∪ q.2.erase s(y₁, y₂))))
    ?_ ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    have hCh := mem_hcSet.1 hC1
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_hcSet.2 (H.restrictX hCh).2, ?_⟩,
      mem_filter.2 ⟨mem_hcSet.2 (H.restrictY hCh).2, ?_⟩⟩
    · exact insert_subset_insert _ fun p hp => mem_inter.2 ⟨hC2 (mem_union_left _ hp), hE₁ hp⟩
    · exact insert_subset_insert _ fun p hp => mem_inter.2 ⟨hC2 (mem_union_right _ hp), hE₂ hp⟩
  · intro q hq
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    obtain ⟨hq1a, hq1b⟩ := mem_filter.1 hq1
    obtain ⟨hq2a, hq2b⟩ := mem_filter.1 hq2
    refine mem_filter.2 ⟨mem_hcSet.2 (H.glue (mem_hcSet.1 hq1a) (hq1b (mem_insert_self _ _))
      (mem_hcSet.1 hq2a) (hq2b (mem_insert_self _ _))), ?_⟩
    refine union_subset (fun p hp => ?_) (fun p hp => ?_)
    · refine mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_erase.2 ⟨?_, ?_⟩)))
      · rintro rfl; exact h₁ hp
      · exact hq1b (mem_insert_of_mem hp)
    · refine mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_erase.2 ⟨?_, ?_⟩)))
      · rintro rfl; exact h₂ hp
      · exact hq2b (mem_insert_of_mem hp)
  · intro C hC
    have hCh := mem_hcSet.1 (mem_filter.1 hC).1
    have hn1 : s(x₁, x₂) ∉ C ∩ X.sym2 := fun h => (H.restrictX hCh).1 (mem_inter.1 h).1
    have hn2 : s(y₁, y₂) ∉ C ∩ (S \ X).sym2 := fun h => (H.restrictY hCh).1 (mem_inter.1 h).1
    simp only
    rw [erase_insert hn1, erase_insert hn2]
    ext p
    simp only [mem_insert, mem_union, mem_inter]
    constructor
    · rintro (rfl | rfl | ⟨h, -⟩ | ⟨h, -⟩)
      exacts [(H.mem_cut hCh).1, (H.mem_cut hCh).2, h, h]
    · intro hp
      rcases H.split hCh p hp with h | h | h | h
      exacts [Or.inr (Or.inr (Or.inl ⟨hp, h⟩)), Or.inr (Or.inr (Or.inr ⟨hp, h⟩)), Or.inl h,
        Or.inr (Or.inl h)]
  · intro q hq
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    obtain ⟨hq1a, hq1b⟩ := mem_filter.1 hq1
    obtain ⟨hq2a, hq2b⟩ := mem_filter.1 hq2
    have hm₁ : s(x₁, x₂) ∈ q.1 := hq1b (mem_insert_self _ _)
    have hm₂ : s(y₁, y₂) ∈ q.2 := hq2b (mem_insert_self _ _)
    have hX1 : ∀ p ∈ q.1, p ∈ X.sym2 := fun p hp => (mem_edges.1 ((mem_hcSet.1 hq1a).subset hp)).1
    have hY2 : ∀ p ∈ q.2, p ∈ (S \ X).sym2 := fun p hp =>
      (mem_edges.1 ((mem_hcSet.1 hq2a).subset hp)).1
    have e1 : insert s(x₁, y₁) (insert s(x₂, y₂) (q.1.erase s(x₁, x₂) ∪ q.2.erase s(y₁, y₂))) ∩
        X.sym2 = q.1.erase s(x₁, x₂) := by
      ext p
      simp only [mem_inter, mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | rfl | h | h, hpX⟩
        · exact absurd hpX H.f₁_not_X
        · exact absurd hpX H.f₂_not_X
        · exact h
        · exact (H.XY_disj hpX (hY2 p (mem_of_mem_erase h))).elim
      · intro h
        exact ⟨Or.inr (Or.inr (Or.inl h)), hX1 p (mem_of_mem_erase h)⟩
    have e2 : insert s(x₁, y₁) (insert s(x₂, y₂) (q.1.erase s(x₁, x₂) ∪ q.2.erase s(y₁, y₂))) ∩
        (S \ X).sym2 = q.2.erase s(y₁, y₂) := by
      ext p
      simp only [mem_inter, mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | rfl | h | h, hpY⟩
        · exact absurd hpY H.f₁_not_Y
        · exact absurd hpY H.f₂_not_Y
        · exact (H.XY_disj (hX1 p (mem_of_mem_erase h)) hpY).elim
        · exact h
      · intro h
        exact ⟨Or.inr (Or.inr (Or.inr h)), hY2 p (mem_of_mem_erase h)⟩
    simp only
    rw [e1, e2, insert_erase hm₁, insert_erase hm₂]
  · intro C hC
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    have hCh := mem_hcSet.1 hC1
    have hn1 : s(x₁, x₂) ∉ C := (H.restrictX hCh).1
    have hn2 : s(y₁, y₂) ∉ C := (H.restrictY hCh).1
    set A := (C ∩ X.sym2) \ E₁ with hA
    set B := (C ∩ (S \ X).sym2) \ E₂ with hB
    have hA' : insert s(x₁, x₂) (C ∩ X.sym2) \ insert s(x₁, x₂) E₁ = A := by
      ext p
      simp only [hA, mem_sdiff, mem_insert, mem_inter, not_or]
      constructor
      · rintro ⟨rfl | h, hne, hE⟩
        · exact absurd rfl hne
        · exact ⟨h, hE⟩
      · rintro ⟨h, hE⟩
        exact ⟨Or.inr h, fun e => hn1 (e ▸ h.1), hE⟩
    have hB' : insert s(y₁, y₂) (C ∩ (S \ X).sym2) \ insert s(y₁, y₂) E₂ = B := by
      ext p
      simp only [hB, mem_sdiff, mem_insert, mem_inter, not_or]
      constructor
      · rintro ⟨rfl | h, hne, hE⟩
        · exact absurd rfl hne
        · exact ⟨h, hE⟩
      · rintro ⟨h, hE⟩
        exact ⟨Or.inr h, fun e => hn2 (e ▸ h.1), hE⟩
    have hAw : ∏ p ∈ A, addEdge w x₁ x₂ p = ∏ p ∈ A, w p :=
      prod_congr rfl fun p hp => addEdge_ne fun e => hn1 (e ▸ (mem_inter.1 (mem_sdiff.1 hp).1).1)
    have hBw : ∏ p ∈ B, addEdge w y₁ y₂ p = ∏ p ∈ B, w p :=
      prod_congr rfl fun p hp => addEdge_ne fun e => hn2 (e ▸ (mem_inter.1 (mem_sdiff.1 hp).1).1)
    have hCE : C \ (E₁ ∪ E₂) = insert s(x₁, y₁) (insert s(x₂, y₂) (A ∪ B)) := by
      ext p
      simp only [hA, hB, mem_sdiff, mem_union, mem_insert, mem_inter, not_or]
      constructor
      · rintro ⟨hp, hE1, hE2⟩
        rcases H.split hCh p hp with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl ⟨⟨hp, h⟩, hE1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨hp, h⟩, hE2⟩))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (rfl | rfl | ⟨⟨hp, hpX⟩, hE1⟩ | ⟨⟨hp, hpY⟩, hE2⟩)
        · exact ⟨(H.mem_cut hCh).1, fun h => H.f₁_not_X (hE₁ h), fun h => H.f₁_not_Y (hE₂ h)⟩
        · exact ⟨(H.mem_cut hCh).2, fun h => H.f₂_not_X (hE₁ h), fun h => H.f₂_not_Y (hE₂ h)⟩
        · exact ⟨hp, hE1, fun h => H.XY_disj hpX (hE₂ h)⟩
        · exact ⟨hp, fun h => H.XY_disj (hE₁ h) hpY, hE2⟩
    have hAB : Disjoint A B := by
      rw [disjoint_left]
      intro p hpA hpB
      exact H.XY_disj (mem_inter.1 (mem_sdiff.1 hpA).1).2 (mem_inter.1 (mem_sdiff.1 hpB).1).2
    have hf₂AB : s(x₂, y₂) ∉ A ∪ B := by
      intro h
      rcases mem_union.1 h with h | h
      · exact H.f₂_not_X (mem_inter.1 (mem_sdiff.1 h).1).2
      · exact H.f₂_not_Y (mem_inter.1 (mem_sdiff.1 h).1).2
    have hf₁AB : s(x₁, y₁) ∉ insert s(x₂, y₂) (A ∪ B) := by
      rw [mem_insert, not_or]
      refine ⟨H.f₁₂, fun h => ?_⟩
      rcases mem_union.1 h with h | h
      · exact H.f₁_not_X (mem_inter.1 (mem_sdiff.1 h).1).2
      · exact H.f₁_not_Y (mem_inter.1 (mem_sdiff.1 h).1).2
    simp only
    rw [hA', hB', hAw, hBw, hCE, prod_insert hf₁AB, prod_insert hf₂AB, prod_union hAB]
    ring

/-- **`h(G) = w(x₁y₁)·w(x₂y₂)·P_X·P_Y`**, with `P_X = h(G_X, x₁x₂)` and `P_Y = h(G_Y, y₁y₂)`
(`proof.md` Part C, fact (2)). -/
theorem hcTot_eq : hcTot w S = w s(x₁, y₁) * w s(x₂, y₂) *
    (hcW (addEdge w x₁ x₂) X s(x₁, x₂) * hcW (addEdge w y₁ y₂) (S \ X) s(y₁, y₂)) := by
  have := H.hcE_eq (E₁ := ∅) (E₂ := ∅) (empty_subset _) (empty_subset _)
    (Finset.not_mem_empty _) (Finset.not_mem_empty _)
  rw [union_empty, ← hcTot_eq_hcE, LawfulSingleton.insert_empty_eq,
    LawfulSingleton.insert_empty_eq] at this
  rw [this, hcW_eq_hcE, hcW_eq_hcE]

/-- **`h(G, e) = w(x₁y₁)·w(x₂y₂)·P_X(e)·P_Y`** for an edge `e ≠ x₁x₂` inside `X`, with
`P_X(e) = hcE G_X {x₁x₂, e}` the Hamilton paths of `G[X]` from `x₁` to `x₂` through `e`
(`proof.md` Part B, Step 2). -/
theorem hcW_eq_left {e : Sym2 V} (he : e ∈ X.sym2) (hne : e ≠ s(x₁, x₂)) :
    hcW w S e = w s(x₁, y₁) * w s(x₂, y₂) *
      (hcE (addEdge w x₁ x₂) X {s(x₁, x₂), e} * hcW (addEdge w y₁ y₂) (S \ X) s(y₁, y₂)) := by
  have := H.hcE_eq (E₁ := {e}) (E₂ := ∅) (singleton_subset_iff.2 he) (empty_subset _)
    (fun h => hne (mem_singleton.1 h).symm) (Finset.not_mem_empty _)
  rw [union_empty, LawfulSingleton.insert_empty_eq] at this
  rw [hcW_eq_hcE, this, hcW_eq_hcE]

/-- **Pinned at a cut edge**: `h(G, x₁y₁) = w(x₂y₂)·P_X·P_Y`. -/
theorem hcW_cut : hcW w S s(x₁, y₁) = w s(x₂, y₂) *
    (hcW (addEdge w x₁ x₂) X s(x₁, x₂) * hcW (addEdge w y₁ y₂) (S \ X) s(y₁, y₂)) := by
  have h1 := hcE_split1 (w := w) (S := S) ∅ {s(x₁, y₁)} (fun C hC _ =>
    singleton_subset_iff.2 (H.mem_cut hC).1)
  rw [sdiff_empty, prod_singleton, union_empty, ← hcTot_eq_hcE, H.hcTot_eq, ← hcW_eq_hcE,
    mul_assoc] at h1
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero H.hw₁) h1).symm

end Cut2Hyp

end Eppstein
