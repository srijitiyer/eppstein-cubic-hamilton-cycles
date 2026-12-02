import EppsteinSwap

/-!
# Step 1 of Theorem M: the digon reductions at every pinned edge

Let `u, v` be adjacent vertices whose only neighbours are each other, `x` (of `u`) and `y` (of `v`),
with `u, v, x, y` distinct; in a cubic multigraph `uv` is then a digon. Every Hamilton cycle runs
`x u v y` (forced edges), and contracting that path to a new edge `xy` gives exact identities
(`DigonPath.hcE_eq`), valid whether or not `x ∼ y`:

* `hcE G E = w(ux)·w(uv)·w(vy)·hcE (G - u - v + xy) (E + xy)` for pinned pairs away from `u, v`;
* `h(G, e) ≤ w(ux)·w(uv)·w(vy)·h(G', e)` for an edge `e` away from `u, v` (`hcW_le_outside`), and
  `h(G, uv) = w(ux)·w(vy)·h(G', xy)`, `h(G, ux) = w(uv)·w(vy)·h(G', xy)`,
  `h(G, vy) = w(ux)·w(uv)·h(G', xy)` (the edges at the digon);
* `h(G, xy) = 0` when `xy` is an edge (`hcW_xy`): `x u v y x` would close a 4-cycle.

**The adjacent case `x ∼ y`** (`DigonAdj`, `proof.md` Part B, Step 1): if moreover the third
neighbours `x₂` of `x` and `y₂` of `y` are distinct, every Hamilton cycle runs `x₂ x u v y y₂`, and
`hcE G E = w(xx₂)·w(ux)·w(uv)·w(vy)·w(yy₂)·hcE (G - {x,u,v,y} + x₂y₂) (E + x₂y₂)`
(`DigonAdj.hcE_eq`), so `N` drops by at least 4.

`hcE_insert_le`: pinning one more pair of positive weight does not increase a count.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- **Monotonicity**: pinning one more pair (of positive weight) does not increase the count. -/
theorem hcE_insert_le {E : Finset (Sym2 V)} {f : Sym2 V} (hf : f ∉ E) (hw : 1 ≤ w f) :
    hcE w S (insert f E) ≤ hcE w S E := by
  rw [hcE, hcE]
  calc ∑ C ∈ (hcSet w S).filter (insert f E ⊆ ·), ∏ p ∈ C \ insert f E, w p
      ≤ ∑ C ∈ (hcSet w S).filter (insert f E ⊆ ·), ∏ p ∈ C \ E, w p := by
        refine sum_le_sum fun C hC => ?_
        have hfC : f ∈ C := (mem_filter.1 hC).2 (mem_insert_self _ _)
        have hset : C \ E = insert f (C \ insert f E) := by
          ext p
          simp only [mem_sdiff, mem_insert, not_or]
          constructor
          · rintro ⟨hp, hpE⟩
            by_cases e : p = f
            · exact Or.inl e
            · exact Or.inr ⟨hp, e, hpE⟩
          · rintro (rfl | ⟨hp, -, hpE⟩)
            · exact ⟨hfC, hf⟩
            · exact ⟨hp, hpE⟩
        rw [hset, prod_insert (fun h => (mem_sdiff.1 h).2 (mem_insert_self _ _))]
        exact Nat.le_mul_of_pos_left _ hw
    _ ≤ ∑ C ∈ (hcSet w S).filter (E ⊆ ·), ∏ p ∈ C \ E, w p := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro C hC
        obtain ⟨h1, h2⟩ := mem_filter.1 hC
        exact mem_filter.2 ⟨h1, (subset_insert _ _).trans h2⟩

theorem prod_three {a b c : Sym2 V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∏ p ∈ ({a, b, c} : Finset (Sym2 V)), w p = w a * w b * w c := by
  rw [prod_insert (by simp [hab, hac]), prod_pair hbc, mul_assoc]

/-! ### The digon path `x u v y` -/

/-- `u, v` have exactly the neighbours `{v, x}` and `{u, y}`. -/
structure DigonPath (w : Sym2 V → ℕ) (S : Finset V) (u v x y : V) : Prop where
  hu : u ∈ S
  hv : v ∈ S
  nu : nbrs w S u = {v, x}
  nv : nbrs w S v = {u, y}
  nodup : [u, v, x, y].Nodup

namespace DigonPath

variable {u v x y : V} (H : DigonPath w S u v x y)
include H

theorem dist : u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y := by
  have := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil,
    and_true] at this
  tauto

theorem hx : x ∈ S := (mem_nbrs.1 (by rw [H.nu]; simp : x ∈ nbrs w S u)).2.1
theorem hy : y ∈ S := (mem_nbrs.1 (by rw [H.nv]; simp : y ∈ nbrs w S v)).2.1

/-- Every Hamilton cycle runs `x u v y`. -/
theorem forced {C : Finset (Sym2 V)} (hC : IsHC w S C) :
    {s(u, x), s(u, v), s(v, y)} ⊆ C := by
  obtain ⟨h1, h2⟩ := hC.forced H.hu H.nu
  obtain ⟨h3, h4⟩ := hC.forced H.hv H.nv
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  exacts [h2, h1, h4]

theorem path : IsPathOf {s(u, x), s(u, v), s(v, y)} x y {u, v} := by
  obtain ⟨huv, hux, huy, hvx, hvy, hxy⟩ := H.dist
  refine isPathOf_of_pathE (l := [u, v]) ?_ (by simp) ?_
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := x)]
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, List.nodup_nil, not_or]
    exact ⟨⟨Ne.symm hux, Ne.symm hvx, hxy, not_false⟩, ⟨huv, huy, not_false⟩, ⟨hvy, not_false⟩,
      not_false, trivial⟩

theorem union : (S.erase u).erase v ∪ {u, v} = S := by
  ext t
  simp only [mem_union, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro (⟨-, -, h⟩ | rfl | rfl)
    exacts [h, H.hu, H.hv]
  · intro ht
    by_cases h1 : t = u; · exact Or.inr (Or.inl h1)
    by_cases h2 : t = v; · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨h2, h1, ht⟩

theorem disj : Disjoint ((S.erase u).erase v) {u, v} := by
  rw [disjoint_left]
  intro t ht ht'
  simp only [mem_erase, mem_insert, mem_singleton] at ht ht'
  rcases ht' with rfl | rfl
  exacts [ht.2.1 rfl, ht.1 rfl]

theorem edges_P : ∀ p ∈ ({s(u, x), s(u, v), s(v, y)} : Finset (Sym2 V)),
    p ∈ edges w ((S.erase u).erase v ∪ {u, v}) := by
  rw [H.union]
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact mem_edges_of_nbrs H.hu (by rw [H.nu]; simp)
  · exact mem_edges_of_nbrs H.hu (by rw [H.nu]; simp)
  · exact mem_edges_of_nbrs H.hv (by rw [H.nv]; simp)

/-- **The digon identity**: for pinned pairs `E` away from `u, v` (and `xy ∉ E`), and a vertex
`t` outside `{u, v, x, y}`,
`hcE G E = w(ux)·w(uv)·w(vy)·hcE (G - u - v + xy) (E + xy)`. -/
theorem hcE_eq {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) (htx : t ≠ x) (hty : t ≠ y)
    {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, u ∉ p ∧ v ∉ p) (hxyE : s(x, y) ∉ E) :
    hcE w S E = w s(u, x) * w s(u, v) * w s(v, y) *
      hcE (addEdge w x y) ((S.erase u).erase v) (insert s(x, y) E) := by
  obtain ⟨huv, hux, huy, hvx, hvy, hxy⟩ := H.dist
  have hdisj : Disjoint E {s(u, x), s(u, v), s(v, y)} := by
    rw [disjoint_left]
    intro p hpE hpP
    simp only [mem_insert, mem_singleton] at hpP
    rcases hpP with rfl | rfl | rfl
    · exact (hE _ hpE).1 (Sym2.mem_mk_left _ _)
    · exact (hE _ hpE).1 (Sym2.mem_mk_left _ _)
    · exact (hE _ hpE).2 (Sym2.mem_mk_left _ _)
  have h12 : s(u, x) ≠ s(u, v) := fun e => hvx (Sym2.congr_right.1 e).symm
  have h13 : s(u, x) ≠ s(v, y) := fun e => by
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [huv h, huy h]
  have h23 : s(u, v) ≠ s(v, y) := fun e => by
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [huv h, huy h]
  rw [hcE_split1 E _ (fun C hC _ => H.forced hC), sdiff_eq_self_of_disjoint hdisj.symm,
    prod_three h12 h13 h23]
  have := hcE_contract H.path (insert_nonempty _ _) H.disj
    (mem_erase.2 ⟨Ne.symm hvx, mem_erase.2 ⟨Ne.symm hux, H.hx⟩⟩)
    (mem_erase.2 ⟨Ne.symm hvy, mem_erase.2 ⟨Ne.symm huy, H.hy⟩⟩)
    (mem_erase.2 ⟨htv, mem_erase.2 ⟨htu, ht⟩⟩) htx hty H.edges_P hdisj hxyE
  rw [H.union, ← insert_eq] at this
  rw [this]

/-- **The digon reduction pinned at an edge away from the digon**:
`h(G, e) ≤ w(ux)·w(uv)·w(vy)·h(G - u - v + xy, e)`. -/
theorem hcW_le_outside {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) (htx : t ≠ x)
    (hty : t ≠ y) {e : Sym2 V} (heu : u ∉ e) (hev : v ∉ e) (hexy : e ≠ s(x, y)) :
    hcW w S e ≤ w s(u, x) * w s(u, v) * w s(v, y) *
      hcW (addEdge w x y) ((S.erase u).erase v) e := by
  rw [hcW_eq_hcE, hcW_eq_hcE, H.hcE_eq ht htu htv htx hty (fun p hp => by
    rw [mem_singleton] at hp; subst hp; exact ⟨heu, hev⟩) (fun h => hexy (mem_singleton.1 h).symm)]
  exact Nat.mul_le_mul_left _ (hcE_insert_le (fun h => hexy (mem_singleton.1 h).symm)
    (by rw [addEdge_self]; omega))

/-- Pinned at a pair of the forced path `x u v y`: the weight of that pair drops out. -/
theorem hcW_path {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) (htx : t ≠ x) (hty : t ≠ y)
    {e : Sym2 V} (he : e ∈ ({s(u, x), s(u, v), s(v, y)} : Finset (Sym2 V))) :
    hcW w S e * w e = w s(u, x) * w s(u, v) * w s(v, y) *
      hcW (addEdge w x y) ((S.erase u).erase v) s(x, y) := by
  have h1 := H.hcE_eq ht htu htv htx hty (E := ∅) (fun p hp => absurd hp (Finset.not_mem_empty p))
    (Finset.not_mem_empty _)
  rw [LawfulSingleton.insert_empty_eq, ← hcW_eq_hcE, ← hcTot_eq_hcE] at h1
  rw [← h1, hcW_eq_hcE, hcTot_eq_hcE, hcE_split1 ∅ {e} (fun C hC _ =>
    singleton_subset_iff.2 (H.forced hC he)), sdiff_empty, prod_singleton, union_empty, mul_comm]

/-- **`h(G, xy) = 0`**: a Hamilton cycle through `xy` would close the 4-cycle `x u v y`. -/
theorem hcW_xy {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) (htx : t ≠ x) (hty : t ≠ y) :
    hcW w S s(x, y) = 0 := by
  obtain ⟨huv, hux, huy, hvx, hvy, hxy⟩ := H.dist
  rw [hcW_eq_hcE]
  refine hcE_eq_zero fun C hC hE => ?_
  refine hC.not_closed_path H.path (H.forced hC) (hE (mem_singleton_self _)) ?_ ht htx hty ?_
  · simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨-, h⟩
      exacts [hux h.symm, huy h.symm]
    · rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hux h.symm, hvx h.symm]
    · rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hvx h.symm, hxy h]
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨htu, htv⟩

end DigonPath

/-! ### The adjacent case `x ∼ y` -/

/-- Step 1 with `x ∼ y`: the digon `uv`, the edge `xy`, and the third neighbours `x₂` of `x` and
`y₂` of `y`, all six vertices distinct. -/
structure DigonAdj (w : Sym2 V → ℕ) (S : Finset V) (u v x y x₂ y₂ : V) : Prop where
  hu : u ∈ S
  hv : v ∈ S
  nu : nbrs w S u = {v, x}
  nv : nbrs w S v = {u, y}
  nx : nbrs w S x = {u, y, x₂}
  ny : nbrs w S y = {v, x, y₂}
  nodup : [u, v, x, y, x₂, y₂].Nodup

/-- `S` without the four vertices `x, u, v, y`. -/
def adjS (S : Finset V) (x u v y : V) : Finset V := (((S.erase x).erase u).erase v).erase y

theorem mem_adjS {S : Finset V} {x u v y t : V} :
    t ∈ adjS S x u v y ↔ t ∈ S ∧ t ≠ x ∧ t ≠ u ∧ t ≠ v ∧ t ≠ y := by
  simp only [adjS, mem_erase]; tauto

namespace DigonAdj

variable {u v x y x₂ y₂ : V} (H : DigonAdj w S u v x y x₂ y₂)
include H

theorem dist : u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ u ≠ x₂ ∧ u ≠ y₂ ∧ v ≠ x ∧ v ≠ y ∧ v ≠ x₂ ∧ v ≠ y₂ ∧
    x ≠ y ∧ x ≠ x₂ ∧ x ≠ y₂ ∧ y ≠ x₂ ∧ y ≠ y₂ ∧ x₂ ≠ y₂ := by
  have := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil,
    and_true] at this
  tauto

theorem toPath : DigonPath w S u v x y := by
  obtain ⟨huv, hux, huy, -, -, hvx, hvy, -, -, hxy, -, -, -, -, -⟩ := H.dist
  exact ⟨H.hu, H.hv, H.nu, H.nv, by nodup_tac⟩

theorem hx : x ∈ S := H.toPath.hx
theorem hy : y ∈ S := H.toPath.hy
theorem hx₂ : x₂ ∈ S := (mem_nbrs.1 (by rw [H.nx]; simp : x₂ ∈ nbrs w S x)).2.1
theorem hy₂ : y₂ ∈ S := (mem_nbrs.1 (by rw [H.ny]; simp : y₂ ∈ nbrs w S y)).2.1

/-- **Every Hamilton cycle runs `x₂ x u v y y₂`.** -/
theorem forced {C : Finset (Sym2 V)} (hC : IsHC w S C) :
    {s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} ⊆ C := by
  obtain ⟨huv, hux, huy, hux₂, huy₂, hvx, hvy, hvx₂, hvy₂, hxy, hxx₂, hxy₂, hyx₂, hyy₂,
    hx₂y₂⟩ := H.dist
  have hP := H.toPath.forced hC
  have hux' : s(u, x) ∈ C := hP (by simp)
  have huv' : s(u, v) ∈ C := hP (by simp)
  have hvy' : s(v, y) ∈ C := hP (by simp)
  have hxyC : s(x, y) ∉ C := by
    intro h
    refine hC.not_closed_path H.toPath.path hP h ?_ H.hx₂ (Ne.symm hxx₂) (Ne.symm hyx₂) ?_
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨-, h⟩
        exacts [hux h.symm, huy h.symm]
      · rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
        exacts [hux h.symm, hvx h.symm]
      · rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
        exacts [hvx h.symm, hxy h]
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hux₂, Ne.symm hvx₂⟩
  have tx := hC.two_of_three H.hx H.nx huy hux₂ hyx₂
  have ty := hC.two_of_three H.hy H.ny hvx hvy₂ hxy₂
  rw [Sym2.eq_swap (a := x) (b := u)] at tx
  rw [Sym2.eq_swap (a := y) (b := v), Sym2.eq_swap (a := y) (b := x)] at ty
  unfold Two3 at tx ty
  have hx2 : s(x, x₂) ∈ C := by tauto
  have hy2 : s(y, y₂) ∈ C := by tauto
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [hx2, hux', huv', hvy', hy2]

theorem path : IsPathOf {s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} x₂ y₂ {x, u, v, y} := by
  obtain ⟨huv, hux, huy, hux₂, huy₂, hvx, hvy, hvx₂, hvy₂, hxy, hxx₂, hxy₂, hyx₂, hyy₂,
    hx₂y₂⟩ := H.dist
  refine isPathOf_of_pathE (l := [x, u, v, y]) ?_ (by simp) (by nodup_tac)
  simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
    LawfulSingleton.insert_empty_eq]
  rw [Sym2.eq_swap (a := x₂), Sym2.eq_swap (a := x) (b := u)]

theorem union : adjS S x u v y ∪ {x, u, v, y} = S := by
  ext t
  simp only [mem_union, mem_adjS, mem_insert, mem_singleton]
  constructor
  · rintro (⟨h, -⟩ | rfl | rfl | rfl | rfl)
    exacts [h, H.hx, H.hu, H.hv, H.hy]
  · intro ht
    by_cases h1 : t = x; · exact Or.inr (Or.inl h1)
    by_cases h2 : t = u; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : t = v; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : t = y; · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    exact Or.inl ⟨ht, h1, h2, h3, h4⟩

theorem disj : Disjoint (adjS S x u v y) {x, u, v, y} := by
  rw [disjoint_left]
  intro t ht ht'
  rw [mem_adjS] at ht
  simp only [mem_insert, mem_singleton] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  exacts [ht.2.1 rfl, ht.2.2.1 rfl, ht.2.2.2.1 rfl, ht.2.2.2.2 rfl]

/-- **The adjacent-digon identity** (`proof.md` Part B, Step 1, `x ∼ y`): for pinned pairs away
from `x, u, v, y` (and `x₂y₂ ∉ E`), and a vertex `t` outside the six named ones,
`hcE G E = (∏_{x₂ x u v y y₂} w) · hcE (G - {x,u,v,y} + x₂y₂) (E + x₂y₂)`. -/
theorem hcE_eq {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) (htx : t ≠ x) (hty : t ≠ y)
    (htx₂ : t ≠ x₂) (hty₂ : t ≠ y₂) {E : Finset (Sym2 V)}
    (hE : ∀ p ∈ E, x ∉ p ∧ u ∉ p ∧ v ∉ p ∧ y ∉ p) (hE₂ : s(x₂, y₂) ∉ E) :
    hcE w S E = (∏ p ∈ ({s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} : Finset (Sym2 V)), w p) *
      hcE (addEdge w x₂ y₂) (adjS S x u v y) (insert s(x₂, y₂) E) := by
  obtain ⟨huv, hux, huy, hux₂, huy₂, hvx, hvy, hvx₂, hvy₂, hxy, hxx₂, hxy₂, hyx₂, hyy₂,
    hx₂y₂⟩ := H.dist
  have hdisj : Disjoint E {s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} := by
    rw [disjoint_left]
    intro p hpE hpP
    obtain ⟨h1, h2, h3, h4⟩ := hE p hpE
    simp only [mem_insert, mem_singleton] at hpP
    rcases hpP with rfl | rfl | rfl | rfl | rfl
    · exact h1 (Sym2.mem_mk_left _ _)
    · exact h2 (Sym2.mem_mk_left _ _)
    · exact h2 (Sym2.mem_mk_left _ _)
    · exact h3 (Sym2.mem_mk_left _ _)
    · exact h4 (Sym2.mem_mk_left _ _)
  rw [hcE_split1 E _ (fun C hC _ => H.forced hC), sdiff_eq_self_of_disjoint hdisj.symm]
  have hPe : ∀ p ∈ ({s(x, x₂), s(u, x), s(u, v), s(v, y), s(y, y₂)} : Finset (Sym2 V)),
      p ∈ edges w (adjS S x u v y ∪ {x, u, v, y}) := by
    rw [H.union]
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact mem_edges_of_nbrs H.hx (by rw [H.nx]; simp)
    · exact mem_edges_of_nbrs H.hu (by rw [H.nu]; simp)
    · exact mem_edges_of_nbrs H.hu (by rw [H.nu]; simp)
    · exact mem_edges_of_nbrs H.hv (by rw [H.nv]; simp)
    · exact mem_edges_of_nbrs H.hy (by rw [H.ny]; simp)
  have := hcE_contract H.path (insert_nonempty _ _) H.disj
    (mem_adjS.2 ⟨H.hx₂, Ne.symm hxx₂, Ne.symm hux₂, Ne.symm hvx₂, Ne.symm hyx₂⟩)
    (mem_adjS.2 ⟨H.hy₂, Ne.symm hxy₂, Ne.symm huy₂, Ne.symm hvy₂, Ne.symm hyy₂⟩)
    (mem_adjS.2 ⟨ht, htx, htu, htv, hty⟩) htx₂ hty₂ hPe hdisj hE₂
  rw [H.union, ← insert_eq] at this
  rw [this]

/-- `h(G, xy) = 0` in the adjacent case. -/
theorem hcW_xy {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) (htx : t ≠ x) (hty : t ≠ y) :
    hcW w S s(x, y) = 0 :=
  H.toPath.hcW_xy ht htu htv htx hty

end DigonAdj

end Eppstein
