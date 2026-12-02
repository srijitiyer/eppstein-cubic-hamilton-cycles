import EppsteinSwap

/-!
# The triangle reduction (Step 3 of Theorem M, exact)

Let `T = abc` be a triangle of `(w, S)` with outer neighbours `a₁, b₁, c₁` (the six vertices
distinct, all edges near `T` single). The contraction `G/T` deletes `b, c` and joins `a` to `b₁` and
`c₁` (`triW w a b₁ c₁` on `(S - b) - c`); `a` plays the contracted vertex.

A Hamilton cycle of `G` uses exactly two legs and crosses `T` along the unique Hamilton path of `T`
between them, so it contains exactly one of the patterns
* `PA = b₁ b a c c₁` (leg `aa₁` unused), `PB = a₁ a b c c₁` (leg `bb₁` unused),
  `PC = a₁ a c b b₁` (leg `cc₁` unused);

and a Hamilton cycle of `G/T` contains exactly one of `b₁ a c₁`, `a₁ a c₁`, `a₁ a b₁`. Each pattern
of `G` is swapped for the corresponding one of `G/T` (`SwapHyp`), which gives (`proof.md` Part B,
Step 3; Part C, Step 3):

* `hcE_eq_outside`: `hcE G E = hcE (G/T) E` for pinned pairs `E` away from `T`; in particular
  `hcTot_eq` (`h(G) = h(G/T)`) and `hcW_eq_outside` (`h(G, e) = h(G/T, e)`);
* the pinned table: `h(G, aa₁) = h(G/T, aa₁)`, `h(G, bb₁) = h(G/T, ab₁)`, `h(G, cc₁) = h(G/T, ac₁)`,
  and for the triangle edges `h(G, ab) = h(G/T, ac₁)` (the image of the opposite leg `cc₁`),
  `h(G, bc) = h(G/T, aa₁)`, `h(G, ac) = h(G/T, ab₁)`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-! ### Two propositional facts -/

/-- The local logic of a triangle: the degree conditions at `a, b, c` and the absence of the closed
triangle leave exactly one of the three patterns. -/
theorem tri_logic {AB AC AA BC BB CC : Prop} (tA : Two3 AB AC AA) (tB : Two3 AB BC BB)
    (tC : Two3 AC BC CC) (hT : ¬ (AB ∧ BC ∧ AC)) :
    ((BB ∧ AB ∧ AC ∧ CC) ∧ ¬ (AA ∧ AB ∧ BC ∧ CC) ∧ ¬ (AA ∧ AC ∧ BC ∧ BB)) ∨
      (¬ (BB ∧ AB ∧ AC ∧ CC) ∧ (AA ∧ AB ∧ BC ∧ CC) ∧ ¬ (AA ∧ AC ∧ BC ∧ BB)) ∨
      (¬ (BB ∧ AB ∧ AC ∧ CC) ∧ ¬ (AA ∧ AB ∧ BC ∧ CC) ∧ (AA ∧ AC ∧ BC ∧ BB)) := by
  unfold Two3 at tA tB tC
  rcases tA with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  rcases tB with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
  rcases tC with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ <;>
  simp_all

/-- Two of three: exactly one pair of the three holds. -/
theorem three_logic {P Q R : Prop} (t : Two3 P Q R) :
    ((Q ∧ R) ∧ ¬ (P ∧ R) ∧ ¬ (P ∧ Q)) ∨ (¬ (Q ∧ R) ∧ (P ∧ R) ∧ ¬ (P ∧ Q)) ∨
      (¬ (Q ∧ R) ∧ ¬ (P ∧ R) ∧ (P ∧ Q)) := by
  unfold Two3 at t
  rcases t with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp_all

/-- The data of Step 3: a triangle `abc` with distinct outer neighbours `a₁, b₁, c₁`, all edges at
`a, b, c` single. -/
structure TriHyp (w : Sym2 V → ℕ) (S : Finset V) (a b c a₁ b₁ c₁ : V) : Prop where
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  ha₁ : a₁ ∈ S
  hb₁ : b₁ ∈ S
  hc₁ : c₁ ∈ S
  nd : [a, b, c, a₁, b₁, c₁].Nodup
  na : nbrs w S a = {b, c, a₁}
  nb : nbrs w S b = {a, c, b₁}
  nc : nbrs w S c = {a, b, c₁}
  wab : w s(a, b) = 1
  wbc : w s(b, c) = 1
  wac : w s(a, c) = 1
  waa : w s(a, a₁) = 1
  wbb : w s(b, b₁) = 1
  wcc : w s(c, c₁) = 1

/-- The multiplicities of `G/T`: `a` joined to `b₁` and `c₁`. -/
def triW (w : Sym2 V → ℕ) (a b₁ c₁ : V) : Sym2 V → ℕ := addEdge (addEdge w a b₁) a c₁

/-- The outside of a vertex triple: everything but `a, b, c`. -/
def triO (S : Finset V) (a b c : V) : Finset V := ((S.erase a).erase b).erase c

theorem mem_triO {S : Finset V} {a b c z : V} :
    z ∈ triO S a b c ↔ z ∈ S ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  simp only [triO, mem_erase]
  tauto

namespace TriHyp

variable {a b c a₁ b₁ c₁ : V} (H : TriHyp w S a b c a₁ b₁ c₁)
include H

theorem dist : a ≠ b ∧ a ≠ c ∧ a ≠ a₁ ∧ a ≠ b₁ ∧ a ≠ c₁ ∧ b ≠ c ∧ b ≠ a₁ ∧ b ≠ b₁ ∧ b ≠ c₁ ∧
    c ≠ a₁ ∧ c ≠ b₁ ∧ c ≠ c₁ ∧ a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁ := by
  have := H.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil,
    and_true] at this
  tauto

/-- `G` has no edge from `a` to `b₁` or `c₁`. -/
theorem w_ab₁ : w s(a, b₁) = 0 := by
  obtain ⟨-, -, -, hab₁, -, -, -, hbb₁, -, -, hcb₁, -, ha₁b₁, -, -⟩ := H.dist
  by_contra hne
  have : b₁ ∈ nbrs w S a := mem_nbrs.2 ⟨Ne.symm hab₁, H.hb₁, hne⟩
  rw [H.na] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl
  · exact hbb₁ rfl
  · exact hcb₁ rfl
  · exact ha₁b₁ rfl

theorem w_ac₁ : w s(a, c₁) = 0 := by
  obtain ⟨-, -, -, -, hac₁, -, -, -, hbc₁, -, -, hcc₁, -, ha₁c₁, -⟩ := H.dist
  by_contra hne
  have : c₁ ∈ nbrs w S a := mem_nbrs.2 ⟨Ne.symm hac₁, H.hc₁, hne⟩
  rw [H.na] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl
  · exact hbc₁ rfl
  · exact hcc₁ rfl
  · exact ha₁c₁ rfl

/-! ### The vertex sets -/

theorem O_union : triO S a b c ∪ {a, b, c} = S := by
  ext z
  simp only [mem_union, mem_triO, mem_insert, mem_singleton]
  constructor
  · rintro (⟨h, -⟩ | rfl | rfl | rfl)
    · exact h
    · exact H.ha
    · exact H.hb
    · exact H.hc
  · intro hz
    by_cases h1 : z = a
    · exact Or.inr (Or.inl h1)
    by_cases h2 : z = b
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : z = c
    · exact Or.inr (Or.inr (Or.inr h3))
    exact Or.inl ⟨hz, h1, h2, h3⟩

theorem O_union' : triO S a b c ∪ {a} = (S.erase b).erase c := by
  obtain ⟨hab, hac, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H.dist
  ext z
  simp only [mem_union, mem_triO, mem_singleton, mem_erase]
  constructor
  · rintro (⟨h, -, h2, h3⟩ | rfl)
    · exact ⟨h3, h2, h⟩
    · exact ⟨hac, hab, H.ha⟩
  · rintro ⟨h3, h2, h⟩
    by_cases h1 : z = a
    · exact Or.inr h1
    · exact Or.inl ⟨h, h1, h2, h3⟩

theorem disj_O : Disjoint (triO S a b c) {a, b, c} := by
  rw [disjoint_left]
  intro z hz hz'
  rw [mem_triO] at hz
  simp only [mem_insert, mem_singleton] at hz'
  rcases hz' with rfl | rfl | rfl
  · exact hz.2.1 rfl
  · exact hz.2.2.1 rfl
  · exact hz.2.2.2 rfl

theorem disj_O' : Disjoint (triO S a b c) {a} := by
  rw [disjoint_left]
  intro z hz hz'
  rw [mem_singleton] at hz'
  exact (mem_triO.1 hz).2.1 hz'

theorem a₁_O : a₁ ∈ triO S a b c := by
  obtain ⟨-, -, haa₁, -, -, -, hba₁, -, -, hca₁, -, -, -, -, -⟩ := H.dist
  exact mem_triO.2 ⟨H.ha₁, Ne.symm haa₁, Ne.symm hba₁, Ne.symm hca₁⟩

theorem b₁_O : b₁ ∈ triO S a b c := by
  obtain ⟨-, -, -, hab₁, -, -, -, hbb₁, -, -, hcb₁, -, -, -, -⟩ := H.dist
  exact mem_triO.2 ⟨H.hb₁, Ne.symm hab₁, Ne.symm hbb₁, Ne.symm hcb₁⟩

theorem c₁_O : c₁ ∈ triO S a b c := by
  obtain ⟨-, -, -, -, hac₁, -, -, -, hbc₁, -, -, hcc₁, -, -, -⟩ := H.dist
  exact mem_triO.2 ⟨H.hc₁, Ne.symm hac₁, Ne.symm hbc₁, Ne.symm hcc₁⟩

/-! ### The edges at `a` in `G/T` -/

theorem edges_T {t : V} (ht : s(a, t) ∈ edges (triW w a b₁ c₁) ((S.erase b).erase c)) :
    t = a₁ ∨ t = b₁ ∨ t = c₁ := by
  obtain ⟨hab, hac, -, hab₁, hac₁, -, -, -, -, -, -, -, -, -, -⟩ := H.dist
  rw [mem_edges_erase, mem_edges_erase] at ht
  obtain ⟨⟨ht, hb⟩, hc⟩ := ht
  have hb₁S : b₁ ∈ S := H.hb₁
  have hc₁S : c₁ ∈ S := H.hc₁
  rw [triW, mem_edges_addEdge hac₁ H.ha hc₁S, mem_edges_addEdge hab₁ H.ha hb₁S] at ht
  rcases ht with (ht | ht) | ht
  · obtain ⟨-, htS, hw, hat⟩ := mk_mem_edges.1 ht
    have : t ∈ nbrs w S a := mem_nbrs.2 ⟨Ne.symm hat, htS, hw⟩
    rw [H.na] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact absurd (Sym2.mem_mk_right _ _) hb
    · exact absurd (Sym2.mem_mk_right _ _) hc
    · exact Or.inl rfl
  · exact Or.inr (Or.inl (Sym2.congr_right.1 ht))
  · exact Or.inr (Or.inr (Sym2.congr_right.1 ht))

/-! ### The three patterns on each side -/

theorem PA_path : IsPathOf {s(b, b₁), s(a, b), s(a, c), s(c, c₁)} b₁ c₁ {a, b, c} := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  refine isPathOf_of_pathE (l := [b, a, c]) ?_ ?_ ?_
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil, LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := b₁), Sym2.eq_swap (a := b) (b := a)]
  · ext z; simp only [List.toFinset_cons, List.toFinset_nil, LawfulSingleton.insert_empty_eq, mem_insert,
      mem_singleton]; tauto
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, List.nodup_nil, not_or]
    exact ⟨⟨Ne.symm hbb₁, Ne.symm hab₁, Ne.symm hcb₁, hb₁c₁, not_false⟩,
      ⟨Ne.symm hab, hbc, hbc₁, not_false⟩, ⟨hac, hac₁, not_false⟩, ⟨hcc₁, not_false⟩,
      not_false, trivial⟩

theorem PB_path : IsPathOf {s(a, a₁), s(a, b), s(b, c), s(c, c₁)} a₁ c₁ {a, b, c} := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  refine isPathOf_of_pathE (l := [a, b, c]) ?_ ?_ ?_
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil, LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := a₁)]
  · ext z; simp only [List.toFinset_cons, List.toFinset_nil, LawfulSingleton.insert_empty_eq, mem_insert,
      mem_singleton]
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, List.nodup_nil, not_or]
    exact ⟨⟨Ne.symm haa₁, Ne.symm hba₁, Ne.symm hca₁, ha₁c₁, not_false⟩,
      ⟨hab, hac, hac₁, not_false⟩, ⟨hbc, hbc₁, not_false⟩, ⟨hcc₁, not_false⟩, not_false, trivial⟩

theorem PC_path : IsPathOf {s(a, a₁), s(a, c), s(b, c), s(b, b₁)} a₁ b₁ {a, b, c} := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  refine isPathOf_of_pathE (l := [a, c, b]) ?_ ?_ ?_
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil, LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := a₁), Sym2.eq_swap (a := c) (b := b)]
  · ext z; simp only [List.toFinset_cons, List.toFinset_nil, LawfulSingleton.insert_empty_eq, mem_insert,
      mem_singleton]; tauto
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, List.nodup_nil, not_or]
    exact ⟨⟨Ne.symm haa₁, Ne.symm hca₁, Ne.symm hba₁, ha₁b₁, not_false⟩,
      ⟨hac, hab, hab₁, not_false⟩, ⟨Ne.symm hbc, hcb₁, not_false⟩, ⟨hbb₁, not_false⟩, not_false,
      trivial⟩

theorem path' {x y : V} (hx : x ≠ a) (hy : y ≠ a) (hxy : x ≠ y) :
    IsPathOf {s(a, x), s(a, y)} x y {a} := by
  refine isPathOf_of_pathE (l := [a]) ?_ ?_ ?_
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil, LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := x)]
  · simp
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, List.nodup_nil, not_or]
    exact ⟨⟨hx, hxy, not_false⟩, ⟨Ne.symm hy, not_false⟩, not_false, trivial⟩

/-- The pairs of `G/T` inside the outside are those of `G`. -/
theorem triW_out {p : Sym2 V} (hp : ∀ z ∈ p, z ∈ triO S a b c) : triW w a b₁ c₁ p = w p := by
  have ha : a ∉ p := fun h => (mem_triO.1 (hp a h)).2.1 rfl
  rw [triW, addEdge_ne (fun e => ha (by rw [e]; exact Sym2.mem_mk_left _ _)),
    addEdge_ne (fun e => ha (by rw [e]; exact Sym2.mem_mk_left _ _))]

theorem edge_G {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hw : w s(x, y) = 1) :
    s(x, y) ∈ edges w (triO S a b c ∪ {a, b, c}) := by
  rw [H.O_union]; exact mk_mem_edges.2 ⟨hx, hy, by omega, hxy⟩

theorem edge_T {t : V} (ht : t ∈ S) (htb : t ≠ b) (htc : t ≠ c) (hta : a ≠ t)
    (hw : triW w a b₁ c₁ s(a, t) ≠ 0) :
    s(a, t) ∈ edges (triW w a b₁ c₁) (triO S a b c ∪ {a}) := by
  obtain ⟨hab, hac, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H.dist
  rw [H.O_union']
  exact mk_mem_edges.2 ⟨mem_erase.2 ⟨hac, mem_erase.2 ⟨hab, H.ha⟩⟩,
    mem_erase.2 ⟨htc, mem_erase.2 ⟨htb, ht⟩⟩, hw, hta⟩

theorem triW_ab₁ : triW w a b₁ c₁ s(a, b₁) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hb₁c₁⟩ := H.dist
  rw [triW, addEdge_ne (fun e => hb₁c₁ (Sym2.congr_right.1 e)), addEdge_self, H.w_ab₁]

theorem triW_ac₁ : triW w a b₁ c₁ s(a, c₁) = 1 := by
  rw [triW, addEdge_self, addEdge_ne, H.w_ac₁]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hb₁c₁⟩ := H.dist
  exact fun e => hb₁c₁ (Sym2.congr_right.1 e).symm

theorem triW_aa₁ : triW w a b₁ c₁ s(a, a₁) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ha₁b₁, ha₁c₁, -⟩ := H.dist
  rw [triW, addEdge_ne (fun e => ha₁c₁ (Sym2.congr_right.1 e)),
    addEdge_ne (fun e => ha₁b₁ (Sym2.congr_right.1 e)), H.waa]

/-- The three swaps. -/
theorem swapA : SwapHyp w (triW w a b₁ c₁) (triO S a b c) {a, b, c} {a}
    {s(b, b₁), s(a, b), s(a, c), s(c, c₁)} {s(a, b₁), s(a, c₁)} b₁ c₁ := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  refine ⟨H.PA_path, H.path' (Ne.symm hab₁) (Ne.symm hac₁) hb₁c₁, H.disj_O, H.disj_O', H.b₁_O,
    H.c₁_O, ?_, ?_, fun p hp _ _ => H.triW_out hp⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact H.edge_G H.hb H.hb₁ hbb₁ H.wbb
    · exact H.edge_G H.ha H.hb hab H.wab
    · exact H.edge_G H.ha H.hc hac H.wac
    · exact H.edge_G H.hc H.hc₁ hcc₁ H.wcc
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact H.edge_T H.hb₁ (Ne.symm hbb₁) (Ne.symm hcb₁) hab₁ (by rw [H.triW_ab₁]; omega)
    · exact H.edge_T H.hc₁ (Ne.symm hbc₁) (Ne.symm hcc₁) hac₁ (by rw [H.triW_ac₁]; omega)

theorem swapB : SwapHyp w (triW w a b₁ c₁) (triO S a b c) {a, b, c} {a}
    {s(a, a₁), s(a, b), s(b, c), s(c, c₁)} {s(a, a₁), s(a, c₁)} a₁ c₁ := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  refine ⟨H.PB_path, H.path' (Ne.symm haa₁) (Ne.symm hac₁) ha₁c₁, H.disj_O, H.disj_O', H.a₁_O,
    H.c₁_O, ?_, ?_, fun p hp _ _ => H.triW_out hp⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact H.edge_G H.ha H.ha₁ haa₁ H.waa
    · exact H.edge_G H.ha H.hb hab H.wab
    · exact H.edge_G H.hb H.hc hbc H.wbc
    · exact H.edge_G H.hc H.hc₁ hcc₁ H.wcc
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact H.edge_T H.ha₁ (Ne.symm hba₁) (Ne.symm hca₁) haa₁ (by rw [H.triW_aa₁]; omega)
    · exact H.edge_T H.hc₁ (Ne.symm hbc₁) (Ne.symm hcc₁) hac₁ (by rw [H.triW_ac₁]; omega)

theorem swapC : SwapHyp w (triW w a b₁ c₁) (triO S a b c) {a, b, c} {a}
    {s(a, a₁), s(a, c), s(b, c), s(b, b₁)} {s(a, a₁), s(a, b₁)} a₁ b₁ := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  refine ⟨H.PC_path, H.path' (Ne.symm haa₁) (Ne.symm hab₁) ha₁b₁, H.disj_O, H.disj_O', H.a₁_O,
    H.b₁_O, ?_, ?_, fun p hp _ _ => H.triW_out hp⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact H.edge_G H.ha H.ha₁ haa₁ H.waa
    · exact H.edge_G H.ha H.hc hac H.wac
    · exact H.edge_G H.hb H.hc hbc H.wbc
    · exact H.edge_G H.hb H.hb₁ hbb₁ H.wbb
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact H.edge_T H.ha₁ (Ne.symm hba₁) (Ne.symm hca₁) haa₁ (by rw [H.triW_aa₁]; omega)
    · exact H.edge_T H.hb₁ (Ne.symm hbb₁) (Ne.symm hcb₁) hab₁ (by rw [H.triW_ab₁]; omega)

/-- The pattern counts agree: `hcE G (P ∪ E) = hcE (G/T) (P' ∪ E)`. -/
theorem swap_count {P P' : Finset (Sym2 V)} {x y : V}
    (Hs : SwapHyp w (triW w a b₁ c₁) (triO S a b c) {a, b, c} {a} P P' x y)
    {E : Finset (Sym2 V)} (hEP : Disjoint E P) (hEP' : Disjoint E P') :
    hcE w S (P ∪ E) = hcE (triW w a b₁ c₁) ((S.erase b).erase c) (P' ∪ E) := by
  have := Hs.hcE_eq (Hs.disj_of_nonempty (singleton_nonempty a))
    (Hs.symm.disj_of_nonempty (insert_nonempty _ _)) hEP hEP'
  rwa [H.O_union, H.O_union'] at this

/-! ### Exactly one pattern -/

theorem exactly_one_G {C : Finset (Sym2 V)} (hC : IsHC w S C) :
    ({s(b, b₁), s(a, b), s(a, c), s(c, c₁)} ⊆ C ∧ ¬ {s(a, a₁), s(a, b), s(b, c), s(c, c₁)} ⊆ C ∧
        ¬ {s(a, a₁), s(a, c), s(b, c), s(b, b₁)} ⊆ C) ∨
      (¬ {s(b, b₁), s(a, b), s(a, c), s(c, c₁)} ⊆ C ∧ {s(a, a₁), s(a, b), s(b, c), s(c, c₁)} ⊆ C ∧
        ¬ {s(a, a₁), s(a, c), s(b, c), s(b, b₁)} ⊆ C) ∨
      (¬ {s(b, b₁), s(a, b), s(a, c), s(c, c₁)} ⊆ C ∧
        ¬ {s(a, a₁), s(a, b), s(b, c), s(c, c₁)} ⊆ C ∧
        {s(a, a₁), s(a, c), s(b, c), s(b, b₁)} ⊆ C) := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  have tA := hC.two_of_three H.ha H.na hbc hba₁ hca₁
  have tB := hC.two_of_three H.hb H.nb hac hab₁ hcb₁
  have tC := hC.two_of_three H.hc H.nc hab hac₁ hbc₁
  rw [Sym2.eq_swap (a := b) (b := a)] at tB
  rw [Sym2.eq_swap (a := c) (b := a), Sym2.eq_swap (a := c) (b := b)] at tC
  -- the triangle is not closed
  have hT : ¬ (s(a, b) ∈ C ∧ s(b, c) ∈ C ∧ s(a, c) ∈ C) := by
    rintro ⟨h1, h2, h3⟩
    have hp : IsPathOf {s(a, b), s(b, c)} a c {b} := by
      refine isPathOf_of_pathE (l := [b]) ?_ (by simp) ?_
      · simp
      · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, List.nodup_nil, not_or]
        exact ⟨⟨hab, hac, not_false⟩, ⟨hbc, not_false⟩, not_false, trivial⟩
    refine hC.not_closed_path hp ?_ h3 ?_ H.ha₁ (Ne.symm haa₁) (Ne.symm hca₁) ?_
    · intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hbc (Sym2.congr_right.1 e).symm, fun e => hab (Sym2.congr_left.1 e)⟩
    · simp only [mem_singleton]; exact Ne.symm hba₁
  simp only [insert_subset_iff, singleton_subset_iff]
  exact tri_logic tA tB tC hT

theorem exactly_one_T {C : Finset (Sym2 V)}
    (hC : IsHC (triW w a b₁ c₁) ((S.erase b).erase c) C) :
    ({s(a, b₁), s(a, c₁)} ⊆ C ∧ ¬ {s(a, a₁), s(a, c₁)} ⊆ C ∧ ¬ {s(a, a₁), s(a, b₁)} ⊆ C) ∨
      (¬ {s(a, b₁), s(a, c₁)} ⊆ C ∧ {s(a, a₁), s(a, c₁)} ⊆ C ∧ ¬ {s(a, a₁), s(a, b₁)} ⊆ C) ∨
      (¬ {s(a, b₁), s(a, c₁)} ⊆ C ∧ ¬ {s(a, a₁), s(a, c₁)} ⊆ C ∧ {s(a, a₁), s(a, b₁)} ⊆ C) := by
  obtain ⟨hab, hac, -, -, -, -, -, -, -, -, -, -, ha₁b₁, ha₁c₁, hb₁c₁⟩ := H.dist
  have haS : a ∈ (S.erase b).erase c := mem_erase.2 ⟨hac, mem_erase.2 ⟨hab, H.ha⟩⟩
  have t := hC.two_of_three' haS (fun t ht => H.edges_T ht) ha₁b₁ ha₁c₁ hb₁c₁
  simp only [insert_subset_iff, singleton_subset_iff]
  exact three_logic t

/-! ### Unit weights -/

theorem unitA : ∀ p ∈ ({s(b, b₁), s(a, b), s(a, c), s(c, c₁)} : Finset (Sym2 V)), w p = 1 := by
  intro p hp; simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [H.wbb, H.wab, H.wac, H.wcc]

theorem unitB : ∀ p ∈ ({s(a, a₁), s(a, b), s(b, c), s(c, c₁)} : Finset (Sym2 V)), w p = 1 := by
  intro p hp; simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [H.waa, H.wab, H.wbc, H.wcc]

theorem unitC : ∀ p ∈ ({s(a, a₁), s(a, c), s(b, c), s(b, b₁)} : Finset (Sym2 V)), w p = 1 := by
  intro p hp; simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [H.waa, H.wac, H.wbc, H.wbb]

theorem unit' {x y : V} (hx : triW w a b₁ c₁ s(a, x) = 1) (hy : triW w a b₁ c₁ s(a, y) = 1) :
    ∀ p ∈ ({s(a, x), s(a, y)} : Finset (Sym2 V)), triW w a b₁ c₁ p = 1 := by
  intro p hp; simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  exacts [hx, hy]

/-! ### The counts -/

/-- The pattern counts `X_A, X_B, X_C` agree on both sides. -/
theorem countA : hcE w S {s(b, b₁), s(a, b), s(a, c), s(c, c₁)} =
    hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, b₁), s(a, c₁)} := by
  have := H.swap_count H.swapA (E := ∅) (disjoint_empty_left _) (disjoint_empty_left _)
  rwa [union_empty, union_empty] at this

theorem countB : hcE w S {s(a, a₁), s(a, b), s(b, c), s(c, c₁)} =
    hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, c₁)} := by
  have := H.swap_count H.swapB (E := ∅) (disjoint_empty_left _) (disjoint_empty_left _)
  rwa [union_empty, union_empty] at this

theorem countC : hcE w S {s(a, a₁), s(a, c), s(b, c), s(b, b₁)} =
    hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, b₁)} := by
  have := H.swap_count H.swapC (E := ∅) (disjoint_empty_left _) (disjoint_empty_left _)
  rwa [union_empty, union_empty] at this

theorem disj_avoid {E P : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p)
    (hP : ∀ q ∈ P, a ∈ q ∨ b ∈ q ∨ c ∈ q) : Disjoint E P := by
  rw [disjoint_left]
  intro p hpE hpP
  obtain ⟨h1, h2, h3⟩ := hE p hpE
  rcases hP p hpP with h | h | h
  exacts [h1 h, h2 h, h3 h]

/-- **Triangle contraction, pinned away from the triangle**: `hcE G E = hcE (G/T) E`. -/
theorem hcE_eq_outside {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p) :
    hcE w S E = hcE (triW w a b₁ c₁) ((S.erase b).erase c) E := by
  rw [hcE_split3_unit E _ _ _ (fun C hC _ => H.exactly_one_G hC) H.unitA H.unitB H.unitC,
    hcE_split3_unit E _ _ _ (fun C hC _ => H.exactly_one_T hC) (H.unit' H.triW_ab₁ H.triW_ac₁)
      (H.unit' H.triW_aa₁ H.triW_ac₁) (H.unit' H.triW_aa₁ H.triW_ab₁)]
  have hd : ∀ q ∈ ({s(a, b₁), s(a, c₁)} : Finset (Sym2 V)) ∪ {s(a, a₁)},
      a ∈ q ∨ b ∈ q ∨ c ∈ q := by
    intro q hq
    simp only [mem_union, mem_insert, mem_singleton] at hq
    rcases hq with (rfl | rfl) | rfl <;> exact Or.inl (Sym2.mem_mk_left _ _)
  have hdA : ∀ q ∈ ({s(b, b₁), s(a, b), s(a, c), s(c, c₁)} : Finset (Sym2 V)),
      a ∈ q ∨ b ∈ q ∨ c ∈ q := by
    intro q hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  have hdB : ∀ q ∈ ({s(a, a₁), s(a, b), s(b, c), s(c, c₁)} : Finset (Sym2 V)),
      a ∈ q ∨ b ∈ q ∨ c ∈ q := by
    intro q hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  have hdC : ∀ q ∈ ({s(a, a₁), s(a, c), s(b, c), s(b, b₁)} : Finset (Sym2 V)),
      a ∈ q ∨ b ∈ q ∨ c ∈ q := by
    intro q hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  have hd' : ∀ {x y : V}, ∀ q ∈ ({s(a, x), s(a, y)} : Finset (Sym2 V)),
      a ∈ q ∨ b ∈ q ∨ c ∈ q := by
    intro x y q hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> exact Or.inl (Sym2.mem_mk_left _ _)
  rw [H.swap_count H.swapA (H.disj_avoid hE hdA) (H.disj_avoid hE hd'),
    H.swap_count H.swapB (H.disj_avoid hE hdB) (H.disj_avoid hE hd'),
    H.swap_count H.swapC (H.disj_avoid hE hdC) (H.disj_avoid hE hd')]

/-- **`h(G) = h(G/T)`** (`proof.md` Part C, Step 3). -/
theorem hcTot_eq : hcTot w S = hcTot (triW w a b₁ c₁) ((S.erase b).erase c) := by
  rw [hcTot_eq_hcE, hcTot_eq_hcE, H.hcE_eq_outside (fun p hp => absurd hp (Finset.not_mem_empty p))]

/-- **`h(G, e) = h(G/T, e)` for an edge `e` away from the triangle.** -/
theorem hcW_eq_outside {e : Sym2 V} (ha : a ∉ e) (hb : b ∉ e) (hc : c ∉ e) :
    hcW w S e = hcW (triW w a b₁ c₁) ((S.erase b).erase c) e := by
  rw [hcW_eq_hcE, hcW_eq_hcE, H.hcE_eq_outside (fun p hp => by
    rw [mem_singleton] at hp; subst hp; exact ⟨ha, hb, hc⟩)]

/-! ### Pinned at the legs and at the triangle edges -/

theorem pinA {e : Sym2 V} (he : hcE w S ({s(b, b₁), s(a, b), s(a, c), s(c, c₁)} ∪ {e}) = 0)
    (h1 : e ∈ ({s(a, a₁), s(a, b), s(b, c), s(c, c₁)} : Finset (Sym2 V)))
    (h2 : e ∈ ({s(a, a₁), s(a, c), s(b, c), s(b, b₁)} : Finset (Sym2 V))) :
    hcW w S e = hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, c₁)} +
      hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, b₁)} := by
  rw [hcW_eq_hcE, hcE_pin_two _ _ _ (fun C hC => ex3_rot (H.exactly_one_G hC)) H.unitB H.unitC
    H.unitA h1 h2 he, H.countB, H.countC]

theorem pinB {e : Sym2 V} (he : hcE w S ({s(a, a₁), s(a, b), s(b, c), s(c, c₁)} ∪ {e}) = 0)
    (h1 : e ∈ ({s(b, b₁), s(a, b), s(a, c), s(c, c₁)} : Finset (Sym2 V)))
    (h2 : e ∈ ({s(a, a₁), s(a, c), s(b, c), s(b, b₁)} : Finset (Sym2 V))) :
    hcW w S e = hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, b₁), s(a, c₁)} +
      hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, b₁)} := by
  rw [hcW_eq_hcE, hcE_pin_two _ _ _ (fun C hC => ex3_swap (H.exactly_one_G hC)) H.unitA H.unitC
    H.unitB h1 h2 he, H.countA, H.countC]

theorem pinC {e : Sym2 V} (he : hcE w S ({s(a, a₁), s(a, c), s(b, c), s(b, b₁)} ∪ {e}) = 0)
    (h1 : e ∈ ({s(b, b₁), s(a, b), s(a, c), s(c, c₁)} : Finset (Sym2 V)))
    (h2 : e ∈ ({s(a, a₁), s(a, b), s(b, c), s(c, c₁)} : Finset (Sym2 V))) :
    hcW w S e = hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, b₁), s(a, c₁)} +
      hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, c₁)} := by
  rw [hcW_eq_hcE, hcE_pin_two _ _ _ (fun C hC => H.exactly_one_G hC) H.unitA H.unitB
    H.unitC h1 h2 he, H.countA, H.countB]

theorem pinA' : hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, a₁) =
    hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, c₁)} +
      hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, b₁)} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ha₁b₁, ha₁c₁, hb₁c₁⟩ := H.dist
  rw [hcW_eq_hcE, hcE_pin_two _ _ _ (fun C hC => ex3_rot (H.exactly_one_T hC))
    (H.unit' H.triW_aa₁ H.triW_ac₁) (H.unit' H.triW_aa₁ H.triW_ab₁)
    (H.unit' H.triW_ab₁ H.triW_ac₁) (by simp) (by simp)
    (hcE_eq_zero_of_three (v := a) hb₁c₁ (Ne.symm ha₁b₁) (Ne.symm ha₁c₁) (by simp) (by simp)
      (by simp))]

theorem pinB' : hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, b₁) =
    hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, b₁), s(a, c₁)} +
      hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, b₁)} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ha₁b₁, ha₁c₁, hb₁c₁⟩ := H.dist
  rw [hcW_eq_hcE, hcE_pin_two _ _ _ (fun C hC => ex3_swap (H.exactly_one_T hC))
    (H.unit' H.triW_ab₁ H.triW_ac₁) (H.unit' H.triW_aa₁ H.triW_ab₁)
    (H.unit' H.triW_aa₁ H.triW_ac₁) (by simp) (by simp)
    (hcE_eq_zero_of_three (v := a) ha₁c₁ ha₁b₁ (Ne.symm hb₁c₁) (by simp) (by simp) (by simp))]

theorem pinC' : hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, c₁) =
    hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, b₁), s(a, c₁)} +
      hcE (triW w a b₁ c₁) ((S.erase b).erase c) {s(a, a₁), s(a, c₁)} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ha₁b₁, ha₁c₁, hb₁c₁⟩ := H.dist
  rw [hcW_eq_hcE, hcE_pin_two _ _ _ (fun C hC => H.exactly_one_T hC)
    (H.unit' H.triW_ab₁ H.triW_ac₁) (H.unit' H.triW_aa₁ H.triW_ac₁)
    (H.unit' H.triW_aa₁ H.triW_ab₁) (by simp) (by simp)
    (hcE_eq_zero_of_three (v := a) ha₁b₁ ha₁c₁ hb₁c₁ (by simp) (by simp) (by simp))]

/-- `h(G, aa₁) = h(G/T, aa₁)`. -/
theorem hcW_aa₁ : hcW w S s(a, a₁) = hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, a₁) := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  rw [H.pinA (hcE_eq_zero_of_three (v := a) hbc hba₁ hca₁ (by simp) (by simp) (by simp))
    (by simp) (by simp), H.pinA']

/-- `h(G, bb₁) = h(G/T, ab₁)`. -/
theorem hcW_bb₁ : hcW w S s(b, b₁) = hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, b₁) := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  rw [H.pinB (hcE_eq_zero_of_three (v := b) hac hab₁ hcb₁
      (by rw [Sym2.eq_swap]; simp) (by simp) (by simp)) (by simp) (by simp), H.pinB']

/-- `h(G, cc₁) = h(G/T, ac₁)`. -/
theorem hcW_cc₁ : hcW w S s(c, c₁) = hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, c₁) := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  rw [H.pinC (hcE_eq_zero_of_three (v := c) hab hac₁ hbc₁
      (by rw [Sym2.eq_swap]; simp) (by rw [Sym2.eq_swap]; simp) (by simp)) (by simp) (by simp),
    H.pinC']

/-- `h(G, ab) = h(G/T, ac₁)`: a triangle edge maps to the image of the opposite leg. -/
theorem hcW_ab : hcW w S s(a, b) = hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, c₁) := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  rw [H.pinC (hcE_eq_zero_of_three (v := a) (a := a₁) (b := c) (c := b) (Ne.symm hca₁)
      (Ne.symm hba₁) (Ne.symm hbc) (by simp) (by simp) (by simp)) (by simp) (by simp), H.pinC']

/-- `h(G, bc) = h(G/T, aa₁)`. -/
theorem hcW_bc : hcW w S s(b, c) = hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, a₁) := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  rw [H.pinA (hcE_eq_zero_of_three (v := b) (a := b₁) (b := a) (c := c) (Ne.symm hab₁)
      (Ne.symm hcb₁) hac (by simp) (by rw [Sym2.eq_swap (a := b) (b := a)]; simp) (by simp))
      (by simp) (by simp), H.pinA']

/-- `h(G, ac) = h(G/T, ab₁)`. -/
theorem hcW_ac : hcW w S s(a, c) = hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, b₁) := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  rw [H.pinB (hcE_eq_zero_of_three (v := c) (a := c₁) (b := b) (c := a) (Ne.symm hbc₁)
      (Ne.symm hac₁) (Ne.symm hab) (by simp) (by rw [Sym2.eq_swap (a := c) (b := b)]; simp)
      (by rw [Sym2.eq_swap (a := c) (b := a)]; simp)) (by simp) (by simp), H.pinB']

end TriHyp

end Eppstein
