import EppsteinSquare5b

/-!
# Lemma 5c (exact form)

`proof.md` Part B, Step 5c. Let `Q = abcd` be a 4-cycle with distinct ports `a₁, b₁, c₁, d₁`
(the eight vertices distinct, all edges near `Q` single). Put
`G₁ = G - Q + a₁b₁ + c₁d₁` and `G₂ = G - Q + b₁c₁ + d₁a₁` (`sq1W`, `sq2W` on `sqS S a b c d`); the
added edges are new copies and may be parallel to existing ones.

A Hamilton cycle of `G` meets `Q` in exactly one of six patterns:
* two legs at adjacent corners: `a₁ a d c b b₁`, `b₁ b a d c c₁`, `c₁ c b a d d₁`, `d₁ d c b a a₁`;
* all four legs: `a₁ a b b₁ + c₁ c d d₁` or `b₁ b c c₁ + d₁ d a a₁`.

Each pattern is contracted to the added edges joining the same ports (`hcE_contract`, once or
twice). Splitting the cycles of `G₁` by which added copies they use (`hcE_addEdge`) gives the exact
form of **Lemma 5c**:

* `hcE_add_two`: `hcE G E + 2·hcE (G - Q) E = hcE G₁ E + hcE G₂ E` for pinned pairs away from `Q`
  and from the four port pairs; in particular `hcTot_add_two` and `hcW_add_two`, hence
  `h(G, e) ≤ h(G₁, e) + h(G₂, e)` (`hcW_le`, `hcTot_le`);
* the legs: `h(G, aa₁) = h(G₁, a₁b₁) + h(G₂, d₁a₁)` (`hcW_aa₁`) and likewise at `b, c, d`.

The paper states the inequality; the slack is exactly the Hamilton cycles of `G - Q` (those of `G₁`
or `G₂` that use no added copy).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- The local logic of Lemma 5c. -/
theorem logic5c {AB BC CD AD AA BB CC DD : Prop}
    (ta : Two3 AB AD AA) (tb : Two3 AB BC BB) (tc : Two3 BC CD CC) (td : Two3 AD CD DD)
    (hQ : ¬ (AB ∧ BC ∧ CD ∧ AD)) :
    One6 (AA ∧ AD ∧ CD ∧ BC ∧ BB) (BB ∧ AB ∧ AD ∧ CD ∧ CC) (CC ∧ BC ∧ AB ∧ AD ∧ DD)
      (DD ∧ CD ∧ BC ∧ AB ∧ AA) (AA ∧ AB ∧ BB ∧ CC ∧ CD ∧ DD)
      (BB ∧ BC ∧ CC ∧ DD ∧ AD ∧ AA) := by
  unfold Two3 at ta tb tc td
  unfold One6
  rcases ta with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  rcases tb with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
  rcases tc with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ <;>
  rcases td with ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ <;>
  simp_all

/-- The data of Step 5c: a 4-cycle with four distinct ports. -/
structure Sq5cHyp (w : Sym2 V → ℕ) (S : Finset V) (a b c d a₁ b₁ c₁ d₁ : V) : Prop where
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  hd : d ∈ S
  ha₁ : a₁ ∈ S
  hb₁ : b₁ ∈ S
  hc₁ : c₁ ∈ S
  hd₁ : d₁ ∈ S
  nodup : [a, b, c, d, a₁, b₁, c₁, d₁].Nodup
  na : nbrs w S a = {b, d, a₁}
  nb : nbrs w S b = {a, c, b₁}
  nc : nbrs w S c = {b, d, c₁}
  ndd : nbrs w S d = {a, c, d₁}
  wab : w s(a, b) = 1
  wbc : w s(b, c) = 1
  wcd : w s(c, d) = 1
  wad : w s(a, d) = 1
  waa : w s(a, a₁) = 1
  wbb : w s(b, b₁) = 1
  wcc : w s(c, c₁) = 1
  wdd : w s(d, d₁) = 1

/-- `G₁ = G - Q + a₁b₁ + c₁d₁`. -/
def sq1W (w : Sym2 V → ℕ) (a₁ b₁ c₁ d₁ : V) : Sym2 V → ℕ := addEdge (addEdge w a₁ b₁) c₁ d₁

/-- `G₂ = G - Q + b₁c₁ + d₁a₁`. -/
def sq2W (w : Sym2 V → ℕ) (a₁ b₁ c₁ d₁ : V) : Sym2 V → ℕ := addEdge (addEdge w b₁ c₁) d₁ a₁

theorem mem_edges_addEdge_of_mem {w : Sym2 V → ℕ} {S : Finset V} {x y : V} {p : Sym2 V}
    (hp : p ∈ edges w S) : p ∈ edges (addEdge w x y) S := by
  have := mem_edges.1 hp
  refine mem_edges.2 ⟨this.1, ?_, this.2.2⟩
  by_cases e : p = s(x, y)
  · rw [e, addEdge_self]; omega
  · rw [addEdge_ne e]; exact this.2.1

theorem disj_touch {E P : Finset (Sym2 V)} {T : Finset V} (hE : ∀ p ∈ E, ∀ t ∈ p, t ∉ T)
    (hP : ∀ q ∈ P, ∃ t ∈ T, t ∈ q) : Disjoint E P := by
  rw [disjoint_left]
  intro p hpE hpP
  obtain ⟨t, htT, htp⟩ := hP p hpP
  exact hE p hpE t htp htT

theorem avoid2 {E : Finset (Sym2 V)} {x y : V} (h : ∀ p ∈ E, x ∉ p ∧ y ∉ p) :
    ∀ p ∈ E, ∀ t ∈ p, t ∉ ({x, y} : Finset V) := by
  intro p hp t htp htT
  simp only [mem_insert, mem_singleton] at htT
  rcases htT with rfl | rfl
  exacts [(h p hp).1 htp, (h p hp).2 htp]

theorem ne_of_not_mem' {x y : V} {p : Sym2 V} (h : x ∉ p) : s(x, y) ≠ p :=
  fun e => h (e ▸ Sym2.mem_mk_left x y)

theorem not_mem_mk {t x y : V} (h1 : t ≠ x) (h2 : t ≠ y) : t ∉ s(x, y) := by
  rw [Sym2.mem_iff, not_or]; exact ⟨h1, h2⟩

namespace Sq5cHyp

variable {a b c d a₁ b₁ c₁ d₁ : V} (H : Sq5cHyp w S a b c d a₁ b₁ c₁ d₁)
include H

theorem dist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ a₁ ∧ a ≠ b₁ ∧ a ≠ c₁ ∧ a ≠ d₁ ∧
    b ≠ c ∧ b ≠ d ∧ b ≠ a₁ ∧ b ≠ b₁ ∧ b ≠ c₁ ∧ b ≠ d₁ ∧
    c ≠ d ∧ c ≠ a₁ ∧ c ≠ b₁ ∧ c ≠ c₁ ∧ c ≠ d₁ ∧
    d ≠ a₁ ∧ d ≠ b₁ ∧ d ≠ c₁ ∧ d ≠ d₁ ∧ a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ a₁ ≠ d₁ ∧ b₁ ≠ c₁ ∧ b₁ ≠ d₁ ∧
    c₁ ≠ d₁ := by
  have := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil,
    and_true] at this
  tauto

/-! ### Vertex sets -/

theorem union4 : sqS S a b c d ∪ {a, b, c, d} = S := by
  ext t
  simp only [mem_union, mem_sqS, mem_insert, mem_singleton]
  constructor
  · rintro (⟨h, -⟩ | rfl | rfl | rfl | rfl)
    exacts [h, H.ha, H.hb, H.hc, H.hd]
  · intro ht
    by_cases h1 : t = a; · exact Or.inr (Or.inl h1)
    by_cases h2 : t = b; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : t = c; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : t = d; · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    exact Or.inl ⟨ht, h1, h2, h3, h4⟩

theorem union_ab : (S.erase a).erase b ∪ {a, b} = S := by
  ext t
  simp only [mem_union, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro (⟨-, -, h⟩ | rfl | rfl)
    exacts [h, H.ha, H.hb]
  · intro ht
    by_cases h1 : t = a; · exact Or.inr (Or.inl h1)
    by_cases h2 : t = b; · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨h2, h1, ht⟩

theorem union_bc : (S.erase b).erase c ∪ {b, c} = S := by
  ext t
  simp only [mem_union, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro (⟨-, -, h⟩ | rfl | rfl)
    exacts [h, H.hb, H.hc]
  · intro ht
    by_cases h1 : t = b; · exact Or.inr (Or.inl h1)
    by_cases h2 : t = c; · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨h2, h1, ht⟩

theorem union_cd : sqS S a b c d ∪ {c, d} = (S.erase a).erase b := by
  obtain ⟨hab, hac, had, -, -, -, -, hbc, hbd, -, -, -, -, hcd, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -⟩ := H.dist
  ext t
  simp only [mem_union, mem_sqS, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro (⟨h, h1, h2, -, -⟩ | rfl | rfl)
    · exact ⟨h2, h1, h⟩
    · exact ⟨Ne.symm hbc, Ne.symm hac, H.hc⟩
    · exact ⟨Ne.symm hbd, Ne.symm had, H.hd⟩
  · rintro ⟨h2, h1, h⟩
    by_cases h3 : t = c; · exact Or.inr (Or.inl h3)
    by_cases h4 : t = d; · exact Or.inr (Or.inr h4)
    exact Or.inl ⟨h, h1, h2, h3, h4⟩

theorem union_da : sqS S a b c d ∪ {d, a} = (S.erase b).erase c := by
  obtain ⟨hab, hac, had, -, -, -, -, hbc, hbd, -, -, -, -, hcd, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -⟩ := H.dist
  ext t
  simp only [mem_union, mem_sqS, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro (⟨h, -, h2, h3, -⟩ | rfl | rfl)
    · exact ⟨h3, h2, h⟩
    · exact ⟨Ne.symm hcd, Ne.symm hbd, H.hd⟩
    · exact ⟨hac, hab, H.ha⟩
  · rintro ⟨h3, h2, h⟩
    by_cases h4 : t = d; · exact Or.inr (Or.inl h4)
    by_cases h1 : t = a; · exact Or.inr (Or.inr h1)
    exact Or.inl ⟨h, h1, h2, h3, h4⟩

theorem disj4 : Disjoint (sqS S a b c d) {a, b, c, d} := by
  rw [disjoint_left]
  intro t ht ht'
  rw [mem_sqS] at ht
  simp only [mem_insert, mem_singleton] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  exacts [ht.2.1 rfl, ht.2.2.1 rfl, ht.2.2.2.1 rfl, ht.2.2.2.2 rfl]

theorem disj_ab : Disjoint ((S.erase a).erase b) {a, b} := by
  rw [disjoint_left]
  intro t ht ht'
  simp only [mem_erase, mem_insert, mem_singleton] at ht ht'
  rcases ht' with rfl | rfl
  exacts [ht.2.1 rfl, ht.1 rfl]

theorem disj_bc : Disjoint ((S.erase b).erase c) {b, c} := by
  rw [disjoint_left]
  intro t ht ht'
  simp only [mem_erase, mem_insert, mem_singleton] at ht ht'
  rcases ht' with rfl | rfl
  exacts [ht.2.1 rfl, ht.1 rfl]

theorem disj_cd : Disjoint (sqS S a b c d) {c, d} := by
  rw [disjoint_left]
  intro t ht ht'
  rw [mem_sqS] at ht
  simp only [mem_insert, mem_singleton] at ht'
  rcases ht' with rfl | rfl
  exacts [ht.2.2.2.1 rfl, ht.2.2.2.2 rfl]

theorem disj_da : Disjoint (sqS S a b c d) {d, a} := by
  rw [disjoint_left]
  intro t ht ht'
  rw [mem_sqS] at ht
  simp only [mem_insert, mem_singleton] at ht'
  rcases ht' with rfl | rfl
  exacts [ht.2.2.2.2 rfl, ht.2.1 rfl]

theorem port_S' {t : V} (ht : t ∈ S) (ha : t ≠ a) (hb : t ≠ b) (hc : t ≠ c) (hd : t ≠ d) :
    t ∈ sqS S a b c d := mem_sqS.2 ⟨ht, ha, hb, hc, hd⟩

theorem a₁_S' : a₁ ∈ sqS S a b c d := by
  obtain ⟨-, -, -, haa₁, -, -, -, -, -, hba₁, -, -, -, -, hca₁, -, -, -, hda₁, -, -, -, -, -, -,
    -, -, -⟩ := H.dist
  exact H.port_S' H.ha₁ (Ne.symm haa₁) (Ne.symm hba₁) (Ne.symm hca₁) (Ne.symm hda₁)

theorem b₁_S' : b₁ ∈ sqS S a b c d := by
  obtain ⟨-, -, -, -, hab₁, -, -, -, -, -, hbb₁, -, -, -, -, hcb₁, -, -, -, hdb₁, -, -, -, -, -,
    -, -, -⟩ := H.dist
  exact H.port_S' H.hb₁ (Ne.symm hab₁) (Ne.symm hbb₁) (Ne.symm hcb₁) (Ne.symm hdb₁)

theorem c₁_S' : c₁ ∈ sqS S a b c d := by
  obtain ⟨-, -, -, -, -, hac₁, -, -, -, -, -, hbc₁, -, -, -, -, hcc₁, -, -, -, hdc₁, -, -, -, -,
    -, -, -⟩ := H.dist
  exact H.port_S' H.hc₁ (Ne.symm hac₁) (Ne.symm hbc₁) (Ne.symm hcc₁) (Ne.symm hdc₁)

theorem d₁_S' : d₁ ∈ sqS S a b c d := by
  obtain ⟨-, -, -, -, -, -, had₁, -, -, -, -, -, hbd₁, -, -, -, -, hcd₁, -, -, -, hdd₁, -, -, -,
    -, -, -⟩ := H.dist
  exact H.port_S' H.hd₁ (Ne.symm had₁) (Ne.symm hbd₁) (Ne.symm hcd₁) (Ne.symm hdd₁)

/-! ### Edges -/

theorem eab : s(a, b) ∈ edges w S := mem_edges_of_nbrs H.ha (by rw [H.na]; simp)
theorem ebc : s(b, c) ∈ edges w S := mem_edges_of_nbrs H.hb (by rw [H.nb]; simp)
theorem ecd : s(c, d) ∈ edges w S := mem_edges_of_nbrs H.hc (by rw [H.nc]; simp)
theorem ead : s(a, d) ∈ edges w S := mem_edges_of_nbrs H.ha (by rw [H.na]; simp)
theorem eaa : s(a, a₁) ∈ edges w S := mem_edges_of_nbrs H.ha (by rw [H.na]; simp)
theorem ebb : s(b, b₁) ∈ edges w S := mem_edges_of_nbrs H.hb (by rw [H.nb]; simp)
theorem ecc : s(c, c₁) ∈ edges w S := mem_edges_of_nbrs H.hc (by rw [H.nc]; simp)
theorem edd : s(d, d₁) ∈ edges w S := mem_edges_of_nbrs H.hd (by rw [H.ndd]; simp)

theorem sub_edges {P : Finset (Sym2 V)} {T : Finset V} (hT : T = S) (h : ∀ p ∈ P, p ∈ edges w S) :
    P ⊆ edges w T := fun p hp => hT ▸ h p hp

/-! ### Exactly one pattern -/

theorem exactly_one {C : Finset (Sym2 V)} (hC : IsHC w S C) :
    One6 ({s(a, a₁), s(a, d), s(c, d), s(b, c), s(b, b₁)} ⊆ C)
      ({s(b, b₁), s(a, b), s(a, d), s(c, d), s(c, c₁)} ⊆ C)
      ({s(c, c₁), s(b, c), s(a, b), s(a, d), s(d, d₁)} ⊆ C)
      ({s(d, d₁), s(c, d), s(b, c), s(a, b), s(a, a₁)} ⊆ C)
      ({s(a, a₁), s(a, b), s(b, b₁), s(c, c₁), s(c, d), s(d, d₁)} ⊆ C)
      ({s(b, b₁), s(b, c), s(c, c₁), s(d, d₁), s(a, d), s(a, a₁)} ⊆ C) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have ta := hC.two_of_three H.ha H.na hbd hba₁ hda₁
  have tb := hC.two_of_three H.hb H.nb hac hab₁ hcb₁
  have tc := hC.two_of_three H.hc H.nc hbd hbc₁ hdc₁
  have td := hC.two_of_three H.hd H.ndd hac had₁ hcd₁
  rw [Sym2.eq_swap (a := b) (b := a)] at tb
  rw [Sym2.eq_swap (a := c) (b := b)] at tc
  rw [Sym2.eq_swap (a := d) (b := a), Sym2.eq_swap (a := d) (b := c)] at td
  have hQ : ¬ (s(a, b) ∈ C ∧ s(b, c) ∈ C ∧ s(c, d) ∈ C ∧ s(a, d) ∈ C) := by
    rintro ⟨h1, h2, h3, h4⟩
    have hp : IsPathOf {s(a, b), s(b, c), s(c, d)} a d {b, c} := by
      refine isPathOf_of_pathE (l := [b, c]) (by simp) (by simp) ?_
      nodup_tac
    refine hC.not_closed_path hp ?_ h4 ?_ H.ha₁ (Ne.symm haa₁) (Ne.symm hda₁) ?_
    · intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hbd (Sym2.congr_right.1 e).symm, fun e => (by
        rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
        · exact hab h
        · exact hac h), fun e => hac (Sym2.congr_left.1 e)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hba₁, Ne.symm hca₁⟩
  simp only [insert_subset_iff, singleton_subset_iff]
  exact logic5c ta tb tc td hQ

theorem unit5 {p₁ p₂ p₃ p₄ p₅ : Sym2 V} (h₁ : w p₁ = 1) (h₂ : w p₂ = 1) (h₃ : w p₃ = 1)
    (h₄ : w p₄ = 1) (h₅ : w p₅ = 1) :
    ∀ p ∈ ({p₁, p₂, p₃, p₄, p₅} : Finset (Sym2 V)), w p = 1 := by
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem unit6 {p₁ p₂ p₃ p₄ p₅ p₆ : Sym2 V} (h₁ : w p₁ = 1) (h₂ : w p₂ = 1) (h₃ : w p₃ = 1)
    (h₄ : w p₄ = 1) (h₅ : w p₅ = 1) (h₆ : w p₆ = 1) :
    ∀ p ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset (Sym2 V)), w p = 1 := by
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem split (E : Finset (Sym2 V)) : hcE w S E =
    hcE w S ({s(a, a₁), s(a, d), s(c, d), s(b, c), s(b, b₁)} ∪ E) +
    hcE w S ({s(b, b₁), s(a, b), s(a, d), s(c, d), s(c, c₁)} ∪ E) +
    hcE w S ({s(c, c₁), s(b, c), s(a, b), s(a, d), s(d, d₁)} ∪ E) +
    hcE w S ({s(d, d₁), s(c, d), s(b, c), s(a, b), s(a, a₁)} ∪ E) +
    hcE w S ({s(a, a₁), s(a, b), s(b, b₁), s(c, c₁), s(c, d), s(d, d₁)} ∪ E) +
    hcE w S ({s(b, b₁), s(b, c), s(c, c₁), s(d, d₁), s(a, d), s(a, a₁)} ∪ E) :=
  hcE_split6_unit E _ _ _ _ _ _ (fun C hC _ => H.exactly_one hC)
    (H.unit5 H.waa H.wad H.wcd H.wbc H.wbb) (H.unit5 H.wbb H.wab H.wad H.wcd H.wcc)
    (H.unit5 H.wcc H.wbc H.wab H.wad H.wdd) (H.unit5 H.wdd H.wcd H.wbc H.wab H.waa)
    (H.unit6 H.waa H.wab H.wbb H.wcc H.wcd H.wdd) (H.unit6 H.wbb H.wbc H.wcc H.wdd H.wad H.waa)

/-! ### The contractions -/

theorem avoidQ {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p) :
    ∀ p ∈ E, ∀ t ∈ p, t ∉ ({a, b, c, d} : Finset V) := by
  intro p hp t htp htT
  obtain ⟨h1, h2, h3, h4⟩ := hE p hp
  simp only [mem_insert, mem_singleton] at htT
  rcases htT with rfl | rfl | rfl | rfl
  exacts [h1 htp, h2 htp, h3 htp, h4 htp]

theorem contract4 {P : Finset (Sym2 V)} {x y t : V} (hP : IsPathOf P x y {a, b, c, d})
    (hx : x ∈ sqS S a b c d) (hy : y ∈ sqS S a b c d) (ht : t ∈ sqS S a b c d) (htx : t ≠ x)
    (hty : t ≠ y) (hPe : ∀ p ∈ P, p ∈ edges w S) (hPT : ∀ q ∈ P, ∃ t ∈ ({a, b, c, d} : Finset V), t ∈ q)
    {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p) (hxy : s(x, y) ∉ E) :
    hcE w S (P ∪ E) = hcE (addEdge w x y) (sqS S a b c d) (insert s(x, y) E) := by
  have := hcE_contract hP (insert_nonempty _ _) H.disj4 hx hy ht htx hty
    (H.sub_edges H.union4 hPe) (disj_touch (H.avoidQ hE) hPT) hxy
  rwa [H.union4, ← insert_eq] at this

/-- Pattern `a₁ a d c b b₁` ↦ the new edge `a₁b₁`. -/
theorem countAB {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p)
    (hx : s(a₁, b₁) ∉ E) :
    hcE w S ({s(a, a₁), s(a, d), s(c, d), s(b, c), s(b, b₁)} ∪ E) =
      hcE (addEdge w a₁ b₁) (sqS S a b c d) (insert s(a₁, b₁) E) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  refine H.contract4 ?_ H.a₁_S' H.b₁_S' H.c₁_S' (Ne.symm ha₁c₁) (Ne.symm hb₁c₁) ?_ ?_ hE hx
  · refine isPathOf_of_pathE (l := [a, d, c, b]) ?_ (by ext t; simp; tauto) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := a₁), Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := c) (b := b)]
  · intro p hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [H.eaa, H.ead, H.ecd, H.ebc, H.ebb]
  · intro q hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Pattern `b₁ b a d c c₁` ↦ the new edge `b₁c₁`. -/
theorem countBC {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p)
    (hx : s(b₁, c₁) ∉ E) :
    hcE w S ({s(b, b₁), s(a, b), s(a, d), s(c, d), s(c, c₁)} ∪ E) =
      hcE (addEdge w b₁ c₁) (sqS S a b c d) (insert s(b₁, c₁) E) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  refine H.contract4 ?_ H.b₁_S' H.c₁_S' H.d₁_S' (Ne.symm hb₁d₁) (Ne.symm hc₁d₁) ?_ ?_ hE hx
  · refine isPathOf_of_pathE (l := [b, a, d, c]) ?_ (by ext t; simp; tauto) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := b₁), Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := d) (b := c)]
  · intro p hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [H.ebb, H.eab, H.ead, H.ecd, H.ecc]
  · intro q hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Pattern `c₁ c b a d d₁` ↦ the new edge `c₁d₁`. -/
theorem countCD {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p)
    (hx : s(c₁, d₁) ∉ E) :
    hcE w S ({s(c, c₁), s(b, c), s(a, b), s(a, d), s(d, d₁)} ∪ E) =
      hcE (addEdge w c₁ d₁) (sqS S a b c d) (insert s(c₁, d₁) E) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  refine H.contract4 ?_ H.c₁_S' H.d₁_S' H.a₁_S' ha₁c₁ ha₁d₁ ?_ ?_ hE hx
  · refine isPathOf_of_pathE (l := [c, b, a, d]) ?_ (by ext t; simp; tauto) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := c₁), Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := b) (b := a)]
  · intro p hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [H.ecc, H.ebc, H.eab, H.ead, H.edd]
  · intro q hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Pattern `d₁ d c b a a₁` ↦ the new edge `d₁a₁`. -/
theorem countDA {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p)
    (hx : s(d₁, a₁) ∉ E) :
    hcE w S ({s(d, d₁), s(c, d), s(b, c), s(a, b), s(a, a₁)} ∪ E) =
      hcE (addEdge w d₁ a₁) (sqS S a b c d) (insert s(d₁, a₁) E) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  refine H.contract4 ?_ H.d₁_S' H.a₁_S' H.b₁_S' hb₁d₁ (Ne.symm ha₁b₁) ?_ ?_ hE hx
  · refine isPathOf_of_pathE (l := [d, c, b, a]) ?_ (by ext t; simp; tauto) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := d₁), Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := c) (b := b),
      Sym2.eq_swap (a := b) (b := a)]
  · intro p hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [H.edd, H.ecd, H.ebc, H.eab, H.eaa]
  · intro q hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

theorem mem_erase2 {t x y : V} (ht : t ∈ S) (hx : t ≠ x) (hy : t ≠ y) : t ∈ (S.erase x).erase y :=
  mem_erase.2 ⟨hy, mem_erase.2 ⟨hx, ht⟩⟩

theorem edge_erase2 {p : Sym2 V} {x y : V} (hp : p ∈ edges w S) (hx : x ∉ p) (hy : y ∉ p) :
    p ∈ edges w ((S.erase x).erase y) :=
  mem_edges_erase.2 ⟨mem_edges_erase.2 ⟨hp, hx⟩, hy⟩

/-- **A double contraction.** Two disjoint paths `x₁ ⋯ y₁` (interior `I₁`) and `x₂ ⋯ y₂`
(interior `I₂`) become the two new edges `x₁y₁` and `x₂y₂`. -/
theorem contract_two {P₁ P₂ : Finset (Sym2 V)} {x₁ y₁ x₂ y₂ u v u' v' : V}
    (hP₁ : IsPathOf P₁ x₁ y₁ {u, v}) (hP₂ : IsPathOf P₂ x₂ y₂ {u', v'})
    (hS₁ : (S.erase u).erase v ∪ {u, v} = S) (hS₂ : sqS S a b c d ∪ {u', v'} = (S.erase u).erase v)
    (hd₁ : Disjoint ((S.erase u).erase v) {u, v}) (hd₂ : Disjoint (sqS S a b c d) {u', v'})
    (hx₁ : x₁ ∈ (S.erase u).erase v) (hy₁ : y₁ ∈ (S.erase u).erase v)
    (ht₁ : x₂ ∈ (S.erase u).erase v) (htx₁ : x₂ ≠ x₁) (hty₁ : x₂ ≠ y₁)
    (hx₂ : x₂ ∈ sqS S a b c d) (hy₂ : y₂ ∈ sqS S a b c d) (ht₂ : x₁ ∈ sqS S a b c d)
    (htx₂ : x₁ ≠ x₂) (hty₂ : x₁ ≠ y₂)
    (hP₁e : ∀ p ∈ P₁, p ∈ edges w S) (hP₂e : ∀ p ∈ P₂, p ∈ edges w ((S.erase u).erase v))
    (hP₁T : ∀ q ∈ P₁, ∃ t ∈ ({u, v} : Finset V), t ∈ q)
    (hP₂T : ∀ q ∈ P₂, ∃ t ∈ ({u', v'} : Finset V), t ∈ q)
    (hP₂uv : ∀ p ∈ P₂, u ∉ p ∧ v ∉ p) (hxy₁uv : u' ∉ s(x₁, y₁) ∧ v' ∉ s(x₁, y₁))
    (hxy₁P₂ : s(x₁, y₁) ∉ P₂) (hxy₂xy₁ : s(x₂, y₂) ≠ s(x₁, y₁))
    {E : Finset (Sym2 V)} (hEuv : ∀ p ∈ E, u ∉ p ∧ v ∉ p) (hEuv' : ∀ p ∈ E, u' ∉ p ∧ v' ∉ p)
    (hx₁E : s(x₁, y₁) ∉ E) (hx₂E : s(x₂, y₂) ∉ E) :
    hcE w S ((P₁ ∪ P₂) ∪ E) =
      hcE (addEdge (addEdge w x₁ y₁) x₂ y₂) (sqS S a b c d) (insert s(x₂, y₂) (insert s(x₁, y₁) E)) := by
  have s1 := hcE_contract hP₁ (insert_nonempty _ _) hd₁ hx₁ hy₁ ht₁ htx₁ hty₁
    (H.sub_edges hS₁ hP₁e) (E := P₂ ∪ E)
    (disj_touch (avoid2 (fun p hp => by
      rcases mem_union.1 hp with hp | hp
      exacts [hP₂uv p hp, hEuv p hp])) hP₁T)
    (fun h => by rcases mem_union.1 h with h | h; exacts [hxy₁P₂ h, hx₁E h])
  rw [hS₁, ← insert_eq, ← union_insert] at s1
  have s2 := hcE_contract (w := addEdge w x₁ y₁) hP₂ (insert_nonempty _ _) hd₂ hx₂ hy₂ ht₂ htx₂
    hty₂ (fun p hp => by rw [hS₂]; exact mem_edges_addEdge_of_mem (hP₂e p hp))
    (E := insert s(x₁, y₁) E)
    (disj_touch (avoid2 (fun p hp => by
      rcases mem_insert.1 hp with rfl | hp
      exacts [hxy₁uv, hEuv' p hp])) hP₂T)
    (fun h => by rcases mem_insert.1 h with h | h; exacts [hxy₂xy₁ h, hx₂E h])
  rw [hS₂, ← insert_eq] at s2
  rw [union_assoc, s1, s2]

/-- The four-leg pattern `a₁ a b b₁ + c₁ c d d₁` ↦ both new edges of `G₁`. -/
theorem countABCD {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p)
    (hx₁ : s(a₁, b₁) ∉ E) (hx₂ : s(c₁, d₁) ∉ E) :
    hcE w S ({s(a, a₁), s(a, b), s(b, b₁), s(c, c₁), s(c, d), s(d, d₁)} ∪ E) =
      hcE (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) (insert s(c₁, d₁) (insert s(a₁, b₁) E)) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have hP1 : IsPathOf {s(a, a₁), s(a, b), s(b, b₁)} a₁ b₁ {a, b} := by
    refine isPathOf_of_pathE (l := [a, b]) ?_ (by simp) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := a₁)]
  have hP2 : IsPathOf {s(c, c₁), s(c, d), s(d, d₁)} c₁ d₁ {c, d} := by
    refine isPathOf_of_pathE (l := [c, d]) ?_ (by simp) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := c₁)]
  have hsplit : ({s(a, a₁), s(a, b), s(b, b₁), s(c, c₁), s(c, d), s(d, d₁)} : Finset (Sym2 V)) =
      {s(a, a₁), s(a, b), s(b, b₁)} ∪ {s(c, c₁), s(c, d), s(d, d₁)} := by
    ext p; simp only [mem_union, mem_insert, mem_singleton]; tauto
  rw [hsplit, sq1W]
  exact H.contract_two hP1 hP2 H.union_ab H.union_cd H.disj_ab H.disj_cd
    (H.mem_erase2 H.ha₁ (Ne.symm haa₁) (Ne.symm hba₁)) (H.mem_erase2 H.hb₁ (Ne.symm hab₁)
      (Ne.symm hbb₁)) (H.mem_erase2 H.hc₁ (Ne.symm hac₁) (Ne.symm hbc₁)) (Ne.symm ha₁c₁)
    (Ne.symm hb₁c₁) H.c₁_S' H.d₁_S' H.a₁_S' ha₁c₁ ha₁d₁
    (by intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [H.eaa, H.eab, H.ebb])
    (by intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact H.edge_erase2 H.ecc (not_mem_mk hac hac₁) (not_mem_mk hbc hbc₁)
        · exact H.edge_erase2 H.ecd (not_mem_mk hac had) (not_mem_mk hbc hbd)
        · exact H.edge_erase2 H.edd (not_mem_mk had had₁) (not_mem_mk hbd hbd₁))
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> simp)
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> simp)
    (by intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨not_mem_mk hac hac₁, not_mem_mk hbc hbc₁⟩
        · exact ⟨not_mem_mk hac had, not_mem_mk hbc hbd⟩
        · exact ⟨not_mem_mk had had₁, not_mem_mk hbd hbd₁⟩)
    ⟨not_mem_mk hca₁ hcb₁, not_mem_mk hda₁ hdb₁⟩
    (by simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne_of_not_mem' (not_mem_mk (Ne.symm hca₁) ha₁c₁),
          ne_of_not_mem' (not_mem_mk (Ne.symm hca₁) (Ne.symm hda₁)),
          ne_of_not_mem' (not_mem_mk (Ne.symm hda₁) ha₁d₁)⟩)
    (ne_of_not_mem' (not_mem_mk (Ne.symm ha₁c₁) (Ne.symm hb₁c₁)))
    (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1⟩) (fun p hp => ⟨(hE p hp).2.2.1, (hE p hp).2.2.2⟩)
    hx₁ hx₂

/-- The four-leg pattern `b₁ b c c₁ + d₁ d a a₁` ↦ both new edges of `G₂`. -/
theorem countBCDA {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p)
    (hx₁ : s(b₁, c₁) ∉ E) (hx₂ : s(d₁, a₁) ∉ E) :
    hcE w S ({s(b, b₁), s(b, c), s(c, c₁), s(d, d₁), s(a, d), s(a, a₁)} ∪ E) =
      hcE (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) (insert s(d₁, a₁) (insert s(b₁, c₁) E)) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have hP1 : IsPathOf {s(b, b₁), s(b, c), s(c, c₁)} b₁ c₁ {b, c} := by
    refine isPathOf_of_pathE (l := [b, c]) ?_ (by simp) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := b₁)]
  have hP2 : IsPathOf {s(d, d₁), s(a, d), s(a, a₁)} d₁ a₁ {d, a} := by
    refine isPathOf_of_pathE (l := [d, a]) ?_ (by simp) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := d₁), Sym2.eq_swap (a := d) (b := a)]
  have hsplit : ({s(b, b₁), s(b, c), s(c, c₁), s(d, d₁), s(a, d), s(a, a₁)} : Finset (Sym2 V)) =
      {s(b, b₁), s(b, c), s(c, c₁)} ∪ {s(d, d₁), s(a, d), s(a, a₁)} := by
    ext p; simp only [mem_union, mem_insert, mem_singleton]; tauto
  rw [hsplit, sq2W]
  exact H.contract_two hP1 hP2 H.union_bc H.union_da H.disj_bc H.disj_da
    (H.mem_erase2 H.hb₁ (Ne.symm hbb₁) (Ne.symm hcb₁)) (H.mem_erase2 H.hc₁ (Ne.symm hbc₁)
      (Ne.symm hcc₁)) (H.mem_erase2 H.hd₁ (Ne.symm hbd₁) (Ne.symm hcd₁)) (Ne.symm hb₁d₁)
    (Ne.symm hc₁d₁) H.d₁_S' H.a₁_S' H.b₁_S' hb₁d₁ (Ne.symm ha₁b₁)
    (by intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [H.ebb, H.ebc, H.ecc])
    (by intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact H.edge_erase2 H.edd (not_mem_mk hbd hbd₁) (not_mem_mk hcd hcd₁)
        · exact H.edge_erase2 H.ead (not_mem_mk (Ne.symm hab) hbd) (not_mem_mk (Ne.symm hac) hcd)
        · exact H.edge_erase2 H.eaa (not_mem_mk (Ne.symm hab) hba₁)
            (not_mem_mk (Ne.symm hac) hca₁))
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> simp)
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> simp)
    (by intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨not_mem_mk hbd hbd₁, not_mem_mk hcd hcd₁⟩
        · exact ⟨not_mem_mk (Ne.symm hab) hbd, not_mem_mk (Ne.symm hac) hcd⟩
        · exact ⟨not_mem_mk (Ne.symm hab) hba₁, not_mem_mk (Ne.symm hac) hca₁⟩)
    ⟨not_mem_mk hdb₁ hdc₁, not_mem_mk hab₁ hac₁⟩
    (by simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne_of_not_mem' (not_mem_mk (Ne.symm hdb₁) hb₁d₁),
          ne_of_not_mem' (not_mem_mk (Ne.symm hab₁) (Ne.symm hdb₁)),
          ne_of_not_mem' (not_mem_mk (Ne.symm hab₁) (Ne.symm ha₁b₁))⟩)
    (ne_of_not_mem' (not_mem_mk (Ne.symm hb₁d₁) (Ne.symm hc₁d₁)))
    (fun p hp => ⟨(hE p hp).2.1, (hE p hp).2.2.1⟩) (fun p hp => ⟨(hE p hp).2.2.2, (hE p hp).1⟩)
    hx₁ hx₂

/-! ### Splitting `G₁` and `G₂` by the added copies -/

/-- The cycles of `G₁` through `E`: those of `G - Q`, those through the new `a₁b₁` only, through the
new `c₁d₁` only, and through both. -/
theorem split_G1 {E : Finset (Sym2 V)} (h₁ : s(a₁, b₁) ∉ E) (h₂ : s(c₁, d₁) ∉ E) :
    hcE (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) E = hcE w (sqS S a b c d) E + hcE (addEdge w a₁ b₁) (sqS S a b c d) (insert s(a₁, b₁) E) +
      hcE (addEdge w c₁ d₁) (sqS S a b c d) (insert s(c₁, d₁) E) +
      hcE (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) (insert s(c₁, d₁) (insert s(a₁, b₁) E)) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have hne : s(a₁, b₁) ∉ insert s(c₁, d₁) E := by
    rw [mem_insert, not_or]
    exact ⟨ne_of_not_mem' (not_mem_mk ha₁c₁ ha₁d₁), h₁⟩
  rw [sq1W, hcE_addEdge h₂, hcE_addEdge h₁, addEdge_comm w a₁ b₁ c₁ d₁, hcE_addEdge hne,
    insert_comm s(a₁, b₁) s(c₁, d₁) E]
  ring

/-- The cycles of `G₂` through `E`, split the same way. -/
theorem split_G2 {E : Finset (Sym2 V)} (h₁ : s(b₁, c₁) ∉ E) (h₂ : s(d₁, a₁) ∉ E) :
    hcE (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) E = hcE w (sqS S a b c d) E + hcE (addEdge w b₁ c₁) (sqS S a b c d) (insert s(b₁, c₁) E) +
      hcE (addEdge w d₁ a₁) (sqS S a b c d) (insert s(d₁, a₁) E) +
      hcE (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) (insert s(d₁, a₁) (insert s(b₁, c₁) E)) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have hne : s(b₁, c₁) ∉ insert s(d₁, a₁) E := by
    rw [mem_insert, not_or]
    exact ⟨ne_of_not_mem' (not_mem_mk hb₁d₁ (Ne.symm ha₁b₁)), h₁⟩
  rw [sq2W, hcE_addEdge h₂, hcE_addEdge h₁, addEdge_comm w b₁ c₁ d₁ a₁, hcE_addEdge hne,
    insert_comm s(b₁, c₁) s(d₁, a₁) E]
  ring

/-- **Lemma 5c, exact form**: for pinned pairs away from `Q` and from the four port pairs,
`hcE G E + 2·hcE (G - Q) E = hcE G₁ E + hcE G₂ E`. -/
theorem hcE_add_two {E : Finset (Sym2 V)} (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p)
    (h₁ : s(a₁, b₁) ∉ E) (h₂ : s(b₁, c₁) ∉ E) (h₃ : s(c₁, d₁) ∉ E) (h₄ : s(d₁, a₁) ∉ E) :
    hcE w S E + 2 * hcE w (sqS S a b c d) E = hcE (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) E + hcE (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) E := by
  rw [H.split E, H.countAB hE h₁, H.countBC hE h₂, H.countCD hE h₃, H.countDA hE h₄,
    H.countABCD hE h₁ h₃, H.countBCDA hE h₂ h₄, H.split_G1 h₁ h₃, H.split_G2 h₂ h₄]
  ring

/-- **`h(G) + 2·h(G - Q) = h(G₁) + h(G₂)`**, so `h(G) ≤ h(G₁) + h(G₂)` (`proof.md` Part C, 5c). -/
theorem hcTot_add_two :
    hcTot w S + 2 * hcTot w (sqS S a b c d) = hcTot (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) + hcTot (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) := by
  simp only [hcTot_eq_hcE]
  exact H.hcE_add_two (by simp) (by simp) (by simp) (by simp) (by simp)

theorem hcTot_le : hcTot w S ≤ hcTot (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) + hcTot (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) := by
  have := H.hcTot_add_two; omega

/-- **Lemma 5c for an edge `e` away from `Q`** (not a leg, not a port pair):
`h(G, e) + 2·h(G - Q, e) = h(G₁, e) + h(G₂, e)`. -/
theorem hcW_add_two {e : Sym2 V} (ha : a ∉ e) (hb : b ∉ e) (hc : c ∉ e) (hd : d ∉ e)
    (h₁ : e ≠ s(a₁, b₁)) (h₂ : e ≠ s(b₁, c₁)) (h₃ : e ≠ s(c₁, d₁)) (h₄ : e ≠ s(d₁, a₁)) :
    hcW w S e + 2 * hcW w (sqS S a b c d) e = hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) e + hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) e := by
  simp only [hcW_eq_hcE]
  refine H.hcE_add_two (fun p hp => ?_) ?_ ?_ ?_ ?_
  · rw [mem_singleton] at hp; subst hp; exact ⟨ha, hb, hc, hd⟩
  all_goals rw [mem_singleton]; intro h
  exacts [h₁ h.symm, h₂ h.symm, h₃ h.symm, h₄ h.symm]

/-- **Lemma 5c** (`proof.md`): `h(G, e) ≤ h(G₁, e) + h(G₂, e)` for `e` away from `Q`. -/
theorem hcW_le {e : Sym2 V} (ha : a ∉ e) (hb : b ∉ e) (hc : c ∉ e) (hd : d ∉ e)
    (h₁ : e ≠ s(a₁, b₁)) (h₂ : e ≠ s(b₁, c₁)) (h₃ : e ≠ s(c₁, d₁)) (h₄ : e ≠ s(d₁, a₁)) :
    hcW w S e ≤ hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) e + hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) e := by
  have := H.hcW_add_two ha hb hc hd h₁ h₂ h₃ h₄; omega

/-! ### Lemma 5c at the legs (exact) -/

theorem cAB : hcE w S {s(a, a₁), s(a, d), s(c, d), s(b, c), s(b, b₁)} = hcE (addEdge w a₁ b₁) (sqS S a b c d) {s(a₁, b₁)} := by
  have := H.countAB (E := ∅) (by simp) (by simp)
  rwa [union_empty, LawfulSingleton.insert_empty_eq] at this

theorem cBC : hcE w S {s(b, b₁), s(a, b), s(a, d), s(c, d), s(c, c₁)} = hcE (addEdge w b₁ c₁) (sqS S a b c d) {s(b₁, c₁)} := by
  have := H.countBC (E := ∅) (by simp) (by simp)
  rwa [union_empty, LawfulSingleton.insert_empty_eq] at this

theorem cCD : hcE w S {s(c, c₁), s(b, c), s(a, b), s(a, d), s(d, d₁)} = hcE (addEdge w c₁ d₁) (sqS S a b c d) {s(c₁, d₁)} := by
  have := H.countCD (E := ∅) (by simp) (by simp)
  rwa [union_empty, LawfulSingleton.insert_empty_eq] at this

theorem cDA : hcE w S {s(d, d₁), s(c, d), s(b, c), s(a, b), s(a, a₁)} = hcE (addEdge w d₁ a₁) (sqS S a b c d) {s(d₁, a₁)} := by
  have := H.countDA (E := ∅) (by simp) (by simp)
  rwa [union_empty, LawfulSingleton.insert_empty_eq] at this

theorem cABCD : hcE w S {s(a, a₁), s(a, b), s(b, b₁), s(c, c₁), s(c, d), s(d, d₁)} = hcE (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) {s(c₁, d₁), s(a₁, b₁)} := by
  have := H.countABCD (E := ∅) (by simp) (by simp) (by simp)
  rwa [union_empty, LawfulSingleton.insert_empty_eq] at this

theorem cBCDA : hcE w S {s(b, b₁), s(b, c), s(c, c₁), s(d, d₁), s(a, d), s(a, a₁)} = hcE (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) {s(d₁, a₁), s(b₁, c₁)} := by
  have := H.countBCDA (E := ∅) (by simp) (by simp) (by simp)
  rwa [union_empty, LawfulSingleton.insert_empty_eq] at this

/-- `h(G₁, a₁b₁)` (the new copy pinned) `= X_ab + X_abcd`. -/
theorem G1_ab : hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(a₁, b₁) = hcE (addEdge w a₁ b₁) (sqS S a b c d) {s(a₁, b₁)} +
    hcE (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) {s(c₁, d₁), s(a₁, b₁)} := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  rw [hcW_eq_hcE, sq1W, hcE_addEdge (x := c₁) (y := d₁) (by
    rw [mem_singleton]; exact ne_of_not_mem' (not_mem_mk (Ne.symm ha₁c₁) (Ne.symm hb₁c₁)))]

theorem G1_cd : hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(c₁, d₁) = hcE (addEdge w c₁ d₁) (sqS S a b c d) {s(c₁, d₁)} +
    hcE (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) {s(c₁, d₁), s(a₁, b₁)} := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  rw [hcW_eq_hcE, sq1W, addEdge_comm w a₁ b₁ c₁ d₁, hcE_addEdge (x := a₁) (y := b₁) (by
    rw [mem_singleton]; exact ne_of_not_mem' (not_mem_mk ha₁c₁ ha₁d₁)), addEdge_comm w c₁ d₁ a₁ b₁,
    pair_comm]

theorem G2_bc : hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(b₁, c₁) = hcE (addEdge w b₁ c₁) (sqS S a b c d) {s(b₁, c₁)} +
    hcE (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) {s(d₁, a₁), s(b₁, c₁)} := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  rw [hcW_eq_hcE, sq2W, hcE_addEdge (x := d₁) (y := a₁) (by
    rw [mem_singleton]; exact ne_of_not_mem' (not_mem_mk (Ne.symm hb₁d₁) (Ne.symm hc₁d₁)))]

theorem G2_da : hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(d₁, a₁) = hcE (addEdge w d₁ a₁) (sqS S a b c d) {s(d₁, a₁)} +
    hcE (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) {s(d₁, a₁), s(b₁, c₁)} := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  rw [hcW_eq_hcE, sq2W, addEdge_comm w b₁ c₁ d₁ a₁, hcE_addEdge (x := b₁) (y := c₁) (by
    rw [mem_singleton]; exact ne_of_not_mem' (not_mem_mk hb₁d₁ (Ne.symm ha₁b₁))),
    addEdge_comm w d₁ a₁ b₁ c₁, pair_comm]

/-- **Lemma 5c, `e` the leg at `a`**: `h(G, aa₁) = h(G₁, a₁b₁) + h(G₂, d₁a₁)` (exact). -/
theorem hcW_aa₁ : hcW w S s(a, a₁) = hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(a₁, b₁) + hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(d₁, a₁) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have z1 : hcE w S ({s(b, b₁), s(a, b), s(a, d), s(c, d), s(c, c₁)} ∪ {s(a, a₁)}) = 0 :=
    hcE_eq_zero_of_three (v := a) (a := b) (b := d) (c := a₁) hbd hba₁ hda₁ (by simp) (by simp)
      (by simp)
  have z2 : hcE w S ({s(c, c₁), s(b, c), s(a, b), s(a, d), s(d, d₁)} ∪ {s(a, a₁)}) = 0 :=
    hcE_eq_zero_of_three (v := a) (a := b) (b := d) (c := a₁) hbd hba₁ hda₁ (by simp) (by simp)
      (by simp)
  rw [hcW_eq_hcE, H.split, z1, z2, hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), H.cAB, H.cDA, H.cABCD, H.cBCDA, H.G1_ab, H.G2_da]
  ring

/-- **Lemma 5c, `e` the leg at `b`**: `h(G, bb₁) = h(G₁, a₁b₁) + h(G₂, b₁c₁)`. -/
theorem hcW_bb₁ : hcW w S s(b, b₁) = hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(a₁, b₁) + hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(b₁, c₁) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have z1 : hcE w S ({s(c, c₁), s(b, c), s(a, b), s(a, d), s(d, d₁)} ∪ {s(b, b₁)}) = 0 :=
    hcE_eq_zero_of_three (v := b) (a := a) (b := c) (c := b₁) hac hab₁ hcb₁
      (by rw [Sym2.eq_swap (a := b) (b := a)]; simp) (by simp) (by simp)
  have z2 : hcE w S ({s(d, d₁), s(c, d), s(b, c), s(a, b), s(a, a₁)} ∪ {s(b, b₁)}) = 0 :=
    hcE_eq_zero_of_three (v := b) (a := a) (b := c) (c := b₁) hac hab₁ hcb₁
      (by rw [Sym2.eq_swap (a := b) (b := a)]; simp) (by simp) (by simp)
  rw [hcW_eq_hcE, H.split, z1, z2, hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), H.cAB, H.cBC, H.cABCD, H.cBCDA, H.G1_ab, H.G2_bc]
  ring

/-- **Lemma 5c, `e` the leg at `c`**: `h(G, cc₁) = h(G₁, c₁d₁) + h(G₂, b₁c₁)`. -/
theorem hcW_cc₁ : hcW w S s(c, c₁) = hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(c₁, d₁) + hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(b₁, c₁) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have z1 : hcE w S ({s(a, a₁), s(a, d), s(c, d), s(b, c), s(b, b₁)} ∪ {s(c, c₁)}) = 0 :=
    hcE_eq_zero_of_three (v := c) (a := b) (b := d) (c := c₁) hbd hbc₁ hdc₁
      (by rw [Sym2.eq_swap (a := c) (b := b)]; simp) (by simp) (by simp)
  have z2 : hcE w S ({s(d, d₁), s(c, d), s(b, c), s(a, b), s(a, a₁)} ∪ {s(c, c₁)}) = 0 :=
    hcE_eq_zero_of_three (v := c) (a := b) (b := d) (c := c₁) hbd hbc₁ hdc₁
      (by rw [Sym2.eq_swap (a := c) (b := b)]; simp) (by simp) (by simp)
  rw [hcW_eq_hcE, H.split, z1, z2, hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), H.cBC, H.cCD, H.cABCD, H.cBCDA, H.G1_cd, H.G2_bc]
  ring

/-- **Lemma 5c, `e` the leg at `d`**: `h(G, dd₁) = h(G₁, c₁d₁) + h(G₂, d₁a₁)`. -/
theorem hcW_dd₁ : hcW w S s(d, d₁) = hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(c₁, d₁) + hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(d₁, a₁) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have z1 : hcE w S ({s(a, a₁), s(a, d), s(c, d), s(b, c), s(b, b₁)} ∪ {s(d, d₁)}) = 0 :=
    hcE_eq_zero_of_three (v := d) (a := a) (b := c) (c := d₁) hac had₁ hcd₁
      (by rw [Sym2.eq_swap (a := d) (b := a)]; simp) (by rw [Sym2.eq_swap (a := d) (b := c)]; simp)
      (by simp)
  have z2 : hcE w S ({s(b, b₁), s(a, b), s(a, d), s(c, d), s(c, c₁)} ∪ {s(d, d₁)}) = 0 :=
    hcE_eq_zero_of_three (v := d) (a := a) (b := c) (c := d₁) hac had₁ hcd₁
      (by rw [Sym2.eq_swap (a := d) (b := a)]; simp) (by rw [Sym2.eq_swap (a := d) (b := c)]; simp)
      (by simp)
  rw [hcW_eq_hcE, H.split, z1, z2, hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), H.cCD, H.cDA, H.cABCD, H.cBCDA, H.G1_cd, H.G2_da]
  ring

/-! ### Rotating the square, and a port pair as the pinned edge -/

/-- Rotating the square `abcd ↦ bcda` (with its ports). -/
theorem rotate : Sq5cHyp w S b c d a b₁ c₁ d₁ a₁ := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  refine ⟨H.hb, H.hc, H.hd, H.ha, H.hb₁, H.hc₁, H.hd₁, H.ha₁, by nodup_tac, ?_, H.nc, ?_, H.na,
    H.wbc, H.wcd, ?_, ?_, H.wbb, H.wcc, H.wdd, H.waa⟩
  · rw [H.nb, insert_comm]
  · rw [H.ndd, insert_comm]
  · rw [Sym2.eq_swap]; exact H.wad
  · rw [Sym2.eq_swap]; exact H.wab

end Sq5cHyp

theorem sqS_rotate (S : Finset V) (a b c d : V) : sqS S b c d a = sqS S a b c d := by
  ext t; simp only [mem_sqS]; tauto

/-- Adding a copy of a pinned edge that is already present changes no pinned count. -/
theorem hcE_addEdge_of_mem {E : Finset (Sym2 V)} {x y : V} (hxy : s(x, y) ∈ E)
    (hw : w s(x, y) ≠ 0) : hcE (addEdge w x y) S E = hcE w S E := by
  have hedges : edges (addEdge w x y) S = edges w S := by
    ext p
    simp only [mem_edges]
    by_cases e : p = s(x, y)
    · rw [e, addEdge_self]; simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, true_and,
        hw]
    · rw [addEdge_ne e]
  have hset : hcSet (addEdge w x y) S = hcSet w S := by
    ext C
    simp only [mem_hcSet, IsHC, hedges]
  rw [hcE, hcE, hset]
  refine sum_congr rfl fun C hC => prod_congr rfl fun p hp => addEdge_ne ?_
  rintro rfl
  exact (mem_sdiff.1 hp).2 hxy

namespace Sq5cHyp

variable {a b c d a₁ b₁ c₁ d₁ : V} (H : Sq5cHyp w S a b c d a₁ b₁ c₁ d₁)
include H

/-- **Lemma 5c pinned at the port pair `a₁b₁`** (when it is an edge of `G`, i.e. the side `ab`
is covered): `h(G, a₁b₁) + 2·h(G - Q, a₁b₁) = h(G₁, a₁b₁) + h(G₂, a₁b₁)`. -/
theorem hcW_add_two_ab (hw : w s(a₁, b₁) ≠ 0) :
    hcW w S s(a₁, b₁) + 2 * hcW w (sqS S a b c d) s(a₁, b₁) =
      hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(a₁, b₁) +
        hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(a₁, b₁) := by
  obtain ⟨hab, hac, had, haa₁, hab₁, hac₁, had₁, hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁, hcd, hca₁,
    hcb₁, hcc₁, hcd₁, hda₁, hdb₁, hdc₁, hdd₁, ha₁b₁, ha₁c₁, ha₁d₁, hb₁c₁, hb₁d₁,
    hc₁d₁⟩ := H.dist
  have hE : ∀ p ∈ ({s(a₁, b₁)} : Finset (Sym2 V)), a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p := by
    intro p hp; rw [mem_singleton] at hp; subst hp
    exact ⟨not_mem_mk haa₁ hab₁, not_mem_mk hba₁ hbb₁, not_mem_mk hca₁ hcb₁, not_mem_mk hda₁ hdb₁⟩
  have n_bc : s(b₁, c₁) ∉ ({s(a₁, b₁)} : Finset (Sym2 V)) := by
    rw [mem_singleton]; intro e
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨-, h⟩
    exacts [ha₁b₁ h.symm, ha₁c₁ h.symm]
  have n_cd : s(c₁, d₁) ∉ ({s(a₁, b₁)} : Finset (Sym2 V)) := by
    rw [mem_singleton]; exact ne_of_not_mem' (not_mem_mk (Ne.symm ha₁c₁) (Ne.symm hb₁c₁))
  have n_da : s(d₁, a₁) ∉ ({s(a₁, b₁)} : Finset (Sym2 V)) := by
    rw [mem_singleton]; exact ne_of_not_mem' (not_mem_mk (Ne.symm ha₁d₁) (Ne.symm hb₁d₁))
  -- the two patterns through `a₁ ⋯ b₁` close a short cycle with `a₁b₁`
  have z1 : hcE w S ({s(a, a₁), s(a, d), s(c, d), s(b, c), s(b, b₁)} ∪ {s(a₁, b₁)}) = 0 := by
    refine hcE_eq_zero fun C hC hsub => ?_
    have hP : IsPathOf {s(a, a₁), s(a, d), s(c, d), s(b, c), s(b, b₁)} a₁ b₁ {a, b, c, d} := by
      refine isPathOf_of_pathE (l := [a, d, c, b]) ?_ (by ext t; simp; tauto) (by nodup_tac)
      simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
        LawfulSingleton.insert_empty_eq]
      rw [Sym2.eq_swap (a := a₁), Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := c) (b := b)]
    refine hC.not_closed_path hP (subset_union_left.trans hsub) (hsub (by simp)) ?_ H.hc₁
      (Ne.symm ha₁c₁) hb₁c₁.symm ?_
    · intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with e | e | e | e | e <;> rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals first | exact haa₁ h1.symm | exact had₁ h2.symm |>.elim | exact hca₁ h1.symm |
        exact hba₁ h1.symm | exact hda₁ h1.symm | exact haa₁ h2.symm | exact hbb₁ h2.symm |
        exact hcb₁ h2.symm | exact hab₁ h2.symm
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hac₁, Ne.symm hbc₁, Ne.symm hcc₁, Ne.symm hdc₁⟩
  have z2 : hcE w S ({s(a, a₁), s(a, b), s(b, b₁), s(c, c₁), s(c, d), s(d, d₁)} ∪
      {s(a₁, b₁)}) = 0 := by
    refine hcE_eq_zero fun C hC hsub => ?_
    have hP : IsPathOf {s(a, a₁), s(a, b), s(b, b₁)} a₁ b₁ {a, b} := by
      refine isPathOf_of_pathE (l := [a, b]) ?_ (by simp) (by nodup_tac)
      simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
        LawfulSingleton.insert_empty_eq]
      rw [Sym2.eq_swap (a := a₁)]
    refine hC.not_closed_path hP (fun p hp => hsub (mem_union_left _ (by
      simp only [mem_insert, mem_singleton] at hp ⊢; tauto))) (hsub (by simp)) ?_ H.hc
      hca₁ hcb₁ ?_
    · intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with e | e | e <;> rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals first | exact haa₁ h1.symm | exact hab₁ h2.symm | exact hba₁ h1.symm |
        exact hbb₁ h2.symm
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hac, Ne.symm hbc⟩
  -- `G`: four patterns survive
  have hG : hcW w S s(a₁, b₁) = hcE (addEdge w b₁ c₁) (sqS S a b c d) (insert s(b₁, c₁) {s(a₁, b₁)}) +
      hcE (addEdge w c₁ d₁) (sqS S a b c d) (insert s(c₁, d₁) {s(a₁, b₁)}) +
      hcE (addEdge w d₁ a₁) (sqS S a b c d) (insert s(d₁, a₁) {s(a₁, b₁)}) +
      hcE (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) (insert s(d₁, a₁) (insert s(b₁, c₁) {s(a₁, b₁)})) := by
    rw [hcW_eq_hcE, H.split, z1, z2, H.countBC hE n_bc, H.countCD hE n_cd, H.countDA hE n_da,
      H.countBCDA hE n_bc n_da]
    ring
  -- `G₁`: the copy `a₁b₁` is already there
  have hG₁ : hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(a₁, b₁) =
      hcW w (sqS S a b c d) s(a₁, b₁) +
        hcE (addEdge w c₁ d₁) (sqS S a b c d) (insert s(c₁, d₁) {s(a₁, b₁)}) := by
    have hw' : addEdge w c₁ d₁ s(a₁, b₁) ≠ 0 := by
      rw [addEdge_ne (ne_of_not_mem' (not_mem_mk ha₁c₁ ha₁d₁))]; exact hw
    rw [hcW_eq_hcE, hcW_eq_hcE, sq1W, hcE_addEdge n_cd, hcE_addEdge_of_mem (mem_singleton_self _) hw,
      addEdge_comm w a₁ b₁ c₁ d₁, hcE_addEdge_of_mem (mem_insert_of_mem (mem_singleton_self _)) hw']
  rw [hG, hG₁, hcW_eq_hcE (w := sq2W w a₁ b₁ c₁ d₁), H.split_G2 n_bc n_da, ← hcW_eq_hcE]
  ring

theorem hcW_add_two_bc (hw : w s(b₁, c₁) ≠ 0) :
    hcW w S s(b₁, c₁) + 2 * hcW w (sqS S a b c d) s(b₁, c₁) =
      hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(b₁, c₁) +
        hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(b₁, c₁) := by
  have := H.rotate.hcW_add_two_ab hw
  rw [sqS_rotate] at this
  rw [this, sq1W, sq2W, sq1W, sq2W, addEdge_comm w c₁ d₁ a₁ b₁]
  ring

theorem hcW_add_two_cd (hw : w s(c₁, d₁) ≠ 0) :
    hcW w S s(c₁, d₁) + 2 * hcW w (sqS S a b c d) s(c₁, d₁) =
      hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(c₁, d₁) +
        hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(c₁, d₁) := by
  have := H.rotate.rotate.hcW_add_two_ab hw
  rw [sqS_rotate, sqS_rotate] at this
  rw [this, sq1W, sq2W, sq1W, sq2W, addEdge_comm w c₁ d₁ a₁ b₁, addEdge_comm w d₁ a₁ b₁ c₁]

theorem hcW_add_two_da (hw : w s(d₁, a₁) ≠ 0) :
    hcW w S s(d₁, a₁) + 2 * hcW w (sqS S a b c d) s(d₁, a₁) =
      hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(d₁, a₁) +
        hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) s(d₁, a₁) := by
  have := H.rotate.rotate.rotate.hcW_add_two_ab hw
  rw [sqS_rotate, sqS_rotate, sqS_rotate] at this
  rw [this, sq1W, sq2W, sq1W, sq2W, addEdge_comm w d₁ a₁ b₁ c₁]
  ring

end Sq5cHyp

theorem hcW_eq_zero_of_w {S : Finset V} {e : Sym2 V} (he : w e = 0) : hcW w S e = 0 := by
  rw [hcW_eq_hcE]
  exact hcE_eq_zero fun C hC hE => (mem_edges.1 (hC.subset (hE (mem_singleton_self e)))).2.1 he

namespace Sq5cHyp

variable {a b c d a₁ b₁ c₁ d₁ : V} (H : Sq5cHyp w S a b c d a₁ b₁ c₁ d₁)
include H

/-- **Lemma 5c** (`proof.md` Part B, Step 5c(i)), for every pinned pair `e` off `Q`, including the
port pairs: `h(G, e) ≤ h(G₁, e) + h(G₂, e)`; at a leg see `hcW_aa₁` etc. -/
theorem hcW_le_off {e : Sym2 V} (ha : a ∉ e) (hb : b ∉ e) (hc : c ∉ e) (hd : d ∉ e) :
    hcW w S e ≤ hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) e +
      hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) e := by
  by_cases hw : w e = 0
  · rw [hcW_eq_zero_of_w hw]; exact Nat.zero_le _
  by_cases h1 : e = s(a₁, b₁)
  · subst h1; have := H.hcW_add_two_ab hw; omega
  by_cases h2 : e = s(b₁, c₁)
  · subst h2; have := H.hcW_add_two_bc hw; omega
  by_cases h3 : e = s(c₁, d₁)
  · subst h3; have := H.hcW_add_two_cd hw; omega
  by_cases h4 : e = s(d₁, a₁)
  · subst h4; have := H.hcW_add_two_da hw; omega
  exact H.hcW_le ha hb hc hd h1 h2 h3 h4

end Sq5cHyp

end Eppstein
