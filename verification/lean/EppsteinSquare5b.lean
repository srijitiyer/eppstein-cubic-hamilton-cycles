import EppsteinTriangle

/-!
# Lemma 5b (exact)

`proof.md` Part B, Step 5b. Let `Q = abcd` be a 4-cycle whose opposite vertices `a, c` share their
third neighbour `z` (the paper's `w`), with third neighbours `b₁` of `b`, `d₁` of `d` and `z₂` of `z`;
the eight vertices are distinct and all edges near `Q` are single. Put `R = {a, b, c, d, z}` and
`G' = G - {a, b, c, d} + zb₁ + zd₁` (`sqW w z b₁ d₁`), so that `z` keeps its edge `zz₂`.

A Hamilton cycle of `G` crosses `R` along one of six Hamilton paths of `G[R]`, two for each pair of
legs:
* `{bb₁, dd₁}`: `b₁ b a z c d d₁` and `b₁ b c z a d d₁`;
* `{zz₂, dd₁}`: `z₂ z a b c d d₁` and `z₂ z c b a d d₁`;
* `{zz₂, bb₁}`: `z₂ z a d c b b₁` and `z₂ z c d a b b₁`;

and a Hamilton cycle of `G'` passes `z` along `b₁ z d₁`, `z₂ z d₁` or `z₂ z b₁`. Each of the six
patterns is swapped for the pattern of its pair. So every Hamilton cycle of `G'` comes from exactly
two of `G`:

* `hcE_eq_outside`: `hcE G E = 2 · hcE G' E` for pinned pairs away from `R`; in particular
  `hcTot_eq` (`h(G) = 2h(G')`) and `hcW_eq_outside` (`h(G, e) = 2h(G', e)`);
* **Lemma 5b**, the pinned table: `h(G, zz₂) = 2h(G', zz₂)`, `h(G, bb₁) = 2h(G', zb₁)`,
  `h(G, dd₁) = 2h(G', zd₁)`, and `h(G, az) = h(G, cz) = h(G', zb₁) + h(G', zd₁)`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- The local logic of Lemma 5b: the degree conditions at `a, b, c, d, z` leave exactly one of the
six patterns. -/
theorem logic5b {AB BC CD AD AZ CZ BB DD ZZ : Prop}
    (ta : Two3 AB AD AZ) (tb : Two3 AB BC BB) (tc : Two3 BC CD CZ) (td : Two3 AD CD DD)
    (tz : Two3 AZ CZ ZZ) :
    One6 (BB ∧ AB ∧ AZ ∧ CZ ∧ CD ∧ DD) (BB ∧ BC ∧ CZ ∧ AZ ∧ AD ∧ DD)
      (ZZ ∧ AZ ∧ AB ∧ BC ∧ CD ∧ DD) (ZZ ∧ CZ ∧ BC ∧ AB ∧ AD ∧ DD)
      (ZZ ∧ AZ ∧ AD ∧ CD ∧ BC ∧ BB) (ZZ ∧ CZ ∧ CD ∧ AD ∧ AB ∧ BB) := by
  unfold Two3 at ta tb tc td tz
  unfold One6
  rcases tz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  rcases tb with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
  rcases td with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ <;>
  rcases ta with ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ <;>
  rcases tc with ⟨h13, h14, h15⟩ | ⟨h13, h14, h15⟩ | ⟨h13, h14, h15⟩ <;>
  simp_all

/-- The data of Step 5b. -/
structure Sq5bHyp (w : Sym2 V → ℕ) (S : Finset V) (a b c d z b₁ d₁ z₂ : V) : Prop where
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  hd : d ∈ S
  hz : z ∈ S
  hb₁ : b₁ ∈ S
  hd₁ : d₁ ∈ S
  hz₂ : z₂ ∈ S
  nodup : [a, b, c, d, z, b₁, d₁, z₂].Nodup
  na : nbrs w S a = {b, d, z}
  nb : nbrs w S b = {a, c, b₁}
  nc : nbrs w S c = {b, d, z}
  ndd : nbrs w S d = {a, c, d₁}
  nz : nbrs w S z = {a, c, z₂}
  wab : w s(a, b) = 1
  wbc : w s(b, c) = 1
  wcd : w s(c, d) = 1
  wad : w s(a, d) = 1
  waz : w s(a, z) = 1
  wcz : w s(c, z) = 1
  wbb : w s(b, b₁) = 1
  wdd : w s(d, d₁) = 1
  wzz : w s(z, z₂) = 1

/-- The multiplicities of `G'`: `z` joined to `b₁` and `d₁`. -/
def sqW (w : Sym2 V → ℕ) (z b₁ d₁ : V) : Sym2 V → ℕ := addEdge (addEdge w z b₁) z d₁

/-- The four deleted vertices removed. -/
def sqS (S : Finset V) (a b c d : V) : Finset V := (((S.erase a).erase b).erase c).erase d

/-- The outside of `R = {a, b, c, d, z}`. -/
def sqO (S : Finset V) (a b c d z : V) : Finset V := (sqS S a b c d).erase z

theorem mem_sqS {S : Finset V} {a b c d t : V} :
    t ∈ sqS S a b c d ↔ t ∈ S ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d := by
  simp only [sqS, mem_erase]
  tauto

theorem mem_sqO {S : Finset V} {a b c d z t : V} :
    t ∈ sqO S a b c d z ↔ t ∈ S ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d ∧ t ≠ z := by
  simp only [sqO, mem_erase, mem_sqS]
  tauto

namespace Sq5bHyp

variable {a b c d z b₁ d₁ z₂ : V} (H : Sq5bHyp w S a b c d z b₁ d₁ z₂)
include H

theorem dist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ z ∧ a ≠ b₁ ∧ a ≠ d₁ ∧ a ≠ z₂ ∧
    b ≠ c ∧ b ≠ d ∧ b ≠ z ∧ b ≠ b₁ ∧ b ≠ d₁ ∧ b ≠ z₂ ∧
    c ≠ d ∧ c ≠ z ∧ c ≠ b₁ ∧ c ≠ d₁ ∧ c ≠ z₂ ∧
    d ≠ z ∧ d ≠ b₁ ∧ d ≠ d₁ ∧ d ≠ z₂ ∧ z ≠ b₁ ∧ z ≠ d₁ ∧ z ≠ z₂ ∧ b₁ ≠ d₁ ∧ b₁ ≠ z₂ ∧
    d₁ ≠ z₂ := by
  have := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil,
    and_true] at this
  tauto

/-! ### Vertex sets -/

theorem O_union : sqO S a b c d z ∪ {a, b, c, d, z} = S := by
  ext t
  simp only [mem_union, mem_sqO, mem_insert, mem_singleton]
  constructor
  · rintro (⟨h, -⟩ | rfl | rfl | rfl | rfl | rfl)
    exacts [h, H.ha, H.hb, H.hc, H.hd, H.hz]
  · intro ht
    by_cases h1 : t = a; · exact Or.inr (Or.inl h1)
    by_cases h2 : t = b; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : t = c; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : t = d; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    by_cases h5 : t = z; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
    exact Or.inl ⟨ht, h1, h2, h3, h4, h5⟩

theorem O_union' : sqO S a b c d z ∪ {z} = sqS S a b c d := by
  obtain ⟨-, -, -, haz, -, -, -, -, -, hbz, -, -, -, -, hcz, -, -, -, hdz, -, -, -, -, -, -, -, -,
    -⟩ := H.dist
  ext t
  simp only [mem_union, mem_sqO, mem_singleton, mem_sqS]
  constructor
  · rintro (⟨h, h1, h2, h3, h4, -⟩ | rfl)
    · exact ⟨h, h1, h2, h3, h4⟩
    · exact ⟨H.hz, Ne.symm haz, Ne.symm hbz, Ne.symm hcz, Ne.symm hdz⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    by_cases h5 : t = z
    · exact Or.inr h5
    · exact Or.inl ⟨h, h1, h2, h3, h4, h5⟩

theorem disj_O : Disjoint (sqO S a b c d z) {a, b, c, d, z} := by
  rw [disjoint_left]
  intro t ht ht'
  rw [mem_sqO] at ht
  simp only [mem_insert, mem_singleton] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  exacts [ht.2.1 rfl, ht.2.2.1 rfl, ht.2.2.2.1 rfl, ht.2.2.2.2.1 rfl, ht.2.2.2.2.2 rfl]

theorem disj_O' : Disjoint (sqO S a b c d z) {z} := by
  rw [disjoint_left]
  intro t ht ht'
  rw [mem_singleton] at ht'
  exact (mem_sqO.1 ht).2.2.2.2.2 ht'

theorem b₁_O : b₁ ∈ sqO S a b c d z := by
  obtain ⟨-, -, -, -, hab₁, -, -, -, -, -, hbb₁, -, -, -, -, hcb₁, -, -, -, hdb₁, -, -, hzb₁, -, -,
    -, -, -⟩ := H.dist
  exact mem_sqO.2 ⟨H.hb₁, Ne.symm hab₁, Ne.symm hbb₁, Ne.symm hcb₁, Ne.symm hdb₁, Ne.symm hzb₁⟩

theorem d₁_O : d₁ ∈ sqO S a b c d z := by
  obtain ⟨-, -, -, -, -, had₁, -, -, -, -, -, hbd₁, -, -, -, -, hcd₁, -, -, -, hdd₁, -, -, hzd₁, -,
    -, -, -⟩ := H.dist
  exact mem_sqO.2 ⟨H.hd₁, Ne.symm had₁, Ne.symm hbd₁, Ne.symm hcd₁, Ne.symm hdd₁, Ne.symm hzd₁⟩

theorem z₂_O : z₂ ∈ sqO S a b c d z := by
  obtain ⟨-, -, -, -, -, -, haz₂, -, -, -, -, -, hbz₂, -, -, -, -, hcz₂, -, -, -, hdz₂, -, -, hzz₂,
    -, -, -⟩ := H.dist
  exact mem_sqO.2 ⟨H.hz₂, Ne.symm haz₂, Ne.symm hbz₂, Ne.symm hcz₂, Ne.symm hdz₂, Ne.symm hzz₂⟩

/-! ### Weights and edges -/

theorem w_zb₁ : w s(z, b₁) = 0 := by
  obtain ⟨-, -, -, -, hab₁, -, -, -, -, -, -, -, -, -, -, hcb₁, -, -, -, -, -, -, hzb₁, -, -, -,
    hb₁z₂, -⟩ := H.dist
  by_contra hne
  have : b₁ ∈ nbrs w S z := mem_nbrs.2 ⟨Ne.symm hzb₁, H.hb₁, hne⟩
  rw [H.nz] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl
  exacts [hab₁ rfl, hcb₁ rfl, hb₁z₂ rfl]

theorem w_zd₁ : w s(z, d₁) = 0 := by
  obtain ⟨-, -, -, -, -, had₁, -, -, -, -, -, -, -, -, -, -, hcd₁, -, -, -, -, -, -, hzd₁, -, -, -,
    hd₁z₂⟩ := H.dist
  by_contra hne
  have : d₁ ∈ nbrs w S z := mem_nbrs.2 ⟨Ne.symm hzd₁, H.hd₁, hne⟩
  rw [H.nz] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl
  exacts [had₁ rfl, hcd₁ rfl, hd₁z₂ rfl]

theorem sqW_zb₁ : sqW w z b₁ d₁ s(z, b₁) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb₁d₁, -,
    -⟩ := H.dist
  rw [sqW, addEdge_ne (fun e => hb₁d₁ (Sym2.congr_right.1 e)), addEdge_self, H.w_zb₁]

theorem sqW_zd₁ : sqW w z b₁ d₁ s(z, d₁) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb₁d₁, -,
    -⟩ := H.dist
  rw [sqW, addEdge_self, addEdge_ne (fun e => hb₁d₁ (Sym2.congr_right.1 e).symm), H.w_zd₁]

theorem sqW_zz₂ : sqW w z b₁ d₁ s(z, z₂) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb₁z₂,
    hd₁z₂⟩ := H.dist
  rw [sqW, addEdge_ne (fun e => hd₁z₂ (Sym2.congr_right.1 e).symm),
    addEdge_ne (fun e => hb₁z₂ (Sym2.congr_right.1 e).symm), H.wzz]

theorem sqW_out {p : Sym2 V} (hp : ∀ t ∈ p, t ∈ sqO S a b c d z) : sqW w z b₁ d₁ p = w p := by
  have hz : z ∉ p := fun h => (mem_sqO.1 (hp z h)).2.2.2.2.2 rfl
  rw [sqW, addEdge_ne (fun e => hz (by rw [e]; exact Sym2.mem_mk_left _ _)),
    addEdge_ne (fun e => hz (by rw [e]; exact Sym2.mem_mk_left _ _))]

/-- The edges at `z` in `G'` go to `b₁`, `d₁` and `z₂`. -/
theorem edges_z {t : V} (ht : s(z, t) ∈ edges (sqW w z b₁ d₁) (sqS S a b c d)) :
    t = z₂ ∨ t = b₁ ∨ t = d₁ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzb₁, hzd₁, -, -, -,
    -⟩ := H.dist
  rw [sqS, mem_edges_erase, mem_edges_erase, mem_edges_erase, mem_edges_erase] at ht
  obtain ⟨⟨⟨⟨ht, ha⟩, hb⟩, hc⟩, hd⟩ := ht
  rw [sqW, mem_edges_addEdge hzd₁ H.hz H.hd₁, mem_edges_addEdge hzb₁ H.hz H.hb₁] at ht
  rcases ht with (ht | ht) | ht
  · obtain ⟨-, htS, hw, hzt⟩ := mk_mem_edges.1 ht
    have : t ∈ nbrs w S z := mem_nbrs.2 ⟨Ne.symm hzt, htS, hw⟩
    rw [H.nz] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact absurd (Sym2.mem_mk_right _ _) ha
    · exact absurd (Sym2.mem_mk_right _ _) hc
    · exact Or.inl rfl
  · exact Or.inr (Or.inl (Sym2.congr_right.1 ht))
  · exact Or.inr (Or.inr (Sym2.congr_right.1 ht))

theorem edge_G {x y : V} (hx : x ∈ S) (hy : y ∈ nbrs w S x) :
    s(x, y) ∈ edges w (sqO S a b c d z ∪ {a, b, c, d, z}) := by
  rw [H.O_union]; exact mem_edges_of_nbrs hx hy

theorem eab : s(a, b) ∈ edges w S := mem_edges_of_nbrs H.ha (by rw [H.na]; simp)
theorem ebc : s(b, c) ∈ edges w S := mem_edges_of_nbrs H.hb (by rw [H.nb]; simp)
theorem ecd : s(c, d) ∈ edges w S := mem_edges_of_nbrs H.hc (by rw [H.nc]; simp)
theorem ead : s(a, d) ∈ edges w S := mem_edges_of_nbrs H.ha (by rw [H.na]; simp)
theorem eaz : s(a, z) ∈ edges w S := mem_edges_of_nbrs H.ha (by rw [H.na]; simp)
theorem ecz : s(c, z) ∈ edges w S := mem_edges_of_nbrs H.hc (by rw [H.nc]; simp)
theorem ebb : s(b, b₁) ∈ edges w S := mem_edges_of_nbrs H.hb (by rw [H.nb]; simp)
theorem edd : s(d, d₁) ∈ edges w S := mem_edges_of_nbrs H.hd (by rw [H.ndd]; simp)
theorem ezz : s(z, z₂) ∈ edges w S := mem_edges_of_nbrs H.hz (by rw [H.nz]; simp)

theorem edges6 {p₁ p₂ p₃ p₄ p₅ p₆ : Sym2 V} (h₁ : p₁ ∈ edges w S) (h₂ : p₂ ∈ edges w S)
    (h₃ : p₃ ∈ edges w S) (h₄ : p₄ ∈ edges w S) (h₅ : p₅ ∈ edges w S) (h₆ : p₆ ∈ edges w S) :
    ∀ p ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset (Sym2 V)),
      p ∈ edges w (sqO S a b c d z ∪ {a, b, c, d, z}) := by
  intro p hp
  rw [H.O_union]
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem edge_G' {t : V} (ht : t ∈ sqS S a b c d) (hzt : z ≠ t) (hw : sqW w z b₁ d₁ s(z, t) = 1) :
    s(z, t) ∈ edges (sqW w z b₁ d₁) (sqO S a b c d z ∪ {z}) := by
  obtain ⟨-, -, -, haz, -, -, -, -, -, hbz, -, -, -, -, hcz, -, -, -, hdz, -, -, -, -, -, -, -, -,
    -⟩ := H.dist
  rw [H.O_union']
  exact mk_mem_edges.2 ⟨mem_sqS.2 ⟨H.hz, Ne.symm haz, Ne.symm hbz, Ne.symm hcz, Ne.symm hdz⟩, ht,
    by omega, hzt⟩

theorem b₁_S' : b₁ ∈ sqS S a b c d := by
  obtain ⟨-, -, -, -, hab₁, -, -, -, -, -, hbb₁, -, -, -, -, hcb₁, -, -, -, hdb₁, -, -, -, -, -,
    -, -, -⟩ := H.dist
  exact mem_sqS.2 ⟨H.hb₁, Ne.symm hab₁, Ne.symm hbb₁, Ne.symm hcb₁, Ne.symm hdb₁⟩

theorem d₁_S' : d₁ ∈ sqS S a b c d := by
  obtain ⟨-, -, -, -, -, had₁, -, -, -, -, -, hbd₁, -, -, -, -, hcd₁, -, -, -, hdd₁, -, -, -, -,
    -, -, -⟩ := H.dist
  exact mem_sqS.2 ⟨H.hd₁, Ne.symm had₁, Ne.symm hbd₁, Ne.symm hcd₁, Ne.symm hdd₁⟩

theorem z₂_S' : z₂ ∈ sqS S a b c d := by
  obtain ⟨-, -, -, -, -, -, haz₂, -, -, -, -, -, hbz₂, -, -, -, -, hcz₂, -, -, -, hdz₂, -, -, -,
    -, -, -⟩ := H.dist
  exact mem_sqS.2 ⟨H.hz₂, Ne.symm haz₂, Ne.symm hbz₂, Ne.symm hcz₂, Ne.symm hdz₂⟩

/-! ### The patterns -/

theorem R_eq {l : List V} (hl : ∀ t, t ∈ l ↔ t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = z) :
    l.toFinset = {a, b, c, d, z} := by
  ext t
  simp only [List.mem_toFinset, hl, mem_insert, mem_singleton]

theorem path' {x y : V} (hx : x ≠ z) (hy : y ≠ z) (hxy : x ≠ y) :
    IsPathOf {s(z, x), s(z, y)} x y {z} := by
  refine isPathOf_of_pathE (l := [z]) ?_ (by simp) ?_
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := x)]
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, List.nodup_nil, not_or]
    exact ⟨⟨hx, hxy, not_false⟩, ⟨Ne.symm hy, not_false⟩, not_false, trivial⟩

/-- A swap of `G` into `G'` with interiors `R` and `{z}`. -/
theorem swap {P P' : Finset (Sym2 V)} {x y : V}
    (hP : IsPathOf P x y {a, b, c, d, z}) (hP' : IsPathOf P' x y {z})
    (hx : x ∈ sqO S a b c d z) (hy : y ∈ sqO S a b c d z)
    (hPe : ∀ p ∈ P, p ∈ edges w (sqO S a b c d z ∪ {a, b, c, d, z}))
    (hP'e : ∀ p ∈ P', p ∈ edges (sqW w z b₁ d₁) (sqO S a b c d z ∪ {z})) :
    SwapHyp w (sqW w z b₁ d₁) (sqO S a b c d z) {a, b, c, d, z} {z} P P' x y :=
  ⟨hP, hP', H.disj_O, H.disj_O', hx, hy, hPe, hP'e, fun p hp _ _ => H.sqW_out hp⟩

theorem swap_count {P P' : Finset (Sym2 V)} {x y : V}
    (Hs : SwapHyp w (sqW w z b₁ d₁) (sqO S a b c d z) {a, b, c, d, z} {z} P P' x y)
    {E : Finset (Sym2 V)} (hEP : Disjoint E P) (hEP' : Disjoint E P') :
    hcE w S (P ∪ E) = hcE (sqW w z b₁ d₁) (sqS S a b c d) (P' ∪ E) := by
  have := Hs.hcE_eq (Hs.disj_of_nonempty (singleton_nonempty z))
    (Hs.symm.disj_of_nonempty (insert_nonempty _ _)) hEP hEP'
  rwa [H.O_union, H.O_union'] at this

theorem P'bd_path : IsPathOf {s(z, b₁), s(z, d₁)} b₁ d₁ {z} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzb₁, hzd₁, -, hb₁d₁,
    -, -⟩ := H.dist
  exact H.path' (Ne.symm hzb₁) (Ne.symm hzd₁) hb₁d₁

theorem P'zd_path : IsPathOf {s(z, z₂), s(z, d₁)} z₂ d₁ {z} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzd₁, hzz₂, -, -,
    hd₁z₂⟩ := H.dist
  exact H.path' (Ne.symm hzz₂) (Ne.symm hzd₁) (Ne.symm hd₁z₂)

theorem P'zb_path : IsPathOf {s(z, z₂), s(z, b₁)} z₂ b₁ {z} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzb₁, -, hzz₂, -,
    hb₁z₂, -⟩ := H.dist
  exact H.path' (Ne.symm hzz₂) (Ne.symm hzb₁) (Ne.symm hb₁z₂)

theorem P'bd_e : ∀ p ∈ ({s(z, b₁), s(z, d₁)} : Finset (Sym2 V)),
    p ∈ edges (sqW w z b₁ d₁) (sqO S a b c d z ∪ {z}) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzb₁, hzd₁, -, -, -,
    -⟩ := H.dist
  intro p hp; simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact H.edge_G' H.b₁_S' hzb₁ H.sqW_zb₁
  · exact H.edge_G' H.d₁_S' hzd₁ H.sqW_zd₁

theorem P'zd_e : ∀ p ∈ ({s(z, z₂), s(z, d₁)} : Finset (Sym2 V)),
    p ∈ edges (sqW w z b₁ d₁) (sqO S a b c d z ∪ {z}) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzd₁, hzz₂, -, -,
    -⟩ := H.dist
  intro p hp; simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact H.edge_G' H.z₂_S' hzz₂ H.sqW_zz₂
  · exact H.edge_G' H.d₁_S' hzd₁ H.sqW_zd₁

theorem P'zb_e : ∀ p ∈ ({s(z, z₂), s(z, b₁)} : Finset (Sym2 V)),
    p ∈ edges (sqW w z b₁ d₁) (sqO S a b c d z ∪ {z}) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzb₁, -, hzz₂, -, -,
    -⟩ := H.dist
  intro p hp; simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact H.edge_G' H.z₂_S' hzz₂ H.sqW_zz₂
  · exact H.edge_G' H.b₁_S' hzb₁ H.sqW_zb₁

/-- Pattern 1: `b₁ b a z c d d₁`. -/
theorem swap1 : SwapHyp w (sqW w z b₁ d₁) (sqO S a b c d z) {a, b, c, d, z} {z}
    {s(b, b₁), s(a, b), s(a, z), s(c, z), s(c, d), s(d, d₁)} {s(z, b₁), s(z, d₁)} b₁ d₁ := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  refine H.swap (isPathOf_of_pathE (l := [b, a, z, c, d]) ?_ (H.R_eq (by simp; tauto)) ?_)
    H.P'bd_path H.b₁_O H.d₁_O ?_ H.P'bd_e
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := b₁), Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := z) (b := c)]
  · nodup_tac
  · exact H.edges6 H.ebb H.eab H.eaz H.ecz H.ecd H.edd

/-- Pattern 2: `b₁ b c z a d d₁`. -/
theorem swap2 : SwapHyp w (sqW w z b₁ d₁) (sqO S a b c d z) {a, b, c, d, z} {z}
    {s(b, b₁), s(b, c), s(c, z), s(a, z), s(a, d), s(d, d₁)} {s(z, b₁), s(z, d₁)} b₁ d₁ := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  refine H.swap (isPathOf_of_pathE (l := [b, c, z, a, d]) ?_ (H.R_eq (by simp; tauto)) ?_)
    H.P'bd_path H.b₁_O H.d₁_O ?_ H.P'bd_e
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := b₁), Sym2.eq_swap (a := z) (b := a)]
  · nodup_tac
  · exact H.edges6 H.ebb H.ebc H.ecz H.eaz H.ead H.edd

/-- Pattern 3: `z₂ z a b c d d₁`. -/
theorem swap3 : SwapHyp w (sqW w z b₁ d₁) (sqO S a b c d z) {a, b, c, d, z} {z}
    {s(z, z₂), s(a, z), s(a, b), s(b, c), s(c, d), s(d, d₁)} {s(z, z₂), s(z, d₁)} z₂ d₁ := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  refine H.swap (isPathOf_of_pathE (l := [z, a, b, c, d]) ?_ (H.R_eq (by simp; tauto)) ?_)
    H.P'zd_path H.z₂_O H.d₁_O ?_ H.P'zd_e
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := z₂), Sym2.eq_swap (a := z) (b := a)]
  · nodup_tac
  · exact H.edges6 H.ezz H.eaz H.eab H.ebc H.ecd H.edd

/-- Pattern 4: `z₂ z c b a d d₁`. -/
theorem swap4 : SwapHyp w (sqW w z b₁ d₁) (sqO S a b c d z) {a, b, c, d, z} {z}
    {s(z, z₂), s(c, z), s(b, c), s(a, b), s(a, d), s(d, d₁)} {s(z, z₂), s(z, d₁)} z₂ d₁ := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  refine H.swap (isPathOf_of_pathE (l := [z, c, b, a, d]) ?_ (H.R_eq (by simp; tauto)) ?_)
    H.P'zd_path H.z₂_O H.d₁_O ?_ H.P'zd_e
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := z₂), Sym2.eq_swap (a := z) (b := c), Sym2.eq_swap (a := c) (b := b),
      Sym2.eq_swap (a := b) (b := a)]
  · nodup_tac
  · exact H.edges6 H.ezz H.ecz H.ebc H.eab H.ead H.edd

/-- Pattern 5: `z₂ z a d c b b₁`. -/
theorem swap5 : SwapHyp w (sqW w z b₁ d₁) (sqO S a b c d z) {a, b, c, d, z} {z}
    {s(z, z₂), s(a, z), s(a, d), s(c, d), s(b, c), s(b, b₁)} {s(z, z₂), s(z, b₁)} z₂ b₁ := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  refine H.swap (isPathOf_of_pathE (l := [z, a, d, c, b]) ?_ (H.R_eq (by simp; tauto)) ?_)
    H.P'zb_path H.z₂_O H.b₁_O ?_ H.P'zb_e
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := z₂), Sym2.eq_swap (a := z) (b := a), Sym2.eq_swap (a := d) (b := c),
      Sym2.eq_swap (a := c) (b := b)]
  · nodup_tac
  · exact H.edges6 H.ezz H.eaz H.ead H.ecd H.ebc H.ebb

/-- Pattern 6: `z₂ z c d a b b₁`. -/
theorem swap6 : SwapHyp w (sqW w z b₁ d₁) (sqO S a b c d z) {a, b, c, d, z} {z}
    {s(z, z₂), s(c, z), s(c, d), s(a, d), s(a, b), s(b, b₁)} {s(z, z₂), s(z, b₁)} z₂ b₁ := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  refine H.swap (isPathOf_of_pathE (l := [z, c, d, a, b]) ?_ (H.R_eq (by simp; tauto)) ?_)
    H.P'zb_path H.z₂_O H.b₁_O ?_ H.P'zb_e
  · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := z₂), Sym2.eq_swap (a := z) (b := c), Sym2.eq_swap (a := d) (b := a)]
  · nodup_tac
  · exact H.edges6 H.ezz H.ecz H.ecd H.ead H.eab H.ebb

/-! ### Exactly one pattern -/

theorem exactly_one_G {C : Finset (Sym2 V)} (hC : IsHC w S C) :
    One6 ({s(b, b₁), s(a, b), s(a, z), s(c, z), s(c, d), s(d, d₁)} ⊆ C)
      ({s(b, b₁), s(b, c), s(c, z), s(a, z), s(a, d), s(d, d₁)} ⊆ C)
      ({s(z, z₂), s(a, z), s(a, b), s(b, c), s(c, d), s(d, d₁)} ⊆ C)
      ({s(z, z₂), s(c, z), s(b, c), s(a, b), s(a, d), s(d, d₁)} ⊆ C)
      ({s(z, z₂), s(a, z), s(a, d), s(c, d), s(b, c), s(b, b₁)} ⊆ C)
      ({s(z, z₂), s(c, z), s(c, d), s(a, d), s(a, b), s(b, b₁)} ⊆ C) := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  have ta := hC.two_of_three H.ha H.na hbd hbz hdz
  have tb := hC.two_of_three H.hb H.nb hac hab₁ hcb₁
  have tc := hC.two_of_three H.hc H.nc hbd hbz hdz
  have td := hC.two_of_three H.hd H.ndd hac had₁ hcd₁
  have tz := hC.two_of_three H.hz H.nz hac haz₂ hcz₂
  rw [Sym2.eq_swap (a := b) (b := a)] at tb
  rw [Sym2.eq_swap (a := c) (b := b)] at tc
  rw [Sym2.eq_swap (a := d) (b := a), Sym2.eq_swap (a := d) (b := c)] at td
  rw [Sym2.eq_swap (a := z) (b := a), Sym2.eq_swap (a := z) (b := c)] at tz
  simp only [insert_subset_iff, singleton_subset_iff]
  exact logic5b ta tb tc td tz

theorem exactly_one_G' {C : Finset (Sym2 V)} (hC : IsHC (sqW w z b₁ d₁) (sqS S a b c d) C) :
    ({s(z, b₁), s(z, d₁)} ⊆ C ∧ ¬ {s(z, z₂), s(z, d₁)} ⊆ C ∧ ¬ {s(z, z₂), s(z, b₁)} ⊆ C) ∨
      (¬ {s(z, b₁), s(z, d₁)} ⊆ C ∧ {s(z, z₂), s(z, d₁)} ⊆ C ∧ ¬ {s(z, z₂), s(z, b₁)} ⊆ C) ∨
      (¬ {s(z, b₁), s(z, d₁)} ⊆ C ∧ ¬ {s(z, z₂), s(z, d₁)} ⊆ C ∧ {s(z, z₂), s(z, b₁)} ⊆ C) := by
  obtain ⟨-, -, -, haz, -, -, -, -, -, hbz, -, -, -, -, hcz, -, -, -, hdz, -, -, -, -, -, -, hb₁d₁,
    hb₁z₂, hd₁z₂⟩ := H.dist
  have hzS : z ∈ sqS S a b c d := mem_sqS.2 ⟨H.hz, Ne.symm haz, Ne.symm hbz, Ne.symm hcz,
    Ne.symm hdz⟩
  have t := hC.two_of_three' hzS (fun t ht => H.edges_z ht) (Ne.symm hb₁z₂) (Ne.symm hd₁z₂) hb₁d₁
  simp only [insert_subset_iff, singleton_subset_iff]
  exact three_logic t

/-! ### Unit weights -/

theorem unit6 {p₁ p₂ p₃ p₄ p₅ p₆ : Sym2 V} (h₁ : w p₁ = 1) (h₂ : w p₂ = 1) (h₃ : w p₃ = 1)
    (h₄ : w p₄ = 1) (h₅ : w p₅ = 1) (h₆ : w p₆ = 1) :
    ∀ p ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset (Sym2 V)), w p = 1 := by
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem unit2' {x y : V} (hx : sqW w z b₁ d₁ s(z, x) = 1) (hy : sqW w z b₁ d₁ s(z, y) = 1) :
    ∀ p ∈ ({s(z, x), s(z, y)} : Finset (Sym2 V)), sqW w z b₁ d₁ p = 1 := by
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption

theorem split_G (E : Finset (Sym2 V)) : hcE w S E =
    hcE w S ({s(b, b₁), s(a, b), s(a, z), s(c, z), s(c, d), s(d, d₁)} ∪ E) +
    hcE w S ({s(b, b₁), s(b, c), s(c, z), s(a, z), s(a, d), s(d, d₁)} ∪ E) +
    hcE w S ({s(z, z₂), s(a, z), s(a, b), s(b, c), s(c, d), s(d, d₁)} ∪ E) +
    hcE w S ({s(z, z₂), s(c, z), s(b, c), s(a, b), s(a, d), s(d, d₁)} ∪ E) +
    hcE w S ({s(z, z₂), s(a, z), s(a, d), s(c, d), s(b, c), s(b, b₁)} ∪ E) +
    hcE w S ({s(z, z₂), s(c, z), s(c, d), s(a, d), s(a, b), s(b, b₁)} ∪ E) :=
  hcE_split6_unit E _ _ _ _ _ _ (fun C hC _ => H.exactly_one_G hC)
    (H.unit6 H.wbb H.wab H.waz H.wcz H.wcd H.wdd) (H.unit6 H.wbb H.wbc H.wcz H.waz H.wad H.wdd)
    (H.unit6 H.wzz H.waz H.wab H.wbc H.wcd H.wdd) (H.unit6 H.wzz H.wcz H.wbc H.wab H.wad H.wdd)
    (H.unit6 H.wzz H.waz H.wad H.wcd H.wbc H.wbb) (H.unit6 H.wzz H.wcz H.wcd H.wad H.wab H.wbb)

theorem split_G' (E : Finset (Sym2 V)) : hcE (sqW w z b₁ d₁) (sqS S a b c d) E =
    hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, b₁), s(z, d₁)} ∪ E) +
    hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, z₂), s(z, d₁)} ∪ E) +
    hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, z₂), s(z, b₁)} ∪ E) :=
  hcE_split3_unit E _ _ _ (fun C hC _ => H.exactly_one_G' hC)
    (H.unit2' H.sqW_zb₁ H.sqW_zd₁) (H.unit2' H.sqW_zz₂ H.sqW_zd₁) (H.unit2' H.sqW_zz₂ H.sqW_zb₁)

/-! ### The six pattern counts -/

theorem count {P P' : Finset (Sym2 V)} {x y : V}
    (Hs : SwapHyp w (sqW w z b₁ d₁) (sqO S a b c d z) {a, b, c, d, z} {z} P P' x y) :
    hcE w S P = hcE (sqW w z b₁ d₁) (sqS S a b c d) P' := by
  have := H.swap_count Hs (E := ∅) (disjoint_empty_left _) (disjoint_empty_left _)
  rwa [union_empty, union_empty] at this

theorem avoidR {E P : Finset (Sym2 V)}
    (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p ∧ z ∉ p)
    (hP : ∀ q ∈ P, a ∈ q ∨ b ∈ q ∨ c ∈ q ∨ d ∈ q ∨ z ∈ q) : Disjoint E P := by
  rw [disjoint_left]
  intro p hpE hpP
  obtain ⟨h1, h2, h3, h4, h5⟩ := hE p hpE
  rcases hP p hpP with h | h | h | h | h
  exacts [h1 h, h2 h, h3 h, h4 h, h5 h]

theorem touch6 {p₁ p₂ p₃ p₄ p₅ p₆ : Sym2 V}
    (h₁ : a ∈ p₁ ∨ b ∈ p₁ ∨ c ∈ p₁ ∨ d ∈ p₁ ∨ z ∈ p₁)
    (h₂ : a ∈ p₂ ∨ b ∈ p₂ ∨ c ∈ p₂ ∨ d ∈ p₂ ∨ z ∈ p₂)
    (h₃ : a ∈ p₃ ∨ b ∈ p₃ ∨ c ∈ p₃ ∨ d ∈ p₃ ∨ z ∈ p₃)
    (h₄ : a ∈ p₄ ∨ b ∈ p₄ ∨ c ∈ p₄ ∨ d ∈ p₄ ∨ z ∈ p₄)
    (h₅ : a ∈ p₅ ∨ b ∈ p₅ ∨ c ∈ p₅ ∨ d ∈ p₅ ∨ z ∈ p₅)
    (h₆ : a ∈ p₆ ∨ b ∈ p₆ ∨ c ∈ p₆ ∨ d ∈ p₆ ∨ z ∈ p₆) :
    ∀ q ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset (Sym2 V)),
      a ∈ q ∨ b ∈ q ∨ c ∈ q ∨ d ∈ q ∨ z ∈ q := by
  intro q hq
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem touchz {x y : V} : ∀ q ∈ ({s(z, x), s(z, y)} : Finset (Sym2 V)),
    a ∈ q ∨ b ∈ q ∨ c ∈ q ∨ d ∈ q ∨ z ∈ q := by
  intro q hq
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl <;> simp

/-- **Lemma 5b away from `R`**: `hcE G E = 2 · hcE G' E`. -/
theorem hcE_eq_outside {E : Finset (Sym2 V)}
    (hE : ∀ p ∈ E, a ∉ p ∧ b ∉ p ∧ c ∉ p ∧ d ∉ p ∧ z ∉ p) :
    hcE w S E = 2 * hcE (sqW w z b₁ d₁) (sqS S a b c d) E := by
  have t : ∀ {x y : V}, a ∈ s(x, y) ∨ b ∈ s(x, y) ∨ c ∈ s(x, y) ∨ d ∈ s(x, y) ∨ z ∈ s(x, y) →
      a ∈ s(x, y) ∨ b ∈ s(x, y) ∨ c ∈ s(x, y) ∨ d ∈ s(x, y) ∨ z ∈ s(x, y) := id
  rw [H.split_G E, H.split_G' E,
    H.swap_count H.swap1 (H.avoidR hE (H.touch6 (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp))) (H.avoidR hE H.touchz),
    H.swap_count H.swap2 (H.avoidR hE (H.touch6 (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp))) (H.avoidR hE H.touchz),
    H.swap_count H.swap3 (H.avoidR hE (H.touch6 (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp))) (H.avoidR hE H.touchz),
    H.swap_count H.swap4 (H.avoidR hE (H.touch6 (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp))) (H.avoidR hE H.touchz),
    H.swap_count H.swap5 (H.avoidR hE (H.touch6 (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp))) (H.avoidR hE H.touchz),
    H.swap_count H.swap6 (H.avoidR hE (H.touch6 (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp))) (H.avoidR hE H.touchz)]
  ring

/-- **`h(G) = 2·h(G')`** (`proof.md` Part C, Step 5b). -/
theorem hcTot_eq : hcTot w S = 2 * hcTot (sqW w z b₁ d₁) (sqS S a b c d) := by
  rw [hcTot_eq_hcE, hcTot_eq_hcE,
    H.hcE_eq_outside (fun p hp => absurd hp (Finset.not_mem_empty p))]

/-- **Lemma 5b, `e` away from `R`**: `h(G, e) = 2·h(G', e)`. -/
theorem hcW_eq_outside {e : Sym2 V} (ha : a ∉ e) (hb : b ∉ e) (hc : c ∉ e) (hd : d ∉ e)
    (hz : z ∉ e) : hcW w S e = 2 * hcW (sqW w z b₁ d₁) (sqS S a b c d) e := by
  rw [hcW_eq_hcE, hcW_eq_hcE, H.hcE_eq_outside (fun p hp => by
    rw [mem_singleton] at hp; subst hp; exact ⟨ha, hb, hc, hd, hz⟩)]

/-! ### Lemma 5b pinned at the edges of `R` -/

/-- **Lemma 5b, `e = zz₂`**: `h(G, zz₂) = 2·h(G', zz₂)`. -/
theorem hcW_zz₂ : hcW w S s(z, z₂) = 2 * hcW (sqW w z b₁ d₁) (sqS S a b c d) s(z, z₂) := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  have z1 : hcE w S ({s(b, b₁), s(a, b), s(a, z), s(c, z), s(c, d), s(d, d₁)} ∪ {s(z, z₂)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := a) (b := c) (c := z₂) hac haz₂ hcz₂
      (by rw [Sym2.eq_swap (a := z) (b := a)]; simp) (by rw [Sym2.eq_swap (a := z) (b := c)]; simp)
      (by simp)
  have z2 : hcE w S ({s(b, b₁), s(b, c), s(c, z), s(a, z), s(a, d), s(d, d₁)} ∪ {s(z, z₂)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := a) (b := c) (c := z₂) hac haz₂ hcz₂
      (by rw [Sym2.eq_swap (a := z) (b := a)]; simp) (by rw [Sym2.eq_swap (a := z) (b := c)]; simp)
      (by simp)
  have z3 : hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, b₁), s(z, d₁)} ∪ {s(z, z₂)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := b₁) (b := d₁) (c := z₂) hb₁d₁ hb₁z₂ hd₁z₂
      (by simp) (by simp)
      (by simp)
  rw [hcW_eq_hcE, hcW_eq_hcE, H.split_G, H.split_G', z1, z2, z3,
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    H.count H.swap3, H.count H.swap4, H.count H.swap5, H.count H.swap6]
  ring

/-- **Lemma 5b, `e = bb₁`**: `h(G, bb₁) = 2·h(G', zb₁)`. -/
theorem hcW_bb₁ : hcW w S s(b, b₁) = 2 * hcW (sqW w z b₁ d₁) (sqS S a b c d) s(z, b₁) := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  have z1 : hcE w S ({s(z, z₂), s(a, z), s(a, b), s(b, c), s(c, d), s(d, d₁)} ∪ {s(b, b₁)}) = 0 :=
    hcE_eq_zero_of_three (v := b) (a := a) (b := c) (c := b₁) hac hab₁ hcb₁
      (by rw [Sym2.eq_swap (a := b) (b := a)]; simp) (by simp)
      (by simp)
  have z2 : hcE w S ({s(z, z₂), s(c, z), s(b, c), s(a, b), s(a, d), s(d, d₁)} ∪ {s(b, b₁)}) = 0 :=
    hcE_eq_zero_of_three (v := b) (a := a) (b := c) (c := b₁) hac hab₁ hcb₁
      (by rw [Sym2.eq_swap (a := b) (b := a)]; simp) (by simp)
      (by simp)
  have z3 : hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, z₂), s(z, d₁)} ∪ {s(z, b₁)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := d₁) (c := b₁) (Ne.symm hd₁z₂) (Ne.symm hb₁z₂) (Ne.symm hb₁d₁)
      (by simp) (by simp)
      (by simp)
  rw [hcW_eq_hcE, hcW_eq_hcE, H.split_G, H.split_G', z1, z2, z3,
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    H.count H.swap1, H.count H.swap2, H.count H.swap5, H.count H.swap6]
  ring

/-- **Lemma 5b, `e = dd₁`**: `h(G, dd₁) = 2·h(G', zd₁)`. -/
theorem hcW_dd₁ : hcW w S s(d, d₁) = 2 * hcW (sqW w z b₁ d₁) (sqS S a b c d) s(z, d₁) := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  have z1 : hcE w S ({s(z, z₂), s(a, z), s(a, d), s(c, d), s(b, c), s(b, b₁)} ∪ {s(d, d₁)}) = 0 :=
    hcE_eq_zero_of_three (v := d) (a := a) (b := c) (c := d₁) hac had₁ hcd₁
      (by rw [Sym2.eq_swap (a := d) (b := a)]; simp) (by rw [Sym2.eq_swap (a := d) (b := c)]; simp)
      (by simp)
  have z2 : hcE w S ({s(z, z₂), s(c, z), s(c, d), s(a, d), s(a, b), s(b, b₁)} ∪ {s(d, d₁)}) = 0 :=
    hcE_eq_zero_of_three (v := d) (a := a) (b := c) (c := d₁) hac had₁ hcd₁
      (by rw [Sym2.eq_swap (a := d) (b := a)]; simp) (by rw [Sym2.eq_swap (a := d) (b := c)]; simp)
      (by simp)
  have z3 : hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, z₂), s(z, b₁)} ∪ {s(z, d₁)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := b₁) (c := d₁) (Ne.symm hb₁z₂) (Ne.symm hd₁z₂) hb₁d₁
      (by simp) (by simp)
      (by simp)
  rw [hcW_eq_hcE, hcW_eq_hcE, H.split_G, H.split_G', z1, z2, z3,
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    H.count H.swap1, H.count H.swap2, H.count H.swap3, H.count H.swap4]
  ring

/-- **Lemma 5b, `e = az`**: `h(G, az) = h(G', zb₁) + h(G', zd₁)`. -/
theorem hcW_az : hcW w S s(a, z) = hcW (sqW w z b₁ d₁) (sqS S a b c d) s(z, b₁) +
    hcW (sqW w z b₁ d₁) (sqS S a b c d) s(z, d₁) := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  have z1 : hcE w S ({s(z, z₂), s(c, z), s(b, c), s(a, b), s(a, d), s(d, d₁)} ∪ {s(a, z)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := c) (c := a) (Ne.symm hcz₂) (Ne.symm haz₂) (Ne.symm hac)
      (by simp) (by rw [Sym2.eq_swap (a := z) (b := c)]; simp)
      (by rw [Sym2.eq_swap (a := z) (b := a)]; simp)
  have z2 : hcE w S ({s(z, z₂), s(c, z), s(c, d), s(a, d), s(a, b), s(b, b₁)} ∪ {s(a, z)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := c) (c := a) (Ne.symm hcz₂) (Ne.symm haz₂) (Ne.symm hac)
      (by simp) (by rw [Sym2.eq_swap (a := z) (b := c)]; simp)
      (by rw [Sym2.eq_swap (a := z) (b := a)]; simp)
  have z3 : hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, z₂), s(z, d₁)} ∪ {s(z, b₁)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := d₁) (c := b₁) (Ne.symm hd₁z₂) (Ne.symm hb₁z₂) (Ne.symm hb₁d₁)
      (by simp) (by simp)
      (by simp)
  have z4 : hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, z₂), s(z, b₁)} ∪ {s(z, d₁)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := b₁) (c := d₁) (Ne.symm hb₁z₂) (Ne.symm hd₁z₂) hb₁d₁
      (by simp) (by simp)
      (by simp)
  rw [hcW_eq_hcE, hcW_eq_hcE, hcW_eq_hcE, H.split_G, H.split_G' {s(z, b₁)},
    H.split_G' {s(z, d₁)}, z1, z2, z3, z4,
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    H.count H.swap1, H.count H.swap2, H.count H.swap3, H.count H.swap5]
  ring

/-- **Lemma 5b, `e = cz`**: `h(G, cz) = h(G', zb₁) + h(G', zd₁)`. -/
theorem hcW_cz : hcW w S s(c, z) = hcW (sqW w z b₁ d₁) (sqS S a b c d) s(z, b₁) +
    hcW (sqW w z b₁ d₁) (sqS S a b c d) s(z, d₁) := by
  obtain ⟨hab, hac, had, haz, hab₁, had₁, haz₂, hbc, hbd, hbz, hbb₁, hbd₁, hbz₂, hcd, hcz, hcb₁,
    hcd₁, hcz₂, hdz, hdb₁, hdd₁, hdz₂, hzb₁, hzd₁, hzz₂, hb₁d₁, hb₁z₂, hd₁z₂⟩ := H.dist
  have z1 : hcE w S ({s(z, z₂), s(a, z), s(a, b), s(b, c), s(c, d), s(d, d₁)} ∪ {s(c, z)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := a) (c := c) (Ne.symm haz₂) (Ne.symm hcz₂) hac
      (by simp) (by rw [Sym2.eq_swap (a := z) (b := a)]; simp)
      (by rw [Sym2.eq_swap (a := z) (b := c)]; simp)
  have z2 : hcE w S ({s(z, z₂), s(a, z), s(a, d), s(c, d), s(b, c), s(b, b₁)} ∪ {s(c, z)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := a) (c := c) (Ne.symm haz₂) (Ne.symm hcz₂) hac
      (by simp) (by rw [Sym2.eq_swap (a := z) (b := a)]; simp)
      (by rw [Sym2.eq_swap (a := z) (b := c)]; simp)
  have z3 : hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, z₂), s(z, d₁)} ∪ {s(z, b₁)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := d₁) (c := b₁) (Ne.symm hd₁z₂) (Ne.symm hb₁z₂) (Ne.symm hb₁d₁)
      (by simp) (by simp)
      (by simp)
  have z4 : hcE (sqW w z b₁ d₁) (sqS S a b c d) ({s(z, z₂), s(z, b₁)} ∪ {s(z, d₁)}) = 0 :=
    hcE_eq_zero_of_three (v := z) (a := z₂) (b := b₁) (c := d₁) (Ne.symm hb₁z₂) (Ne.symm hd₁z₂) hb₁d₁
      (by simp) (by simp)
      (by simp)
  rw [hcW_eq_hcE, hcW_eq_hcE, hcW_eq_hcE, H.split_G, H.split_G' {s(z, b₁)},
    H.split_G' {s(z, d₁)}, z1, z2, z3, z4,
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    hcE_union_single_of_mem (by simp), hcE_union_single_of_mem (by simp),
    H.count H.swap1, H.count H.swap2, H.count H.swap4, H.count H.swap6]
  ring

end Sq5bHyp

end Eppstein
