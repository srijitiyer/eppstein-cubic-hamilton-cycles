import EppsteinPM

/-!
# The generic Theorem B induction (Milestone 4)

Theorem B (`proof.md` Part A, paper §2), Theorem B\* (§E1) and Theorem D5 share one induction. It
has three parameters:
* the girth `g` (`5` or `7`);
* the threshold `β` (`α^{−1}`, `α^{−2}` or `0.529`);
* the exceptional set `𝓔`, here an abstract predicate `Exc w S` (for Theorem B: isomorphic to
  `K₂`, `C₆` or `J`).

This file formalizes the induction once (`thmBGen`), with the bad-child (family) cases and the
cycle case as named hypotheses (`FamHyp`).

**The configurations** of the case analysis, with their children (`H − T`) and identities:

| case | structure | children | identity |
|---|---|---|---|
| 1 | `Cfg1 w S z u` | `S \ {z,u}` | `φ = α^{−(d(u)−1)} φ(X)` (`Cfg1.phi_eq`) |
| 2 | `Cfg2 w S x y₁ y₂` | `S \ {x,y₁}`, `S \ {x,y₂}` | `φ = α^{−3}(φ(X₁) + φ(X₂))` (`Cfg2.phi_eq`) |
| 3a | `Cfg3a w S y x₁ x₂ z` | `S \ {x₁,x₂}`, `S \ {y,x₁,x₂,z}` | `φ = α^{−2}φ(X₁) + α^{−5}φ(X₂)` |
| 3b | `Cfg3b w S y x₁ x₂ x₃ z` | `S \ {x₁,x₂,x₃,z}`, `S \ {y,x₁,x₂,x₃}` | `φ = α^{−4}(φ(X₁) + φ(X₂))` |
| 3c | `Cfg3c w S y x₁ x₂ x₃ x₄` | `S \ {x₁,x₂,x₃,x₄}`, `S \ {y,x₁,x₂,x₃}` | `φ = α^{−3}φ(X₁) + α^{−4}φ(X₂)` |

Each identity is a `pm` identity (vertex expansion and forced edges, `EppsteinPM`) together with
the exact change of `k` (`kk_sdiff_pair`, `kk_sdiff_quad`).

**Case analysis** (`case1_structure`, `case2_or_case3`, `case3_structure`). In a member of the class
of even order:
* a vertex of degree at most 1 has degree exactly 1 (Case 1);
* otherwise either some vertex of degree 2 has both neighbours of degree 3 (Case 2), or every
  vertex has degree 2 (a cycle), or one of the configurations 3a, 3b, 3c occurs.

No maximal path is needed: from an edge `x₁y` between a vertex of degree 2 and one of degree 3
(which exists by connectivity), we walk at most three steps along vertices of degree 2. Girth `≥ 5`
gives `y ≠ z` and `y ≁ z` in 3a, and `y ≠ z` in 3b.

**Children** (`child_le_one`, `child_le_beta`). Every component of a child is in the class. So
`φ(child) ≤ 1`, and `φ(child) ≤ β` when some component is not exceptional (the child is *good*,
`¬ Bad`).

**With good children every case closes** for every `β ∈ [0, 1]` (`EppsteinPotential`, `ineq_*`).

**The generic theorem** (`thmBGen`). Suppose `5 ≤ g`, `0 ≤ β ≤ 1`, the members satisfy
`φ ≤ 1` (`MemberHyp`), and the family hypotheses `FamHyp` hold: one for each child of each
case (`Fam1`, `Fam2`, `Fam3a₁`, `Fam3a₂`, `Fam3b`, `Fam3c₁`, `Fam3c₂`) and one for cycles
(`FamCyc`). Then every non-exceptional member of the class has `φ ≤ β`.

**Discharged families.**
* `fam1_of_invAlpha`, `fam3b_of_invAlpha`: for `β ≥ α^{−1}`, Cases 1 and 3b need no closure (the
  paper's Theorem B), given that every 2-vertex member of the class is exceptional.
* `famCyc_of_large`: cycles of length `≥ 2j₀` close numerically when `2α^{−j₀} ≤ β`; shorter
  cycles must be exceptional.

**Instances** (`thmB_of_closures`, `thmBStar_of_closures`, `thmD5_of_closures`): Theorems B, B\*,
D5 from the closure hypotheses that Milestone 5 discharges by `native_decide` certificates.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ}

/-! ### Small facts about explicit vertex sets -/

theorem nodup4 {a b c d : V} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem nodup4_of {a b c d : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : [a, b, c, d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩

theorem nodup5 {a b c d e : V} (h : [a, b, c, d, e].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem nodup5_of {a b c d e : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩

theorem card_sdiff_of_forall_not_mem {s A : Finset V} (h : ∀ t ∈ s, t ∉ A) :
    (s \ A).card = s.card := by
  rw [sdiff_eq_self_of_disjoint (disjoint_left.2 h)]

/-- Removing a set that meets `s` in exactly one element `x`. -/
theorem card_sdiff_eq_pred {s A : Finset V} {x : V} (hx : x ∈ s) (hxA : x ∈ A)
    (hu : ∀ t ∈ s, t ∈ A → t = x) : (s \ A).card = s.card - 1 := by
  have : s \ A = s.erase x := by
    ext t
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨hts, htA⟩
      exact ⟨fun e => htA (e ▸ hxA), hts⟩
    · rintro ⟨htx, hts⟩
      exact ⟨hts, fun htA => htx (hu t hts htA)⟩
  rw [this, card_erase_of_mem hx]

theorem card_pair_sdiff_right {p q : V} {A : Finset V} (hpq : p ≠ q) (hp : p ∉ A) (hq : q ∈ A) :
    (({p, q} : Finset V) \ A).card = 1 := by
  rw [card_sdiff_eq_pred (mem_insert_of_mem (mem_singleton_self q)) hq, card_pair hpq]
  intro t ht htA
  rcases mem_insert.1 ht with rfl | ht
  · exact absurd htA hp
  · exact mem_singleton.1 ht

theorem card_pair_sdiff_left {p q : V} {A : Finset V} (hpq : p ≠ q) (hp : p ∈ A) (hq : q ∉ A) :
    (({p, q} : Finset V) \ A).card = 1 := by
  rw [pair_comm]
  exact card_pair_sdiff_right hpq.symm hq hp

theorem erase_erase_eq_sdiff (S : Finset V) (a b : V) : (S.erase a).erase b = S \ {a, b} := by
  ext t
  simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]
  tauto

theorem mem_pair_left' {S : Finset V} {x a b : V} (h : nbrs w S x = {a, b}) : a ∈ nbrs w S x := by
  rw [h]; exact mem_insert_self a {b}

theorem mem_pair_right' {S : Finset V} {x a b : V} (h : nbrs w S x = {a, b}) :
    b ∈ nbrs w S x := by
  rw [h]; exact mem_insert_of_mem (mem_singleton_self b)

theorem mem_of_mem_nbrs {S : Finset V} {x a : V} (h : a ∈ nbrs w S x) : a ∈ S := (mem_nbrs.1 h).2.1

/-- The neighbours of `x` after deleting `a` and `b`, when `nbrs x = {a', c}` with
`a' ∈ {a, b}` and `c ∉ {a, b}`. -/
theorem nbrs_erase_erase_pair {S : Finset V} {x a b p c : V} (hn : nbrs w S x = {p, c})
    (hp : p = a ∨ p = b) (hca : c ≠ a) (hcb : c ≠ b) :
    nbrs w ((S.erase a).erase b) x = {c} := by
  rw [nbrs_erase_eq, nbrs_erase_eq, hn]
  ext t
  simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨htb, hta, rfl | rfl⟩
    · rcases hp with rfl | rfl
      · exact absurd rfl hta
      · exact absurd rfl htb
    · rfl
  · rintro rfl
    exact ⟨hcb, hca, Or.inr rfl⟩

/-! ### The change of `k` under deletions -/

theorem kk_sdiff_insert {S A : Finset V} {v : V} (hv : v ∈ S) (hvA : v ∉ A) :
    kk w (S \ A) = kk w (S \ insert v A) + (nbrs w S v \ A).card - 1 / 2 := by
  rw [sdiff_insert, ← nbrs_sdiff_eq]
  exact kk_erase (mem_sdiff.2 ⟨hv, hvA⟩)

theorem kk_sdiff_single {S : Finset V} {v : V} (hv : v ∈ S) :
    kk w S = kk w (S \ {v}) + (nbrs w S v).card - 1 / 2 := by
  rw [← erase_eq]
  exact kk_erase hv

/-- `k(S) = k(S − {a,b}) + d(b) + |N(a) − b| − 1`. -/
theorem kk_sdiff_pair {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    kk w S = kk w (S \ {a, b}) + (nbrs w S b).card + (nbrs w S a \ {b}).card - 1 := by
  rw [kk_sdiff_single hb, kk_sdiff_insert ha (by simpa using hab)]
  ring

/-- `k(S) = k(S − {a,b,c,d}) + d(d) + |N(c) − d| + |N(b) − {c,d}| + |N(a) − {b,c,d}| − 2`. -/
theorem kk_sdiff_quad {S : Finset V} {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hnd : [a, b, c, d].Nodup) :
    kk w S = kk w (S \ {a, b, c, d}) + (nbrs w S d).card + (nbrs w S c \ {d}).card +
      (nbrs w S b \ {c, d}).card + (nbrs w S a \ {b, c, d}).card - 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nodup4 hnd
  rw [kk_sdiff_single hd, kk_sdiff_insert hc (by simpa using h6),
    kk_sdiff_insert hb (by simp [h4, h5]), kk_sdiff_insert ha (by simp [h1, h2, h3])]
  ring

/-! ### Case 1: a vertex of degree 1 -/

/-- **Case 1**: `z` has exactly one neighbour `u`. -/
structure Cfg1 (w : Sym2 V → ℕ) (S : Finset V) (z u : V) : Prop where
  hz : z ∈ S
  nz : nbrs w S z = {u}

namespace Cfg1

variable {S : Finset V} {z u : V} (h : Cfg1 w S z u)
include h

theorem mem_u : u ∈ nbrs w S z := by rw [h.nz]; exact mem_singleton_self u

theorem hu : u ∈ S := mem_of_mem_nbrs h.mem_u

theorem ne : z ≠ u := fun e => (mem_nbrs.1 h.mem_u).1 e.symm

theorem one_le : 1 ≤ (nbrs w S u).card := card_pos.2 ⟨z, nbrs_symm' h.hz h.mem_u⟩

theorem pm_eq : pm w S = pm w (S \ {z, u}) := by
  rw [pm_leaf h.hz h.nz, erase_erase_eq_sdiff]

theorem kk_eq : kk w S = kk w (S \ {z, u}) + ((nbrs w S u).card - 1 : ℕ) := by
  rw [kk_sdiff_pair h.hz h.hu h.ne, h.nz, Finset.sdiff_self, card_empty, Nat.cast_sub h.one_le]
  push_cast
  ring

/-- **The Case 1 identity**: `φ(H) = α^{−(d(u)−1)} φ(H − z − u)`. -/
theorem phi_eq : phi w S = (alpha ^ ((nbrs w S u).card - 1))⁻¹ * phi w (S \ {z, u}) :=
  phi_eq_one h.pm_eq h.kk_eq

end Cfg1

/-! ### Case 2: a vertex of degree 2 with two neighbours of degree 3 -/

/-- **Case 2**: `x` has exactly the two neighbours `y₁ ≠ y₂`, both of degree 3. -/
structure Cfg2 (w : Sym2 V → ℕ) (S : Finset V) (x y₁ y₂ : V) : Prop where
  hx : x ∈ S
  hne : y₁ ≠ y₂
  nx : nbrs w S x = {y₁, y₂}
  d₁ : (nbrs w S y₁).card = 3
  d₂ : (nbrs w S y₂).card = 3

namespace Cfg2

variable {S : Finset V} {x y₁ y₂ : V} (h : Cfg2 w S x y₁ y₂)
include h

theorem swap : Cfg2 w S x y₂ y₁ := ⟨h.hx, h.hne.symm, by rw [h.nx, pair_comm], h.d₂, h.d₁⟩

theorem pm_eq : pm w S = pm w (S \ {x, y₁}) + pm w (S \ {x, y₂}) := by
  rw [pm_two h.hx h.hne h.nx, erase_erase_eq_sdiff, erase_erase_eq_sdiff]

theorem kk_eq₁ : kk w S = kk w (S \ {x, y₁}) + (3 : ℕ) := by
  have hy := mem_pair_left' h.nx
  rw [kk_sdiff_pair h.hx (mem_of_mem_nbrs hy) (mem_nbrs.1 hy).1.symm, h.d₁, h.nx,
    card_pair_sdiff_left h.hne (mem_singleton_self _) (by simpa using h.hne.symm)]
  push_cast
  ring

/-- **The Case 2 identity**: `φ(H) = α^{−3}(φ(H − x − y₁) + φ(H − x − y₂))`. -/
theorem phi_eq : phi w S = (alpha ^ 3)⁻¹ * (phi w (S \ {x, y₁}) + phi w (S \ {x, y₂})) := by
  rw [phi_eq_two h.pm_eq h.kk_eq₁ h.swap.kk_eq₁]
  ring

end Cfg2

/-! ### Case 3a: a path `y x₁ x₂ z` -/

/-- **Case 3a**: `x₁, x₂` of degree 2 with `N(x₁) = {y, x₂}`, `N(x₂) = {x₁, z}`; `y, z` of degree 3,
`y ≠ z`, `y ≁ z`. -/
structure Cfg3a (w : Sym2 V → ℕ) (S : Finset V) (y x₁ x₂ z : V) : Prop where
  hx₁ : x₁ ∈ S
  hx₂ : x₂ ∈ S
  nd : [y, x₁, x₂, z].Nodup
  n₁ : nbrs w S x₁ = {y, x₂}
  n₂ : nbrs w S x₂ = {x₁, z}
  dy : (nbrs w S y).card = 3
  dz : (nbrs w S z).card = 3
  nyz : z ∉ nbrs w S y

namespace Cfg3a

variable {S : Finset V} {y x₁ x₂ z : V} (h : Cfg3a w S y x₁ x₂ z)
include h

theorem hy : y ∈ S := mem_of_mem_nbrs (mem_pair_left' h.n₁)

theorem hz : z ∈ S := mem_of_mem_nbrs (mem_pair_right' h.n₂)

theorem pm_eq : pm w S = pm w (S \ {x₁, x₂}) + pm w (S \ {y, x₁, x₂, z}) := by
  obtain ⟨hyx₁, hyx₂, hyz, hx₁x₂, hx₁z, hx₂z⟩ := nodup4 h.nd
  have hn : nbrs w ((S.erase x₁).erase y) x₂ = {z} :=
    nbrs_erase_erase_pair h.n₂ (Or.inl rfl) (Ne.symm hx₁z) (Ne.symm hyz)
  have hx₂' : x₂ ∈ (S.erase x₁).erase y :=
    mem_erase.2 ⟨Ne.symm hyx₂, mem_erase.2 ⟨Ne.symm hx₁x₂, h.hx₂⟩⟩
  have e1 : (S.erase x₁).erase x₂ = S \ {x₁, x₂} := erase_erase_eq_sdiff S x₁ x₂
  have e2 : (((S.erase x₁).erase y).erase x₂).erase z = S \ {y, x₁, x₂, z} := by
    ext t
    simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]
    tauto
  rw [pm_two h.hx₁ hyx₂ h.n₁, pm_leaf hx₂' hn, e1, e2, add_comm]

theorem kk_eq₁ : kk w S = kk w (S \ {x₁, x₂}) + (2 : ℕ) := by
  obtain ⟨hyx₁, hyx₂, hyz, hx₁x₂, hx₁z, hx₂z⟩ := nodup4 h.nd
  rw [kk_sdiff_pair h.hx₁ h.hx₂ hx₁x₂, h.n₂, card_pair hx₁z, h.n₁,
    card_pair_sdiff_right hyx₂ (by simpa using hyx₂) (mem_singleton_self _)]
  push_cast
  ring

theorem kk_eq₂ : kk w S = kk w (S \ {y, x₁, x₂, z}) + (5 : ℕ) := by
  obtain ⟨hyx₁, hyx₂, hyz, hx₁x₂, hx₁z, hx₂z⟩ := nodup4 h.nd
  have hx₁y : x₁ ∈ nbrs w S y := nbrs_symm' h.hx₁ (mem_pair_left' h.n₁)
  have hu : ∀ t ∈ nbrs w S y, t ∈ ({x₁, x₂, z} : Finset V) → t = x₁ := by
    intro t ht htA
    simp only [mem_insert, mem_singleton] at htA
    rcases htA with rfl | rfl | rfl
    · rfl
    · have := nbrs_symm' h.hy ht
      rw [h.n₂, mem_insert, mem_singleton] at this
      rcases this with e | e
      · exact absurd e hyx₁
      · exact absurd e hyz
    · exact absurd ht h.nyz
  rw [kk_sdiff_quad h.hy h.hx₁ h.hx₂ h.hz h.nd, h.dz, h.n₂,
    card_pair_sdiff_right hx₁z (by simpa using hx₁z) (mem_singleton_self _), h.n₁,
    card_pair_sdiff_right hyx₂ (by simp [hyx₂, hyz]) (by simp),
    card_sdiff_eq_pred hx₁y (by simp) hu, h.dy]
  push_cast
  ring

/-- **The Case 3a identity**: `φ(H) = α^{−2}φ(H − x₁ − x₂) + α^{−5}φ(H − {y, x₁, x₂, z})`. -/
theorem phi_eq : phi w S = (alpha ^ 2)⁻¹ * phi w (S \ {x₁, x₂}) +
    (alpha ^ 5)⁻¹ * phi w (S \ {y, x₁, x₂, z}) :=
  phi_eq_two h.pm_eq h.kk_eq₁ h.kk_eq₂

end Cfg3a

/-! ### Case 3b: a path `y x₁ x₂ x₃ z` -/

/-- **Case 3b**: `x₁, x₂, x₃` of degree 2 with `N(x₁) = {y, x₂}`, `N(x₂) = {x₁, x₃}`,
`N(x₃) = {x₂, z}`; `y, z` of degree 3, `y ≠ z`. -/
structure Cfg3b (w : Sym2 V → ℕ) (S : Finset V) (y x₁ x₂ x₃ z : V) : Prop where
  hx₁ : x₁ ∈ S
  hx₂ : x₂ ∈ S
  hx₃ : x₃ ∈ S
  nd : [y, x₁, x₂, x₃, z].Nodup
  n₁ : nbrs w S x₁ = {y, x₂}
  n₂ : nbrs w S x₂ = {x₁, x₃}
  n₃ : nbrs w S x₃ = {x₂, z}
  dy : (nbrs w S y).card = 3
  dz : (nbrs w S z).card = 3

namespace Cfg3b

variable {S : Finset V} {y x₁ x₂ x₃ z : V} (h : Cfg3b w S y x₁ x₂ x₃ z)
include h

theorem hy : y ∈ S := mem_of_mem_nbrs (mem_pair_left' h.n₁)

theorem hz : z ∈ S := mem_of_mem_nbrs (mem_pair_right' h.n₃)

/-- The path read backwards. -/
theorem rev : Cfg3b w S z x₃ x₂ x₁ y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  exact ⟨h.hx₃, h.hx₂, h.hx₁,
    nodup5_of h10.symm h9.symm h7.symm h4.symm h8.symm h6.symm h3.symm h5.symm h2.symm h1.symm,
    by rw [h.n₃, pair_comm], by rw [h.n₂, pair_comm], by rw [h.n₁, pair_comm], h.dz, h.dy⟩

theorem pm_eq : pm w S = pm w (S \ {x₁, x₂, x₃, z}) + pm w (S \ {y, x₁, x₂, x₃}) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  have hnA : nbrs w ((S.erase x₂).erase x₁) x₃ = {z} :=
    nbrs_erase_erase_pair h.n₃ (Or.inl rfl) (Ne.symm h9) (Ne.symm h7)
  have hx₃A : x₃ ∈ (S.erase x₂).erase x₁ := mem_erase.2 ⟨h6.symm, mem_erase.2 ⟨h8.symm, h.hx₃⟩⟩
  have hn₁' : nbrs w S x₁ = {x₂, y} := by rw [h.n₁, pair_comm]
  have hnB : nbrs w ((S.erase x₂).erase x₃) x₁ = {y} :=
    nbrs_erase_erase_pair hn₁' (Or.inl rfl) h2 h3
  have hx₁B : x₁ ∈ (S.erase x₂).erase x₃ := mem_erase.2 ⟨h6, mem_erase.2 ⟨h5, h.hx₁⟩⟩
  have e1 : (((S.erase x₂).erase x₁).erase x₃).erase z = S \ {x₁, x₂, x₃, z} := by
    ext t
    simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]
    tauto
  have e2 : (((S.erase x₂).erase x₃).erase x₁).erase y = S \ {y, x₁, x₂, x₃} := by
    ext t
    simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]
    tauto
  rw [pm_two h.hx₂ h6 h.n₂, pm_leaf hx₃A hnA, pm_leaf hx₁B hnB, e1, e2]

theorem kk_eq₁ : kk w S = kk w (S \ {x₁, x₂, x₃, z}) + (4 : ℕ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  rw [kk_sdiff_quad h.hx₁ h.hx₂ h.hx₃ h.hz (nodup4_of h5 h6 h7 h8 h9 h10), h.dz, h.n₃,
    card_pair_sdiff_right h9 (by simpa using h9) (mem_singleton_self _), h.n₂,
    card_pair_sdiff_right h6 (by simp [h6, h7]) (by simp), h.n₁,
    card_pair_sdiff_right h2 (by simp [h2, h3, h4]) (by simp)]
  push_cast
  ring

theorem kk_eq₂ : kk w S = kk w (S \ {y, x₁, x₂, x₃}) + (4 : ℕ) := by
  have := h.rev.kk_eq₁
  rwa [show ({x₃, x₂, x₁, y} : Finset V) = {y, x₁, x₂, x₃} by
    ext t; simp only [mem_insert, mem_singleton]; tauto] at this

/-- **The Case 3b identity**: `φ(H) = α^{−4}(φ(H − {x₁,x₂,x₃,z}) + φ(H − {y,x₁,x₂,x₃}))`. -/
theorem phi_eq : phi w S = (alpha ^ 4)⁻¹ *
    (phi w (S \ {x₁, x₂, x₃, z}) + phi w (S \ {y, x₁, x₂, x₃})) := by
  rw [phi_eq_two h.pm_eq h.kk_eq₁ h.kk_eq₂]
  ring

end Cfg3b

/-! ### Case 3c: a path `y x₁ x₂ x₃ x₄` -/

/-- **Case 3c**: `x₁, …, x₄` of degree 2 with `N(x₁) = {y, x₂}`, `N(x₂) = {x₁, x₃}`,
`N(x₃) = {x₂, x₄}`; `y` of degree 3. -/
structure Cfg3c (w : Sym2 V → ℕ) (S : Finset V) (y x₁ x₂ x₃ x₄ : V) : Prop where
  hx₁ : x₁ ∈ S
  hx₂ : x₂ ∈ S
  hx₃ : x₃ ∈ S
  nd : [y, x₁, x₂, x₃, x₄].Nodup
  n₁ : nbrs w S x₁ = {y, x₂}
  n₂ : nbrs w S x₂ = {x₁, x₃}
  n₃ : nbrs w S x₃ = {x₂, x₄}
  d₄ : (nbrs w S x₄).card = 2
  dy : (nbrs w S y).card = 3

namespace Cfg3c

variable {S : Finset V} {y x₁ x₂ x₃ x₄ : V} (h : Cfg3c w S y x₁ x₂ x₃ x₄)
include h

theorem hy : y ∈ S := mem_of_mem_nbrs (mem_pair_left' h.n₁)

theorem hx₄ : x₄ ∈ S := mem_of_mem_nbrs (mem_pair_right' h.n₃)

theorem pm_eq : pm w S = pm w (S \ {x₁, x₂, x₃, x₄}) + pm w (S \ {y, x₁, x₂, x₃}) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  have hnA : nbrs w ((S.erase x₁).erase y) x₂ = {x₃} :=
    nbrs_erase_erase_pair h.n₂ (Or.inl rfl) h6.symm h3.symm
  have hx₂A : x₂ ∈ (S.erase x₁).erase y := mem_erase.2 ⟨h2.symm, mem_erase.2 ⟨h5.symm, h.hx₂⟩⟩
  have hnB : nbrs w ((S.erase x₁).erase x₂) x₃ = {x₄} :=
    nbrs_erase_erase_pair h.n₃ (Or.inr rfl) h7.symm h9.symm
  have hx₃B : x₃ ∈ (S.erase x₁).erase x₂ := mem_erase.2 ⟨h8.symm, mem_erase.2 ⟨h6.symm, h.hx₃⟩⟩
  have e1 : (((S.erase x₁).erase y).erase x₂).erase x₃ = S \ {y, x₁, x₂, x₃} := by
    ext t
    simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]
    tauto
  have e2 : (((S.erase x₁).erase x₂).erase x₃).erase x₄ = S \ {x₁, x₂, x₃, x₄} := by
    ext t
    simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]
    tauto
  rw [pm_two h.hx₁ h2 h.n₁, pm_leaf hx₂A hnA, pm_leaf hx₃B hnB, e1, e2, add_comm]

theorem kk_eq₁ : kk w S = kk w (S \ {x₁, x₂, x₃, x₄}) + (3 : ℕ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  rw [kk_sdiff_quad h.hx₁ h.hx₂ h.hx₃ h.hx₄ (nodup4_of h5 h6 h7 h8 h9 h10), h.d₄, h.n₃,
    card_pair_sdiff_right h9 (by simpa using h9) (mem_singleton_self _), h.n₂,
    card_pair_sdiff_right h6 (by simp [h6, h7]) (by simp), h.n₁,
    card_pair_sdiff_right h2 (by simp [h2, h3, h4]) (by simp)]
  push_cast
  ring

theorem kk_eq₂ : kk w S = kk w (S \ {y, x₁, x₂, x₃}) + (4 : ℕ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  have hx₁y : x₁ ∈ nbrs w S y := nbrs_symm' h.hx₁ (mem_pair_left' h.n₁)
  have hu : ∀ t ∈ nbrs w S y, t ∈ ({x₁, x₂, x₃} : Finset V) → t = x₁ := by
    intro t ht htA
    simp only [mem_insert, mem_singleton] at htA
    rcases htA with e | e | e
    · exact e
    · rw [e] at ht
      have := nbrs_symm' h.hy ht
      rw [h.n₂, mem_insert, mem_singleton] at this
      rcases this with e' | e'
      · exact absurd e' h1
      · exact absurd e' h3
    · rw [e] at ht
      have := nbrs_symm' h.hy ht
      rw [h.n₃, mem_insert, mem_singleton] at this
      rcases this with e' | e'
      · exact absurd e' h2
      · exact absurd e' h4
  rw [kk_sdiff_quad h.hy h.hx₁ h.hx₂ h.hx₃ (nodup4_of h1 h2 h3 h5 h6 h8), h.n₃, card_pair h9,
    h.n₂, card_pair_sdiff_right h6 (by simpa using h6) (mem_singleton_self _), h.n₁,
    card_pair_sdiff_right h2 (by simp [h2, h3]) (by simp),
    card_sdiff_eq_pred hx₁y (by simp) hu, h.dy]
  push_cast
  ring

/-- **The Case 3c identity**: `φ(H) = α^{−3}φ(H − {x₁,…,x₄}) + α^{−4}φ(H − {y,x₁,x₂,x₃})`. -/
theorem phi_eq : phi w S = (alpha ^ 3)⁻¹ * phi w (S \ {x₁, x₂, x₃, x₄}) +
    (alpha ^ 4)⁻¹ * phi w (S \ {y, x₁, x₂, x₃}) :=
  phi_eq_two h.pm_eq h.kk_eq₁ h.kk_eq₂

end Cfg3c

/-! ### The case analysis -/

theorem eq_pair_of_card_two {s : Finset V} {a : V} (hd : s.card = 2) (ha : a ∈ s) :
    ∃ b, b ≠ a ∧ s = {a, b} := by
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hd
  rcases mem_insert.1 ha with rfl | h
  · exact ⟨q, hpq.symm, rfl⟩
  · rw [mem_singleton] at h
    subst h
    exact ⟨p, hpq, pair_comm _ _⟩

/-- In a connected graph with at least two vertices, every vertex has a neighbour. -/
theorem nbrs_nonempty_of_gconn {S : Finset V} (hconn : GConn w S) (h2 : 1 < S.card) {z : V}
    (hz : z ∈ S) : (nbrs w S z).Nonempty := by
  obtain ⟨b, hb, hbz⟩ := exists_mem_ne h2 z
  obtain ⟨v, hv, u, -, hadj⟩ :=
    exists_boundary (K := {z}) hconn (mem_singleton_self z) hz hb (by simpa using hbz)
  rw [mem_singleton] at hv
  subst hv
  exact ⟨u, (gAdj_iff.1 hadj).2⟩

/-- **Case 1, structure**: in a connected graph with at least two vertices, a vertex of degree at
most 1 has exactly one neighbour. -/
theorem case1_structure {S : Finset V} (hconn : GConn w S) (h2 : 1 < S.card) {z : V} (hz : z ∈ S)
    (hd : (nbrs w S z).card ≤ 1) : ∃ u, Cfg1 w S z u := by
  obtain ⟨u, hu⟩ := nbrs_nonempty_of_gconn hconn h2 hz
  obtain ⟨u', hu'⟩ := card_eq_one.1 (le_antisymm hd (card_pos.2 ⟨u, hu⟩))
  exact ⟨u', hz, hu'⟩

/-- **Case 2, structure**. -/
theorem case2_structure {S : Finset V} {x : V} (hx : x ∈ S) (hd : (nbrs w S x).card = 2)
    (h3 : ∀ y ∈ nbrs w S x, (nbrs w S y).card = 3) : ∃ y₁ y₂, Cfg2 w S x y₁ y₂ := by
  obtain ⟨y₁, y₂, hne, he⟩ := card_eq_two.1 hd
  exact ⟨y₁, y₂, hx, hne, he, h3 y₁ (mem_pair_left' he), h3 y₂ (mem_pair_right' he)⟩

/-- **Case 3, structure** (`proof.md` Case 3). Let every vertex have degree 2 or 3 and every vertex
of degree 2 have a neighbour of degree 2. Then either every vertex has degree 2 (`H` is a cycle), or
one of the configurations 3a, 3b, 3c occurs. Girth `≥ 5` gives `y ≠ z`, `y ≁ z` in 3a and `y ≠ z`
in 3b. -/
theorem case3_structure {g : ℕ} (hg : 5 ≤ g) {S : Finset V} (hH : InClass g w S)
    (hmin : ∀ v ∈ S, 2 ≤ (nbrs w S v).card)
    (hno2 : ∀ x ∈ S, (nbrs w S x).card = 2 → ∃ y ∈ nbrs w S x, (nbrs w S y).card ≠ 3) :
    (∀ v ∈ S, (nbrs w S v).card = 2) ∨
    (∃ y x₁ x₂ z, Cfg3a w S y x₁ x₂ z) ∨
    (∃ y x₁ x₂ x₃ z, Cfg3b w S y x₁ x₂ x₃ z) ∨
    (∃ y x₁ x₂ x₃ x₄, Cfg3c w S y x₁ x₂ x₃ x₄) := by
  classical
  by_cases hall : ∀ v ∈ S, (nbrs w S v).card = 2
  · exact Or.inl hall
  right
  push_neg at hall
  obtain ⟨v₀, hv₀, hv₀2⟩ := hall
  obtain ⟨x₀, hx₀, hx₀2⟩ := hH.mindeg
  have deg3 : ∀ v ∈ S, (nbrs w S v).card ≠ 2 → (nbrs w S v).card = 3 := fun v hv hne => by
    have := hmin v hv; have := hH.maxdeg v hv; omega
  have deg2 : ∀ v ∈ S, (nbrs w S v).card ≠ 3 → (nbrs w S v).card = 2 := fun v hv hne => by
    have := hmin v hv; have := hH.maxdeg v hv; omega
  -- an edge `x₁ y` from a vertex of degree 2 to a vertex of degree 3
  obtain ⟨x₁, hx₁K, y, hyK, hadj⟩ := exists_boundary (K := S.filter fun v => (nbrs w S v).card = 2)
    hH.conn (mem_filter.2 ⟨hx₀, le_antisymm hx₀2 (hmin x₀ hx₀)⟩) hx₀ hv₀
    (fun h => hv₀2 (mem_filter.1 h).2)
  obtain ⟨hx₁, hd₁⟩ := mem_filter.1 hx₁K
  have hyx₁ : y ∈ nbrs w S x₁ := (gAdj_iff.1 hadj).2
  have hy : y ∈ S := mem_of_mem_nbrs hyx₁
  have hdy : (nbrs w S y).card = 3 := deg3 y hy (fun h => hyK (mem_filter.2 ⟨hy, h⟩))
  obtain ⟨x₂, hx₂y, hn₁⟩ := eq_pair_of_card_two hd₁ hyx₁
  have hx₂x₁ : x₂ ∈ nbrs w S x₁ := mem_pair_right' hn₁
  have hx₂ : x₂ ∈ S := mem_of_mem_nbrs hx₂x₁
  -- `x₂` has degree 2, since Case 2 does not apply at `x₁`
  have hd₂ : (nbrs w S x₂).card = 2 := by
    obtain ⟨t, ht, ht3⟩ := hno2 x₁ hx₁ hd₁
    rw [hn₁, mem_insert, mem_singleton] at ht
    rcases ht with e | e
    · rw [e] at ht3; exact absurd hdy ht3
    · rw [e] at ht3; exact deg2 x₂ hx₂ ht3
  have hx₁x₂ : x₁ ∈ nbrs w S x₂ := nbrs_symm' hx₁ hx₂x₁
  obtain ⟨u, hux₁, hn₂⟩ := eq_pair_of_card_two hd₂ hx₁x₂
  have hux₂ : u ∈ nbrs w S x₂ := mem_pair_right' hn₂
  have hu : u ∈ S := mem_of_mem_nbrs hux₂
  have hyx₁' : y ≠ x₁ := (mem_nbrs.1 hyx₁).1
  have hx₂x₁' : x₂ ≠ x₁ := (mem_nbrs.1 hx₂x₁).1
  have hux₂' : u ≠ x₂ := (mem_nbrs.1 hux₂).1
  have hyx₂ : y ≠ x₂ := fun e => by rw [e] at hdy; omega
  have hx₁y : x₁ ∈ nbrs w S y := nbrs_symm' hx₁ hyx₁
  by_cases hdu : (nbrs w S u).card = 3
  · -- Case 3a, with `z = u`
    left
    have hyu : y ≠ u := fun e =>
      hH.girth.no_triangle (by omega) hx₂x₁ (by rw [e]; exact hux₂) hx₁y
    have hnyu : u ∉ nbrs w S y := fun hu' =>
      hH.girth.no_quad hg hx₁y hx₂x₁ hux₂ (nbrs_symm' hy hu') hyx₂ hux₁.symm
    exact ⟨y, x₁, x₂, u, hx₁, hx₂,
      nodup4_of hyx₁' hyx₂ hyu hx₂x₁'.symm hux₁.symm hux₂'.symm, hn₁, hn₂, hdy, hdu, hnyu⟩
  · -- `u = x₃` has degree 2
    right
    have hd₃ : (nbrs w S u).card = 2 := deg2 u hu hdu
    have hx₂u : x₂ ∈ nbrs w S u := nbrs_symm' hx₂ hux₂
    obtain ⟨v, hvx₂, hn₃⟩ := eq_pair_of_card_two hd₃ hx₂u
    have hvu : v ∈ nbrs w S u := mem_pair_right' hn₃
    have hv : v ∈ S := mem_of_mem_nbrs hvu
    have hvu' : v ≠ u := (mem_nbrs.1 hvu).1
    have hyu : y ≠ u := fun e => by rw [e] at hdy; omega
    by_cases hdv : (nbrs w S v).card = 3
    · -- Case 3b, with `x₃ = u`, `z = v`
      left
      have hyv : y ≠ v := fun e =>
        hH.girth.no_quad hg hx₁y hx₂x₁ hux₂ (by rw [e]; exact hvu) hyx₂ hux₁.symm
      have hx₁v : x₁ ≠ v := fun e => by rw [e] at hd₁; omega
      exact ⟨y, x₁, x₂, u, v, hx₁, hx₂, hu,
        nodup5_of hyx₁' hyx₂ hyu hyv hx₂x₁'.symm hux₁.symm hx₁v hux₂'.symm hvx₂.symm hvu'.symm,
        hn₁, hn₂, hn₃, hdy, hdv⟩
    · -- Case 3c, with `x₃ = u`, `x₄ = v`
      right
      have hd₄ : (nbrs w S v).card = 2 := deg2 v hv hdv
      have hyv : y ≠ v := fun e => by rw [e] at hdy; omega
      have hx₁v : x₁ ≠ v := by
        intro e
        have : u ∈ nbrs w S x₁ := by rw [e]; exact nbrs_symm' hu hvu
        rw [hn₁, mem_insert, mem_singleton] at this
        rcases this with e' | e'
        · exact hyu e'.symm
        · exact hux₂' e'
      exact ⟨y, x₁, x₂, u, v, hx₁, hx₂, hu,
        nodup5_of hyx₁' hyx₂ hyu hyv hx₂x₁'.symm hux₁.symm hx₁v hux₂'.symm hvx₂.symm hvu'.symm,
        hn₁, hn₂, hn₃, hd₄, hdy⟩

/-! ### Children, good and bad -/

section Induction

variable (Exc : (Sym2 V → ℕ) → Finset V → Prop)

/-- A child `X` is **bad** when every component of `X` is exceptional. (A child without
components, `X = ∅`, is bad.) -/
def Bad (w : Sym2 V → ℕ) (X : Finset V) : Prop := ∀ K ∈ comps w X, Exc w K

/-- **Member data**: the exceptional members of the class have `φ ≤ 1`. -/
def MemberHyp (g : ℕ) (w : Sym2 V → ℕ) : Prop :=
  ∀ S : Finset V, InClass g w S → Exc w S → phi w S ≤ 1

/-- **The induction hypothesis** below size `n`: every non-exceptional member of the class with
fewer than `n` vertices has `φ ≤ β`. -/
def IHBelow (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) (n : ℕ) : Prop :=
  ∀ S : Finset V, S.card < n → InClass g w S → ¬ Exc w S → phi w S ≤ β

variable {Exc}

/-- A component of a child has `φ ≤ 1`. -/
theorem comp_le_one {g : ℕ} {β : ℝ} (hβ1 : β ≤ 1) (hmem : MemberHyp Exc g w) {S T K : Finset V}
    (hH : InClass g w S) (ih : IHBelow Exc g β w S.card) (hT : T ⊆ S) (hTne : T.Nonempty)
    (hK : K ∈ comps w (S \ T)) : phi w K ≤ 1 := by
  have hKc := child_comp_mem hH hT hTne hK
  by_cases hE : Exc w K
  · exact hmem K hKc hE
  · exact (ih K (card_lt_of_mem_comps_sdiff hT hTne hK) hKc hE).trans hβ1

/-- **Children have `φ ≤ 1`** (`proof.md` Part A, "Children"). -/
theorem child_le_one {g : ℕ} {β : ℝ} (hβ1 : β ≤ 1) (hmem : MemberHyp Exc g w) {S T : Finset V}
    (hH : InClass g w S) (ih : IHBelow Exc g β w S.card) (hT : T ⊆ S) (hTne : T.Nonempty) :
    phi w (S \ T) ≤ 1 := by
  rw [phi_eq_prod_comps]
  exact prod_le_one (fun K _ => phi_nonneg w K)
    fun K hK => comp_le_one hβ1 hmem hH ih hT hTne hK

/-- **Good children have `φ ≤ β`.** -/
theorem child_le_beta {g : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hmem : MemberHyp Exc g w)
    {S T : Finset V} (hH : InClass g w S) (ih : IHBelow Exc g β w S.card) (hT : T ⊆ S)
    (hTne : T.Nonempty) (hgood : ¬ Bad Exc w (S \ T)) : phi w (S \ T) ≤ β := by
  unfold Bad at hgood
  push_neg at hgood
  obtain ⟨K₀, hK₀, hE₀⟩ := hgood
  rw [phi_eq_prod_comps, ← mul_prod_erase _ _ hK₀]
  have h0 := ih K₀ (card_lt_of_mem_comps_sdiff hT hTne hK₀) (child_comp_mem hH hT hTne hK₀) hE₀
  have h1 : ∏ K ∈ (comps w (S \ T)).erase K₀, phi w K ≤ 1 :=
    prod_le_one (fun K _ => phi_nonneg w K)
      fun K hK => comp_le_one hβ1 hmem hH ih hT hTne (mem_of_mem_erase hK)
  calc phi w K₀ * ∏ K ∈ (comps w (S \ T)).erase K₀, phi w K ≤ β * 1 :=
        mul_le_mul h0 h1 (prod_nonneg fun K _ => phi_nonneg w K) hβ0
    _ = β := mul_one β

/-- With both children at most `β`, a two-term case identity closes when `c₁ + c₂ ≤ 1`. -/
theorem close_two {c₁ c₂ φ₁ φ₂ β : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hc : c₁ + c₂ ≤ 1)
    (hβ0 : 0 ≤ β) (e₁ : φ₁ ≤ β) (e₂ : φ₂ ≤ β) : c₁ * φ₁ + c₂ * φ₂ ≤ β := by
  nlinarith [mul_le_mul_of_nonneg_left e₁ h₁, mul_le_mul_of_nonneg_left e₂ h₂,
    mul_le_mul_of_nonneg_right hc hβ0]

/-! ### The family hypotheses -/

variable (Exc)

/-- The setting of a family hypothesis: `H = (w, S)` is a non-exceptional member of the class of
even order, and Theorem B holds below `|S|`. -/
structure BSetting (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) (S : Finset V) : Prop where
  cls : InClass g w S
  nexc : ¬ Exc w S
  even : Even S.card
  ih : IHBelow Exc g β w S.card

/-- **Family hypothesis for Case 1** (the child `H − z − u` is bad). -/
def Fam1 (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) : Prop :=
  ∀ (S : Finset V) (z u : V), BSetting Exc g β w S → Cfg1 w S z u →
    Bad Exc w (S \ {z, u}) → phi w S ≤ β

/-- **Family hypothesis for Case 2** (`𝓕₂`: the child `H − x − y₁` is bad). -/
def Fam2 (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) : Prop :=
  ∀ (S : Finset V) (x y₁ y₂ : V), BSetting Exc g β w S → Cfg2 w S x y₁ y₂ →
    Bad Exc w (S \ {x, y₁}) → phi w S ≤ β

/-- **Family hypothesis for Case 3a, first child** (`𝓕₃ₐ`, core `x₁x₂`). -/
def Fam3a₁ (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) : Prop :=
  ∀ (S : Finset V) (y x₁ x₂ z : V), BSetting Exc g β w S → Cfg3a w S y x₁ x₂ z →
    Bad Exc w (S \ {x₁, x₂}) → phi w S ≤ β

/-- **Family hypothesis for Case 3a, second child** (`𝓕₃ₐ`, core `y x₁ x₂ z`). -/
def Fam3a₂ (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) : Prop :=
  ∀ (S : Finset V) (y x₁ x₂ z : V), BSetting Exc g β w S → Cfg3a w S y x₁ x₂ z →
    Bad Exc w (S \ {y, x₁, x₂, z}) → phi w S ≤ β

/-- **Family hypothesis for Case 3b** (core `x₁ x₂ x₃ z`; the other child is the same family read
backwards, `Cfg3b.rev`). -/
def Fam3b (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) : Prop :=
  ∀ (S : Finset V) (y x₁ x₂ x₃ z : V), BSetting Exc g β w S → Cfg3b w S y x₁ x₂ x₃ z →
    Bad Exc w (S \ {x₁, x₂, x₃, z}) → phi w S ≤ β

/-- **Family hypothesis for Case 3c, first child** (`𝓕₃c`, core `x₁ x₂ x₃ x₄`). -/
def Fam3c₁ (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) : Prop :=
  ∀ (S : Finset V) (y x₁ x₂ x₃ x₄ : V), BSetting Exc g β w S → Cfg3c w S y x₁ x₂ x₃ x₄ →
    Bad Exc w (S \ {x₁, x₂, x₃, x₄}) → phi w S ≤ β

/-- **Family hypothesis for Case 3c, second child** (`𝓕₃c`, core `y x₁ x₂ x₃`). -/
def Fam3c₂ (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) : Prop :=
  ∀ (S : Finset V) (y x₁ x₂ x₃ x₄ : V), BSetting Exc g β w S → Cfg3c w S y x₁ x₂ x₃ x₄ →
    Bad Exc w (S \ {y, x₁, x₂, x₃}) → phi w S ≤ β

/-- **Cycle hypothesis**: a non-exceptional cycle of the class has `φ ≤ β`. -/
def FamCyc (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) : Prop :=
  ∀ S : Finset V, BSetting Exc g β w S → (∀ v ∈ S, (nbrs w S v).card = 2) → phi w S ≤ β

/-- **All family hypotheses** of the generic induction. -/
structure FamHyp (g : ℕ) (β : ℝ) (w : Sym2 V → ℕ) : Prop where
  cyc : FamCyc Exc g β w
  f1 : Fam1 Exc g β w
  f2 : Fam2 Exc g β w
  f3a₁ : Fam3a₁ Exc g β w
  f3a₂ : Fam3a₂ Exc g β w
  f3b : Fam3b Exc g β w
  f3c₁ : Fam3c₁ Exc g β w
  f3c₂ : Fam3c₂ Exc g β w

/-! ### The induction -/

variable {Exc}

theorem pair_subset' {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ({a, b} : Finset V) ⊆ S := by
  intro t ht
  rcases mem_insert.1 ht with rfl | ht
  · exact ha
  · rw [mem_singleton] at ht; rw [ht]; exact hb

theorem quad_subset' {S : Finset V} {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) : ({a, b, c, d} : Finset V) ⊆ S := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> assumption

/-- **The induction step.** A non-exceptional member `H` of the class has `φ(H) ≤ β`, given the
induction hypothesis below `|H|`. -/
theorem thmB_step {g : ℕ} {β : ℝ} (hg : 5 ≤ g) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hmem : MemberHyp Exc g w) (hfam : FamHyp Exc g β w) {S : Finset V} (hH : InClass g w S)
    (hE : ¬ Exc w S) (ih : IHBelow Exc g β w S.card) : phi w S ≤ β := by
  -- Case 0: odd order
  rcases Nat.even_or_odd S.card with heven | hodd
  swap
  · rw [phi_eq_zero_of_pm (pm_odd S hodd)]
    exact hβ0
  have hset : BSetting Exc g β w S := ⟨hH, hE, heven, ih⟩
  have h2 : 1 < S.card := by
    obtain ⟨x, hx⟩ := hH.conn.1
    have := card_pos.2 ⟨x, hx⟩
    obtain ⟨k, hk⟩ := heven
    omega
  have good : ∀ T, T ⊆ S → T.Nonempty → ¬ Bad Exc w (S \ T) → phi w (S \ T) ≤ β :=
    fun T hT hTne hg' => child_le_beta hβ0 hβ1 hmem hH ih hT hTne hg'
  -- Case 1: a vertex of degree at most 1
  by_cases hc1 : ∃ z ∈ S, (nbrs w S z).card ≤ 1
  · obtain ⟨z, hz, hdz⟩ := hc1
    obtain ⟨u, hcfg⟩ := case1_structure hH.conn h2 hz hdz
    by_cases hbad : Bad Exc w (S \ {z, u})
    · exact hfam.f1 S z u hset hcfg hbad
    · have hX := good _ (pair_subset' hz hcfg.hu) (insert_nonempty _ _) hbad
      rw [hcfg.phi_eq]
      calc (alpha ^ ((nbrs w S u).card - 1))⁻¹ * phi w (S \ {z, u})
          ≤ 1 * phi w (S \ {z, u}) :=
            mul_le_mul_of_nonneg_right (inv_alpha_pow_le_one _) (phi_nonneg _ _)
        _ ≤ β := by rw [one_mul]; exact hX
  push_neg at hc1
  have hmin : ∀ v ∈ S, 2 ≤ (nbrs w S v).card := fun v hv => hc1 v hv
  -- Case 2: a vertex of degree 2 with both neighbours of degree 3
  by_cases hc2 : ∃ x ∈ S, (nbrs w S x).card = 2 ∧ ∀ y ∈ nbrs w S x, (nbrs w S y).card = 3
  · obtain ⟨x, hx, hd, h3⟩ := hc2
    obtain ⟨y₁, y₂, hcfg⟩ := case2_structure hx hd h3
    have hy₁ := mem_of_mem_nbrs (mem_pair_left' hcfg.nx)
    have hy₂ := mem_of_mem_nbrs (mem_pair_right' hcfg.nx)
    by_cases hb₁ : Bad Exc w (S \ {x, y₁})
    · exact hfam.f2 S x y₁ y₂ hset hcfg hb₁
    by_cases hb₂ : Bad Exc w (S \ {x, y₂})
    · exact hfam.f2 S x y₂ y₁ hset hcfg.swap hb₂
    have e₁ := good _ (pair_subset' hx hy₁) (insert_nonempty _ _) hb₁
    have e₂ := good _ (pair_subset' hx hy₂) (insert_nonempty _ _) hb₂
    rw [hcfg.phi_eq, mul_add]
    exact close_two (inv_alpha_pow_pos 3).le (inv_alpha_pow_pos 3).le
      (by rw [← two_mul]; exact ineq_case2.le) hβ0 e₁ e₂
  push_neg at hc2
  -- Case 3
  rcases case3_structure hg hH hmin (fun x hx hd => hc2 x hx hd) with
    hcyc | ⟨y, x₁, x₂, z, hcfg⟩ | ⟨y, x₁, x₂, x₃, z, hcfg⟩ | ⟨y, x₁, x₂, x₃, x₄, hcfg⟩
  · -- `H` is a cycle
    exact hfam.cyc S hset hcyc
  · -- Case 3a
    by_cases hb₁ : Bad Exc w (S \ {x₁, x₂})
    · exact hfam.f3a₁ S y x₁ x₂ z hset hcfg hb₁
    by_cases hb₂ : Bad Exc w (S \ {y, x₁, x₂, z})
    · exact hfam.f3a₂ S y x₁ x₂ z hset hcfg hb₂
    have e₁ := good _ (pair_subset' hcfg.hx₁ hcfg.hx₂) (insert_nonempty _ _) hb₁
    have e₂ := good _ (quad_subset' hcfg.hy hcfg.hx₁ hcfg.hx₂ hcfg.hz) (insert_nonempty _ _) hb₂
    rw [hcfg.phi_eq]
    exact close_two (inv_alpha_pow_pos 2).le (inv_alpha_pow_pos 5).le ineq_case3a hβ0 e₁ e₂
  · -- Case 3b
    have hset' : ({x₃, x₂, x₁, y} : Finset V) = {y, x₁, x₂, x₃} := by
      ext t; simp only [mem_insert, mem_singleton]; tauto
    by_cases hb₁ : Bad Exc w (S \ {x₁, x₂, x₃, z})
    · exact hfam.f3b S y x₁ x₂ x₃ z hset hcfg hb₁
    by_cases hb₂ : Bad Exc w (S \ {y, x₁, x₂, x₃})
    · exact hfam.f3b S z x₃ x₂ x₁ y hset hcfg.rev (by rw [hset']; exact hb₂)
    have e₁ := good _ (quad_subset' hcfg.hx₁ hcfg.hx₂ hcfg.hx₃ hcfg.hz) (insert_nonempty _ _) hb₁
    have e₂ := good _ (quad_subset' hcfg.hy hcfg.hx₁ hcfg.hx₂ hcfg.hx₃) (insert_nonempty _ _) hb₂
    rw [hcfg.phi_eq, mul_add]
    exact close_two (inv_alpha_pow_pos 4).le (inv_alpha_pow_pos 4).le
      (by rw [← two_mul]; exact ineq_case3b) hβ0 e₁ e₂
  · -- Case 3c
    by_cases hb₁ : Bad Exc w (S \ {x₁, x₂, x₃, x₄})
    · exact hfam.f3c₁ S y x₁ x₂ x₃ x₄ hset hcfg hb₁
    by_cases hb₂ : Bad Exc w (S \ {y, x₁, x₂, x₃})
    · exact hfam.f3c₂ S y x₁ x₂ x₃ x₄ hset hcfg hb₂
    have e₁ := good _ (quad_subset' hcfg.hx₁ hcfg.hx₂ hcfg.hx₃ hcfg.hx₄) (insert_nonempty _ _) hb₁
    have e₂ := good _ (quad_subset' hcfg.hy hcfg.hx₁ hcfg.hx₂ hcfg.hx₃) (insert_nonempty _ _) hb₂
    rw [hcfg.phi_eq]
    exact close_two (inv_alpha_pow_pos 3).le (inv_alpha_pow_pos 4).le ineq_case3c hβ0 e₁ e₂

/-- **The generic Theorem B** (`proof.md` Part A, §E1, D5). For girth `g ≥ 5`, a threshold
`0 ≤ β ≤ 1` and an exceptional predicate `Exc` whose members have `φ ≤ 1`: if the family
hypotheses `FamHyp` hold, then every non-exceptional member of the class `𝒢_g` has `φ ≤ β`. -/
theorem thmBGen {g : ℕ} {β : ℝ} (hg : 5 ≤ g) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hmem : MemberHyp Exc g w) (hfam : FamHyp Exc g β w) :
    ∀ S : Finset V, InClass g w S → ¬ Exc w S → phi w S ≤ β := by
  suffices key : ∀ n, IHBelow Exc g β w n by
    intro S hS hE
    exact key (S.card + 1) S (Nat.lt_succ_self _) hS hE
  intro n
  induction n with
  | zero => intro S hS; omega
  | succ n ih =>
    intro S hlt hS hE
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
    · exact ih S hlt' hS hE
    · exact thmB_step hg hβ0 hβ1 hmem hfam hS hE (heq ▸ ih)

/-- Every member of the class has `φ ≤ 1` (Theorem B together with the member data). -/
theorem phi_le_one_of_thmBGen {g : ℕ} {β : ℝ} (hg : 5 ≤ g) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hmem : MemberHyp Exc g w) (hfam : FamHyp Exc g β w) {S : Finset V} (hS : InClass g w S) :
    phi w S ≤ 1 := by
  by_cases hE : Exc w S
  · exact hmem S hS hE
  · exact (thmBGen hg hβ0 hβ1 hmem hfam S hS hE).trans hβ1

/-! ### Families that need no closure -/

/-- **Case 1 for `β ≥ α^{−1}`** (paper, Case 1): `φ(H) = α^{−(d(u)−1)} φ(H − z − u) ≤ α^{−1}` when
`d(u) ≥ 2`; when `d(u) = 1`, `H = K₂`, which must be exceptional. -/
theorem fam1_of_invAlpha {g : ℕ} {β : ℝ} (hβ : alpha⁻¹ ≤ β) (hβ1 : β ≤ 1)
    (hmem : MemberHyp Exc g w)
    (hK2 : ∀ S : Finset V, InClass g w S → S.card = 2 → Exc w S) : Fam1 Exc g β w := by
  intro S z u hset hcfg _
  have hzu : z ∈ nbrs w S u := nbrs_symm' hcfg.hz hcfg.mem_u
  by_cases hd : (nbrs w S u).card = 1
  · exfalso
    apply hset.nexc
    apply hK2 S hset.cls
    have hnu : nbrs w S u = {z} := by
      obtain ⟨a, ha⟩ := card_eq_one.1 hd
      rw [ha, mem_singleton] at hzu
      rw [ha, hzu]
    have hsub : S ⊆ {z, u} := by
      intro b hb
      by_contra hbK
      obtain ⟨v, hv, t, ht, hadj⟩ :=
        exists_boundary hset.cls.conn (mem_insert_self z {u}) hcfg.hz hb hbK
      have htv := (gAdj_iff.1 hadj).2
      rcases mem_insert.1 hv with e | hv'
      · rw [e, hcfg.nz, mem_singleton] at htv
        exact ht (by rw [htv]; simp)
      · rw [mem_singleton] at hv'
        rw [hv', hnu, mem_singleton] at htv
        exact ht (by rw [htv]; simp)
    rw [Subset.antisymm hsub (pair_subset' hcfg.hz hcfg.hu), card_pair hcfg.ne]
  · have hd2 : 1 ≤ (nbrs w S u).card - 1 := by have := hcfg.one_le; omega
    have h1 := child_le_one hβ1 hmem hset.cls hset.ih (pair_subset' hcfg.hz hcfg.hu)
      (insert_nonempty _ _)
    rw [hcfg.phi_eq]
    calc (alpha ^ ((nbrs w S u).card - 1))⁻¹ * phi w (S \ {z, u}) ≤ alpha⁻¹ * 1 :=
          mul_le_mul (ineq_case1 hd2) h1 (phi_nonneg _ _) inv_alpha_pos.le
      _ ≤ β := by rw [mul_one]; exact hβ

/-- **Case 3b for `β ≥ α^{−1}`** (paper, Case 3b): `φ(H) ≤ 2α^{−4} = α^{−1}`. -/
theorem fam3b_of_invAlpha {g : ℕ} {β : ℝ} (hβ : alpha⁻¹ ≤ β) (hβ1 : β ≤ 1)
    (hmem : MemberHyp Exc g w) : Fam3b Exc g β w := by
  intro S y x₁ x₂ x₃ z hset hcfg _
  have h₁ := child_le_one hβ1 hmem hset.cls hset.ih
    (quad_subset' hcfg.hx₁ hcfg.hx₂ hcfg.hx₃ hcfg.hz) (insert_nonempty _ _)
  have h₂ := child_le_one hβ1 hmem hset.cls hset.ih
    (quad_subset' hcfg.hy hcfg.hx₁ hcfg.hx₂ hcfg.hx₃) (insert_nonempty _ _)
  rw [hcfg.phi_eq]
  calc (alpha ^ 4)⁻¹ * (phi w (S \ {x₁, x₂, x₃, z}) + phi w (S \ {y, x₁, x₂, x₃}))
      ≤ (alpha ^ 4)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_alpha_pow_pos 4).le
    _ = alpha⁻¹ := by rw [mul_comm, ineq_case3b_eq]
    _ ≤ β := hβ

/-- **Cycles**: a cycle with `2j ≥ 2j₀` vertices has `φ ≤ 2α^{−j} ≤ 2α^{−j₀} ≤ β`; shorter cycles
must be exceptional. -/
theorem famCyc_of_large {g : ℕ} {β : ℝ} {j₀ : ℕ} (hnum : 2 * (alpha ^ j₀)⁻¹ ≤ β)
    (hsmall : ∀ S : Finset V, InClass g w S → (∀ v ∈ S, (nbrs w S v).card = 2) →
      Even S.card → S.card < 2 * j₀ → Exc w S) : FamCyc Exc g β w := by
  intro S hset h2
  obtain ⟨j, hj⟩ := hset.even
  by_cases hlt : S.card < 2 * j₀
  · exact absurd (hsmall S hset.cls h2 hset.even hlt) hset.nexc
  · calc phi w S ≤ 2 * (alpha ^ j)⁻¹ := phi_cycle_le hset.cls.conn h2 (by omega)
      _ ≤ 2 * (alpha ^ j₀)⁻¹ := ineq_cycle_anti (by omega)
      _ ≤ β := hnum

/-! ### The three instances -/

/-- **Theorem B** (`g = 5`, `β = α^{−1}`) **from its closure hypotheses**: the member data, `K₂` and
the short cycles (`C₆`) exceptional, and the five families of the paper's Lemma 3
(`𝓕₂`, `𝓕₃ₐ` twice, `𝓕₃c` twice). Cases 1 and 3b need no closure. -/
theorem thmB_of_closures (hmem : MemberHyp Exc 5 w)
    (hK2 : ∀ S : Finset V, InClass 5 w S → S.card = 2 → Exc w S)
    (hsmall : ∀ S : Finset V, InClass 5 w S → (∀ v ∈ S, (nbrs w S v).card = 2) →
      Even S.card → S.card < 8 → Exc w S)
    (h2 : Fam2 Exc 5 alpha⁻¹ w) (h3a₁ : Fam3a₁ Exc 5 alpha⁻¹ w) (h3a₂ : Fam3a₂ Exc 5 alpha⁻¹ w)
    (h3c₁ : Fam3c₁ Exc 5 alpha⁻¹ w) (h3c₂ : Fam3c₂ Exc 5 alpha⁻¹ w) :
    ∀ S : Finset V, InClass 5 w S → ¬ Exc w S → phi w S ≤ alpha⁻¹ :=
  thmBGen le_rfl inv_alpha_pos.le inv_alpha_le_one hmem
    ⟨famCyc_of_large (j₀ := 4) ineq_cycle8.le hsmall,
      fam1_of_invAlpha le_rfl inv_alpha_le_one hmem hK2, h2, h3a₁, h3a₂,
      fam3b_of_invAlpha le_rfl inv_alpha_le_one hmem, h3c₁, h3c₂⟩

/-- **Theorem B\*** (`g = 5`, `β = α^{−2}`) **from its closure hypotheses**: the member data, the
short cycles (`C₆`, `C₈`) exceptional, and the seven families. -/
theorem thmBStar_of_closures (hmem : MemberHyp Exc 5 w)
    (hsmall : ∀ S : Finset V, InClass 5 w S → (∀ v ∈ S, (nbrs w S v).card = 2) →
      Even S.card → S.card < 10 → Exc w S)
    (h1 : Fam1 Exc 5 (alpha ^ 2)⁻¹ w) (h2 : Fam2 Exc 5 (alpha ^ 2)⁻¹ w)
    (h3a₁ : Fam3a₁ Exc 5 (alpha ^ 2)⁻¹ w) (h3a₂ : Fam3a₂ Exc 5 (alpha ^ 2)⁻¹ w)
    (h3b : Fam3b Exc 5 (alpha ^ 2)⁻¹ w)
    (h3c₁ : Fam3c₁ Exc 5 (alpha ^ 2)⁻¹ w) (h3c₂ : Fam3c₂ Exc 5 (alpha ^ 2)⁻¹ w) :
    ∀ S : Finset V, InClass 5 w S → ¬ Exc w S → phi w S ≤ (alpha ^ 2)⁻¹ :=
  thmBGen le_rfl (inv_alpha_pow_pos 2).le inv_alpha_sq_le_one hmem
    ⟨famCyc_of_large (j₀ := 5) ineq_cycle10.le hsmall, h1, h2, h3a₁, h3a₂, h3b, h3c₁, h3c₂⟩

/-- **Theorem D5** (`g = 7`, `β = 0.529`) **from its closure hypotheses**: the member data, the short
cycles (`C₈`, `C₁₀`) exceptional, and the seven families. -/
theorem thmD5_of_closures (hmem : MemberHyp Exc 7 w)
    (hsmall : ∀ S : Finset V, InClass 7 w S → (∀ v ∈ S, (nbrs w S v).card = 2) →
      Even S.card → S.card < 12 → Exc w S)
    (h1 : Fam1 Exc 7 beta7 w) (h2 : Fam2 Exc 7 beta7 w)
    (h3a₁ : Fam3a₁ Exc 7 beta7 w) (h3a₂ : Fam3a₂ Exc 7 beta7 w) (h3b : Fam3b Exc 7 beta7 w)
    (h3c₁ : Fam3c₁ Exc 7 beta7 w) (h3c₂ : Fam3c₂ Exc 7 beta7 w) :
    ∀ S : Finset V, InClass 7 w S → ¬ Exc w S → phi w S ≤ beta7 :=
  thmBGen (by norm_num) beta7_pos.le beta7_le_one hmem
    ⟨famCyc_of_large (j₀ := 6) ineq_cycle12_D5 hsmall, h1, h2, h3a₁, h3a₂, h3b, h3c₁, h3c₂⟩

end Induction

end Eppstein
