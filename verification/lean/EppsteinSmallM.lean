import EppsteinMTools

/-!
# The six small graphs of Theorem M (Milestone 3)

The case analysis of Theorem M runs for every `n` (no computational base case, PLAN §4.5); it meets
six small graphs, all with `h(G, e) ≤ F(N)`:

| where | graph | bound | `F(N)` |
|---|---|---|---|
| Step 1, doubled `xy` | `D₄` (4-cycle, two opposite sides doubled) | 4 | `F(6) = 4` |
| Step 1, `x₂y₂` a digon | `D₆` | 4 | `F(8) = 4` |
| Step 3 | `K₄` | 2 | `F(4) = 2` |
| 5a | `K₃,₃` | 4 | `F(6) = 4` |
| 5c, four covered sides | the cube | 4 | `F(8) = 4` |
| 5c, two covered sides, `G₁ = D₄` | the Wagner graph | 4 | `F(8) = 4` |

Each graph is given by named vertices and their neighbour sets (as the case analysis finds them); no
identification with a fixed graph on `Fin k` is needed.

* `D₄`, `D₆`: every Hamilton cycle contains the edges at the vertices with two neighbours, which
  already number `n`, so there is one candidate cycle (`hcW_le_of_forced`).
* `K₄`, `K₃,₃`, cube, Wagner: the named vertices are closed under neighbours, so every Hamilton cycle
  lies in the listed edges; the "two of three" logic at each vertex, and for the cube and the Wagner
  graph the exclusion of two 4-cycles that would form a disconnected 2-factor (`IsHC.not_square`),
  leave exactly the Hamilton cycles (3, 6, 6, 5 patterns). This is checked over all `0/1` edge
  assignments by kernel `decide` (`k4_bits`, …), and every edge lies on at most 2 (`K₄`) or 4
  patterns.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-! ### Two general facts -/

/-- **No Hamilton cycle contains a 4-cycle** (when a fifth vertex exists). -/
theorem IsHC.not_square {C : Finset (Sym2 V)} (h : IsHC w S C) {v₁ v₂ v₃ v₄ t : V}
    (hd : [v₁, v₂, v₃, v₄, t].Nodup) (ht : t ∈ S) {e₁ e₂ e₃ e₄ : Sym2 V}
    (h₁ : s(v₁, v₂) = e₁) (h₂ : s(v₂, v₃) = e₂) (h₃ : s(v₃, v₄) = e₃) (h₄ : s(v₄, v₁) = e₄) :
    ¬ (e₁ ∈ C ∧ e₂ ∈ C ∧ e₃ ∈ C ∧ e₄ ∈ C) := by
  subst h₁ h₂ h₃ h₄
  rintro ⟨c1, c2, c3, c4⟩
  nodup_split hd
  obtain ⟨⟨d12, d13, d14, d1t⟩, ⟨d23, d24, d2t⟩, ⟨d34, d3t⟩, d4t⟩ := hd
  have hP : IsPathOf {s(v₁, v₂), s(v₂, v₃), s(v₃, v₄)} v₁ v₄ {v₂, v₃} := by
    refine isPathOf_of_pathE (l := [v₂, v₃]) ?_ ?_ ?_
    · simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
        LawfulSingleton.insert_empty_eq]
    · ext z; simp
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, List.nodup_nil, not_or]
      exact ⟨⟨d12, d13, d14, not_false⟩, ⟨d23, d24, not_false⟩, ⟨d34, not_false⟩, not_false,
        trivial⟩
  refine h.not_closed_path hP ?_ (by rw [Sym2.eq_swap]; exact c4) ?_ ht (Ne.symm d1t)
    (Ne.symm d4t) ?_
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun e => d24 (Sym2.congr_right.1 e).symm, fun e => ?_,
      fun e => d13 (Sym2.congr_left.1 e)⟩
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [d12 h1, d13 h1]
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨Ne.symm d2t, Ne.symm d3t⟩

/-- **Forced edges.** If the named vertices `K` are closed under neighbours and every Hamilton cycle
contains the `|K|` pairs `P`, there is one candidate cycle. -/
theorem hcW_le_of_forced {K : Finset V} {P : Finset (Sym2 V)} (e : Sym2 V)
    (hcl : ∀ x ∈ K, nbrs w S x ⊆ K) {a : V} (ha : a ∈ K) (haS : a ∈ S) (hK : K.card ≤ P.card)
    (hP : ∀ C, IsHC w S C → P ⊆ C) (hw : ∀ p ∈ P, 1 ≤ w p) : hcW w S e ≤ ∏ p ∈ P, w p :=
  (hcW_le_of_unique fun C hC _ => hC.eq_of_subset (hP C hC)
    ((card_le_card (hC.subset_of_closed hcl ha haS)).trans hK)).trans
    (prod_le_prod_of_subset_of_one_le' (erase_subset _ _) fun p hp _ => hw p hp)

theorem nbrs_sub {x p q : V} (h : nbrs w S x = {p, q}) {K : Finset V} (hp : p ∈ K) (hq : q ∈ K) :
    nbrs w S x ⊆ K := by
  rw [h]; intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption

theorem nbrs_sub3 {x p q r : V} (h : nbrs w S x = {p, q, r}) {K : Finset V} (hp : p ∈ K)
    (hq : q ∈ K) (hr : r ∈ K) : nbrs w S x ⊆ K := by
  rw [h]; intro t ht; simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

/-! ### `D₄` and `D₆` -/

/-- **`D₄`**: the 4-cycle `u v y x` with `uv` and `xy` doubled; `h(D₄, e) ≤ 4`. -/
theorem hcW_le_D4 {u v x y : V} (hu : u ∈ S) (hv : v ∈ S) (hnd : [u, v, x, y].Nodup)
    (nu : nbrs w S u = {v, x}) (nv : nbrs w S v = {u, y}) (nx : nbrs w S x = {u, y})
    (ny : nbrs w S y = {v, x}) (wuv : w s(u, v) = 2) (wux : w s(u, x) = 1) (wvy : w s(v, y) = 1)
    (wxy : w s(x, y) = 2) (e : Sym2 V) : hcW w S e ≤ 4 := by
  nodup_split hnd
  obtain ⟨⟨huv, hux, huy⟩, ⟨hvx, hvy⟩, hxy⟩ := hnd
  have hxS : x ∈ S := mem_S_of_nbrs (by rw [nu]; simp : x ∈ nbrs w S u)
  have hK : ∀ z ∈ ({u, v, x, y} : Finset V), nbrs w S z ⊆ {u, v, x, y} := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact nbrs_sub nu (by simp) (by simp)
    · exact nbrs_sub nv (by simp) (by simp)
    · exact nbrs_sub nx (by simp) (by simp)
    · exact nbrs_sub ny (by simp) (by simp)
  have p1 : s(u, x) ≠ s(u, v) := fun e => hvx (Sym2.congr_right.1 e).symm
  have p2 : s(u, x) ≠ s(v, y) := fun e => by
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [huv h, huy h]
  have p3 : s(u, x) ≠ s(x, y) := fun e => by
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hux h, huy h]
  have p4 : s(u, v) ≠ s(v, y) := fun e => by
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [huv h, huy h]
  have p5 : s(u, v) ≠ s(x, y) := fun e => by
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hux h, huy h]
  have p6 : s(v, y) ≠ s(x, y) := fun e => hvx (Sym2.congr_left.1 e)
  have hP : ({s(u, x), s(u, v), s(v, y), s(x, y)} : Finset (Sym2 V)).card = 4 := by
    rw [card_insert_of_not_mem (by simp [p1, p2, p3]), card_insert_of_not_mem (by simp [p4, p5]),
      card_pair p6]
  have hprod : ∏ p ∈ ({s(u, x), s(u, v), s(v, y), s(x, y)} : Finset (Sym2 V)), w p = 4 := by
    rw [prod_insert (by simp [p1, p2, p3]), prod_insert (by simp [p4, p5]), prod_pair p6, wux, wuv,
      wvy, wxy]
    norm_num
  refine (hcW_le_of_forced e hK (mem_insert_self u _) hu ?_ ?_ ?_).trans hprod.le
  · rw [hP]; exact card_le_four
  · intro C hC p hp
    obtain ⟨c1, c2⟩ := hC.forced hu nu
    obtain ⟨c3, c4⟩ := hC.forced hv nv
    obtain ⟨c5, c6⟩ := hC.forced hxS nx
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c2
    · exact c1
    · exact c4
    · exact c6
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega

/-- **`D₆`**: the digon `uv`, the edge `xy`, the digon `x₂y₂`; `h(D₆, e) ≤ 4`. -/
theorem hcW_le_D6 {u v x y x₂ y₂ : V} (hu : u ∈ S) (hv : v ∈ S) (hx₂ : x₂ ∈ S) (hy₂ : y₂ ∈ S)
    (hnd : [u, v, x, y, x₂, y₂].Nodup)
    (nu : nbrs w S u = {v, x}) (nv : nbrs w S v = {u, y}) (nx : nbrs w S x = {u, y, x₂})
    (ny : nbrs w S y = {v, x, y₂}) (nx₂ : nbrs w S x₂ = {x, y₂}) (ny₂ : nbrs w S y₂ = {y, x₂})
    (wuv : w s(u, v) = 2) (wux : w s(u, x) = 1) (wvy : w s(v, y) = 1) (wxx : w s(x, x₂) = 1)
    (wyy : w s(y, y₂) = 1) (wxy₂ : w s(x₂, y₂) = 2) (e : Sym2 V) : hcW w S e ≤ 4 := by
  nodup_split hnd
  obtain ⟨⟨huv, hux, huy, hux₂, huy₂⟩, ⟨hvx, hvy, hvx₂, hvy₂⟩, ⟨hxy, hxx₂, hxy₂⟩, ⟨hyx₂, hyy₂⟩,
    hx₂y₂⟩ := hnd
  have hK : ∀ z ∈ ({u, v, x, y, x₂, y₂} : Finset V), nbrs w S z ⊆ {u, v, x, y, x₂, y₂} := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact nbrs_sub nu (by simp) (by simp)
    · exact nbrs_sub nv (by simp) (by simp)
    · exact nbrs_sub3 nx (by simp) (by simp) (by simp)
    · exact nbrs_sub3 ny (by simp) (by simp) (by simp)
    · exact nbrs_sub nx₂ (by simp) (by simp)
    · exact nbrs_sub ny₂ (by simp) (by simp)
  set P : Finset (Sym2 V) := {s(u, x), s(u, v), s(v, y), s(x, x₂), s(x₂, y₂), s(y, y₂)} with hPdef
  have hn1 : s(u, x) ∉ ({s(u, v), s(v, y), s(x, x₂), s(x₂, y₂), s(y, y₂)} : Finset (Sym2 V)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by sym2_ne, by sym2_ne, by sym2_ne, by sym2_ne, by sym2_ne⟩
  have hn2 : s(u, v) ∉ ({s(v, y), s(x, x₂), s(x₂, y₂), s(y, y₂)} : Finset (Sym2 V)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by sym2_ne, by sym2_ne, by sym2_ne, by sym2_ne⟩
  have hn3 : s(v, y) ∉ ({s(x, x₂), s(x₂, y₂), s(y, y₂)} : Finset (Sym2 V)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by sym2_ne, by sym2_ne, by sym2_ne⟩
  have hn4 : s(x, x₂) ∉ ({s(x₂, y₂), s(y, y₂)} : Finset (Sym2 V)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by sym2_ne, by sym2_ne⟩
  have hn5 : s(x₂, y₂) ≠ s(y, y₂) := by sym2_ne
  have hPc : P.card = 6 := by
    rw [hPdef, card_insert_of_not_mem hn1, card_insert_of_not_mem hn2, card_insert_of_not_mem hn3,
      card_insert_of_not_mem hn4, card_pair hn5]
  have hprod : ∏ p ∈ P, w p = 4 := by
    rw [hPdef, prod_insert hn1, prod_insert hn2, prod_insert hn3, prod_insert hn4, prod_pair hn5,
      wux, wuv, wvy, wxx, wxy₂, wyy]
    norm_num
  refine (hcW_le_of_forced e hK (mem_insert_self u _) hu ?_ ?_ ?_).trans hprod.le
  · rw [hPc]; exact card_le_six
  · intro C hC p hp
    obtain ⟨c1, c2⟩ := hC.forced hu nu
    obtain ⟨c3, c4⟩ := hC.forced hv nv
    obtain ⟨c5, c6⟩ := hC.forced hx₂ nx₂
    obtain ⟨c7, c8⟩ := hC.forced hy₂ ny₂
    rw [hPdef] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c2
    · exact c1
    · exact c4
    · rw [Sym2.eq_swap]; exact c5
    · exact c6
    · rw [Sym2.eq_swap]; exact c7
  · intro p hp
    rw [hPdef] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### `K₄` -/

/-- The three Hamilton cycles of `K₄` on the edge list `ab, ac, ad, bc, bd, cd`. -/
def k4Pats : List (List Bool) :=
  [[false, true, true, true, true, false], [true, false, true, true, false, true],
    [true, true, false, false, true, true]]

def k4Check : Bool :=
  allB fun x0 => allB fun x1 => allB fun x2 => allB fun x3 => allB fun x4 => allB fun x5 =>
    !(two3b x0 x1 x2 && two3b x0 x3 x4 && two3b x1 x3 x5 && two3b x2 x4 x5) ||
      decide ([x0, x1, x2, x3, x4, x5] ∈ k4Pats)

theorem k4_bits (x0 x1 x2 x3 x4 x5 : Bool) (h1 : two3b x0 x1 x2 = true)
    (h2 : two3b x0 x3 x4 = true) (h3 : two3b x1 x3 x5 = true) (h4 : two3b x2 x4 x5 = true) :
    [x0, x1, x2, x3, x4, x5] ∈ k4Pats := by
  have h : k4Check = true := by decide
  simp only [k4Check, allB_iff] at h
  simpa [h1, h2, h3, h4] using h x0 x1 x2 x3 x4 x5

/-- **`K₄`**: `h(K₄, e) ≤ 2`. -/
theorem hcW_le_K4 (hs : IsSimpleMG w S) {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hnd : [a, b, c, d].Nodup) (na : nbrs w S a = {b, c, d})
    (nb : nbrs w S b = {a, c, d}) (nc : nbrs w S c = {a, b, d}) (ndd : nbrs w S d = {a, b, c})
    (e : Sym2 V) : hcW w S e ≤ 2 := by
  nodup_split hnd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd
  refine hcW_le_of_pats_all [s(a, b), s(a, c), s(a, d), s(b, c), s(b, d), s(c, d)] k4Pats 2 6
    ?_ ?_ ?_ (by simp) (by decide)
  · refine hc_subset_of_closed (K := {a, b, c, d}) ?_ (mem_insert_self a _) ha
    intro x hx t ht
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [na] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp
    · rw [nb] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nc] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [ndd] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (w_eq_one_of_nbrs hs ha (by rw [na]; simp)).le
    · exact (w_eq_one_of_nbrs hs ha (by rw [na]; simp)).le
    · exact (w_eq_one_of_nbrs hs ha (by rw [na]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb (by rw [nb]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb (by rw [nb]; simp)).le
    · exact (w_eq_one_of_nbrs hs hc (by rw [nc]; simp)).le
  · intro C hC
    simp only [List.map_cons, List.map_nil]
    exact k4_bits _ _ _ _ _ _ (hC.two3b_at ha na hbc hbd hcd rfl rfl rfl)
      (hC.two3b_at hb nb hac had hcd Sym2.eq_swap rfl rfl)
      (hC.two3b_at hc nc hab had hbd Sym2.eq_swap Sym2.eq_swap rfl)
      (hC.two3b_at hd ndd hab hac hbc Sym2.eq_swap Sym2.eq_swap Sym2.eq_swap)

/-! ### `K₃,₃` -/

/-- The six Hamilton cycles of `K₃,₃` on the list `ab, bc, cd, da, az, cz, bz', dz', zz'`. -/
def k33Pats : List (List Bool) :=
  [[true, false, true, false, true, true, true, true, false],
    [false, true, false, true, true, true, true, true, false],
    [false, true, true, true, true, false, true, false, true],
    [true, false, true, true, false, true, true, false, true],
    [true, true, true, false, true, false, false, true, true],
    [true, true, false, true, false, true, false, true, true]]

def k33Check : Bool :=
  allB fun x0 => allB fun x1 => allB fun x2 => allB fun x3 => allB fun x4 => allB fun x5 =>
  allB fun x6 => allB fun x7 => allB fun x8 =>
    !(two3b x0 x3 x4 && two3b x0 x1 x6 && two3b x1 x2 x5 && two3b x3 x2 x7 && two3b x4 x5 x8 &&
      two3b x6 x7 x8) || decide ([x0, x1, x2, x3, x4, x5, x6, x7, x8] ∈ k33Pats)

theorem k33_bits (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool) (h1 : two3b x0 x3 x4 = true)
    (h2 : two3b x0 x1 x6 = true) (h3 : two3b x1 x2 x5 = true) (h4 : two3b x3 x2 x7 = true)
    (h5 : two3b x4 x5 x8 = true) (h6 : two3b x6 x7 x8 = true) :
    [x0, x1, x2, x3, x4, x5, x6, x7, x8] ∈ k33Pats := by
  have h : k33Check = true := by decide
  simp only [k33Check, allB_iff] at h
  simpa [h1, h2, h3, h4, h5, h6] using h x0 x1 x2 x3 x4 x5 x6 x7 x8

/-- **`K₃,₃`** (Step 5a: the square `abcd`, `a' = c' = z`, `b' = d' = z'`): `h(K₃,₃, e) ≤ 4`. -/
theorem hcW_le_K33 (hs : IsSimpleMG w S) {a b c d z z' : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (hz : z ∈ S) (hz' : z' ∈ S) (hnd : [a, b, c, d, z, z'].Nodup)
    (na : nbrs w S a = {b, d, z}) (nb : nbrs w S b = {a, c, z'}) (nc : nbrs w S c = {b, d, z})
    (ndd : nbrs w S d = {a, c, z'}) (nz : nbrs w S z = {a, c, z'})
    (nz' : nbrs w S z' = {b, d, z}) (e : Sym2 V) : hcW w S e ≤ 4 := by
  nodup_split hnd
  obtain ⟨⟨hab, hac, had, haz, haz'⟩, ⟨hbc, hbd, hbz, hbz'⟩, ⟨hcd, hcz, hcz'⟩, ⟨hdz, hdz'⟩,
    hzz'⟩ := hnd
  refine hcW_le_of_pats_all [s(a, b), s(b, c), s(c, d), s(d, a), s(a, z), s(c, z), s(b, z'),
    s(d, z'), s(z, z')] k33Pats 4 9 ?_ ?_ ?_ (by simp) (by decide)
  · refine hc_subset_of_closed (K := {a, b, c, d, z, z'}) ?_ (mem_insert_self a _) ha
    intro x hx t ht
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [na] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nb] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nc] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [ndd] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nz] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nz'] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (w_eq_one_of_nbrs hs ha (by rw [na]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb (by rw [nb]; simp)).le
    · exact (w_eq_one_of_nbrs hs hc (by rw [nc]; simp)).le
    · exact (w_eq_one_of_nbrs hs hd (by rw [ndd]; simp)).le
    · exact (w_eq_one_of_nbrs hs ha (by rw [na]; simp)).le
    · exact (w_eq_one_of_nbrs hs hc (by rw [nc]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb (by rw [nb]; simp)).le
    · exact (w_eq_one_of_nbrs hs hd (by rw [ndd]; simp)).le
    · exact (w_eq_one_of_nbrs hs hz (by rw [nz]; simp)).le
  · intro C hC
    simp only [List.map_cons, List.map_nil]
    exact k33_bits _ _ _ _ _ _ _ _ _ (hC.two3b_at ha na hbd hbz hdz rfl Sym2.eq_swap rfl)
      (hC.two3b_at hb nb hac haz' hcz' Sym2.eq_swap rfl rfl)
      (hC.two3b_at hc nc hbd hbz hdz Sym2.eq_swap rfl rfl)
      (hC.two3b_at hd ndd hac haz' hcz' rfl Sym2.eq_swap rfl)
      (hC.two3b_at hz nz hac haz' hcz' Sym2.eq_swap Sym2.eq_swap rfl)
      (hC.two3b_at hz' nz' hbd hbz hdz Sym2.eq_swap Sym2.eq_swap Sym2.eq_swap)

/-! ### The cube -/

/-- The six Hamilton cycles of the cube on the list
`ab, bc, cd, da, aa', bb', cc', dd', a'b', b'c', c'd', d'a'`. -/
def cubePats : List (List Bool) :=
  [[false, true, false, true, true, true, true, true, true, false, true, false],
    [true, true, true, false, true, false, false, true, true, true, true, false],
    [true, false, true, false, true, true, true, true, false, true, false, true],
    [true, true, false, true, false, false, true, true, true, true, false, true],
    [true, false, true, true, false, true, true, false, true, false, true, true],
    [false, true, true, true, true, true, false, false, false, true, true, true]]

def cubeCheck : Bool :=
  allB fun x0 => allB fun x1 => allB fun x2 => allB fun x3 => allB fun x4 => allB fun x5 =>
  allB fun x6 => allB fun x7 => allB fun x8 => allB fun x9 => allB fun x10 => allB fun x11 =>
    !(two3b x0 x3 x4 && two3b x0 x1 x5 && two3b x1 x2 x6 && two3b x3 x2 x7 &&
      two3b x4 x8 x11 && two3b x5 x8 x9 && two3b x6 x9 x10 && two3b x7 x10 x11 &&
      !(x0 && x1 && x2 && x3) && !(x0 && x5 && x8 && x4) && !(x1 && x6 && x9 && x5)) ||
      decide ([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] ∈ cubePats)

theorem cube_bits (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Bool) (h1 : two3b x0 x3 x4 = true)
    (h2 : two3b x0 x1 x5 = true) (h3 : two3b x1 x2 x6 = true) (h4 : two3b x3 x2 x7 = true)
    (h5 : two3b x4 x8 x11 = true) (h6 : two3b x5 x8 x9 = true) (h7 : two3b x6 x9 x10 = true)
    (h8 : two3b x7 x10 x11 = true) (f1 : (x0 && x1 && x2 && x3) = false)
    (f2 : (x0 && x5 && x8 && x4) = false) (f3 : (x1 && x6 && x9 && x5) = false) :
    [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] ∈ cubePats := by
  have h : cubeCheck = true := by decide
  simp only [cubeCheck, allB_iff] at h
  simpa [h1, h2, h3, h4, h5, h6, h7, h8, f1, f2, f3] using h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11

/-- **The cube** (Step 5c, four covered sides: the square `abcd` and the square `a'b'c'd'` of its
ports): `h(Q₃, e) ≤ 4`. -/
theorem hcW_le_cube (hs : IsSimpleMG w S) {a b c d a₁ b₁ c₁ d₁ : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (ha₁ : a₁ ∈ S) (hb₁ : b₁ ∈ S) (hc₁ : c₁ ∈ S) (hd₁ : d₁ ∈ S)
    (hnd : [a, b, c, d, a₁, b₁, c₁, d₁].Nodup)
    (na : nbrs w S a = {b, d, a₁}) (nb : nbrs w S b = {a, c, b₁}) (nc : nbrs w S c = {b, d, c₁})
    (ndd : nbrs w S d = {a, c, d₁}) (na₁ : nbrs w S a₁ = {a, b₁, d₁})
    (nb₁ : nbrs w S b₁ = {b, a₁, c₁}) (nc₁ : nbrs w S c₁ = {c, b₁, d₁})
    (nd₁ : nbrs w S d₁ = {d, c₁, a₁}) (e : Sym2 V) : hcW w S e ≤ 4 := by
  have hnd' := hnd
  nodup_split hnd'
  obtain ⟨⟨hab, hac, had, haa₁, hab₁, hac₁, had₁⟩, ⟨hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁⟩,
    ⟨hcd, hca₁, hcb₁, hcc₁, hcd₁⟩, ⟨hda₁, hdb₁, hdc₁, hdd₁⟩, ⟨ha₁b₁, ha₁c₁, ha₁d₁⟩,
    ⟨hb₁c₁, hb₁d₁⟩, hc₁d₁⟩ := hnd'
  refine hcW_le_of_pats_all [s(a, b), s(b, c), s(c, d), s(d, a), s(a, a₁), s(b, b₁), s(c, c₁),
    s(d, d₁), s(a₁, b₁), s(b₁, c₁), s(c₁, d₁), s(d₁, a₁)] cubePats 4 12 ?_ ?_ ?_ (by simp) (by decide)
  · refine hc_subset_of_closed (K := {a, b, c, d, a₁, b₁, c₁, d₁}) ?_ (mem_insert_self a _) ha
    intro x hx t ht
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [na] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nb] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nc] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [ndd] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [na₁] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nb₁] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nc₁] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nd₁] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (w_eq_one_of_nbrs hs ha (by rw [na]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb (by rw [nb]; simp)).le
    · exact (w_eq_one_of_nbrs hs hc (by rw [nc]; simp)).le
    · exact (w_eq_one_of_nbrs hs hd (by rw [ndd]; simp)).le
    · exact (w_eq_one_of_nbrs hs ha (by rw [na]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb (by rw [nb]; simp)).le
    · exact (w_eq_one_of_nbrs hs hc (by rw [nc]; simp)).le
    · exact (w_eq_one_of_nbrs hs hd (by rw [ndd]; simp)).le
    · exact (w_eq_one_of_nbrs hs ha₁ (by rw [na₁]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb₁ (by rw [nb₁]; simp)).le
    · exact (w_eq_one_of_nbrs hs hc₁ (by rw [nc₁]; simp)).le
    · exact (w_eq_one_of_nbrs hs hd₁ (by rw [nd₁]; simp)).le
  · intro C hC
    simp only [List.map_cons, List.map_nil]
    exact cube_bits _ _ _ _ _ _ _ _ _ _ _ _ (hC.two3b_at ha na hbd hba₁ hda₁ rfl Sym2.eq_swap rfl)
      (hC.two3b_at hb nb hac hab₁ hcb₁ Sym2.eq_swap rfl rfl)
      (hC.two3b_at hc nc hbd hbc₁ hdc₁ Sym2.eq_swap rfl rfl)
      (hC.two3b_at hd ndd hac had₁ hcd₁ rfl Sym2.eq_swap rfl)
      (hC.two3b_at ha₁ na₁ hab₁ had₁ hb₁d₁ Sym2.eq_swap rfl Sym2.eq_swap)
      (hC.two3b_at hb₁ nb₁ hba₁ hbc₁ ha₁c₁ Sym2.eq_swap Sym2.eq_swap rfl)
      (hC.two3b_at hc₁ nc₁ hcb₁ hcd₁ hb₁d₁ Sym2.eq_swap Sym2.eq_swap rfl)
      (hC.two3b_at hd₁ nd₁ hdc₁ hda₁ (Ne.symm ha₁c₁) Sym2.eq_swap Sym2.eq_swap rfl)
      (not_all4 (hC.not_square (t := a₁) (by nodup_tac) ha₁ rfl rfl rfl rfl))
      (not_all4 (hC.not_square (v₁ := a) (v₂ := b) (v₃ := b₁) (v₄ := a₁) (t := c) (by nodup_tac)
        hc rfl rfl Sym2.eq_swap Sym2.eq_swap))
      (not_all4 (hC.not_square (v₁ := b) (v₂ := c) (v₃ := c₁) (v₄ := b₁) (t := a) (by nodup_tac)
        ha rfl rfl Sym2.eq_swap Sym2.eq_swap))

/-! ### The Wagner graph -/

/-- The five Hamilton cycles of the Wagner graph on the list
`ab, bc, cd, da, aa', bb', cc', dd', a'b', c'd', a'c', b'd'`. -/
def wagnerPats : List (List Bool) :=
  [[false, true, false, true, true, true, true, true, true, true, false, false],
    [true, false, true, false, true, true, true, true, false, false, true, true],
    [false, true, false, true, true, true, true, true, false, false, true, true],
    [true, true, false, true, false, false, true, true, true, false, true, true],
    [false, true, true, true, true, true, false, false, false, true, true, true]]

def wagnerCheck : Bool :=
  allB fun x0 => allB fun x1 => allB fun x2 => allB fun x3 => allB fun x4 => allB fun x5 =>
  allB fun x6 => allB fun x7 => allB fun x8 => allB fun x9 => allB fun x10 => allB fun x11 =>
    !(two3b x0 x3 x4 && two3b x0 x1 x5 && two3b x1 x2 x6 && two3b x3 x2 x7 &&
      two3b x4 x8 x10 && two3b x5 x8 x11 && two3b x6 x9 x10 && two3b x7 x9 x11 &&
      !(x0 && x1 && x2 && x3) && !(x0 && x5 && x8 && x4)) ||
      decide ([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] ∈ wagnerPats)

theorem wagner_bits (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Bool) (h1 : two3b x0 x3 x4 = true)
    (h2 : two3b x0 x1 x5 = true) (h3 : two3b x1 x2 x6 = true) (h4 : two3b x3 x2 x7 = true)
    (h5 : two3b x4 x8 x10 = true) (h6 : two3b x5 x8 x11 = true) (h7 : two3b x6 x9 x10 = true)
    (h8 : two3b x7 x9 x11 = true) (f1 : (x0 && x1 && x2 && x3) = false)
    (f2 : (x0 && x5 && x8 && x4) = false) :
    [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] ∈ wagnerPats := by
  have h : wagnerCheck = true := by decide
  simp only [wagnerCheck, allB_iff] at h
  simpa [h1, h2, h3, h4, h5, h6, h7, h8, f1, f2] using h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11

/-- **The Wagner graph** (Step 5c, sides `ab, cd` covered, `a'' = c'`, `b'' = d'`):
`h(V₈, e) ≤ 4`. -/
theorem hcW_le_wagner (hs : IsSimpleMG w S) {a b c d a₁ b₁ c₁ d₁ : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (ha₁ : a₁ ∈ S) (hb₁ : b₁ ∈ S) (hc₁ : c₁ ∈ S) (hd₁ : d₁ ∈ S)
    (hnd : [a, b, c, d, a₁, b₁, c₁, d₁].Nodup)
    (na : nbrs w S a = {b, d, a₁}) (nb : nbrs w S b = {a, c, b₁}) (nc : nbrs w S c = {b, d, c₁})
    (ndd : nbrs w S d = {a, c, d₁}) (na₁ : nbrs w S a₁ = {a, b₁, c₁})
    (nb₁ : nbrs w S b₁ = {b, a₁, d₁}) (nc₁ : nbrs w S c₁ = {c, d₁, a₁})
    (nd₁ : nbrs w S d₁ = {d, c₁, b₁}) (e : Sym2 V) : hcW w S e ≤ 4 := by
  have hnd' := hnd
  nodup_split hnd'
  obtain ⟨⟨hab, hac, had, haa₁, hab₁, hac₁, had₁⟩, ⟨hbc, hbd, hba₁, hbb₁, hbc₁, hbd₁⟩,
    ⟨hcd, hca₁, hcb₁, hcc₁, hcd₁⟩, ⟨hda₁, hdb₁, hdc₁, hdd₁⟩, ⟨ha₁b₁, ha₁c₁, ha₁d₁⟩,
    ⟨hb₁c₁, hb₁d₁⟩, hc₁d₁⟩ := hnd'
  refine hcW_le_of_pats_all [s(a, b), s(b, c), s(c, d), s(d, a), s(a, a₁), s(b, b₁), s(c, c₁),
    s(d, d₁), s(a₁, b₁), s(c₁, d₁), s(a₁, c₁), s(b₁, d₁)] wagnerPats 4 12 ?_ ?_ ?_ (by simp) (by decide)
  · refine hc_subset_of_closed (K := {a, b, c, d, a₁, b₁, c₁, d₁}) ?_ (mem_insert_self a _) ha
    intro x hx t ht
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [na] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nb] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nc] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [ndd] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [na₁] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nb₁] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nc₁] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rw [nd₁] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (w_eq_one_of_nbrs hs ha (by rw [na]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb (by rw [nb]; simp)).le
    · exact (w_eq_one_of_nbrs hs hc (by rw [nc]; simp)).le
    · exact (w_eq_one_of_nbrs hs hd (by rw [ndd]; simp)).le
    · exact (w_eq_one_of_nbrs hs ha (by rw [na]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb (by rw [nb]; simp)).le
    · exact (w_eq_one_of_nbrs hs hc (by rw [nc]; simp)).le
    · exact (w_eq_one_of_nbrs hs hd (by rw [ndd]; simp)).le
    · exact (w_eq_one_of_nbrs hs ha₁ (by rw [na₁]; simp)).le
    · exact (w_eq_one_of_nbrs hs hc₁ (by rw [nc₁]; simp)).le
    · exact (w_eq_one_of_nbrs hs ha₁ (by rw [na₁]; simp)).le
    · exact (w_eq_one_of_nbrs hs hb₁ (by rw [nb₁]; simp)).le
  · intro C hC
    simp only [List.map_cons, List.map_nil]
    exact wagner_bits _ _ _ _ _ _ _ _ _ _ _ _ (hC.two3b_at ha na hbd hba₁ hda₁ rfl Sym2.eq_swap rfl)
      (hC.two3b_at hb nb hac hab₁ hcb₁ Sym2.eq_swap rfl rfl)
      (hC.two3b_at hc nc hbd hbc₁ hdc₁ Sym2.eq_swap rfl rfl)
      (hC.two3b_at hd ndd hac had₁ hcd₁ rfl Sym2.eq_swap rfl)
      (hC.two3b_at ha₁ na₁ hab₁ hac₁ hb₁c₁ Sym2.eq_swap rfl rfl)
      (hC.two3b_at hb₁ nb₁ hba₁ hbd₁ ha₁d₁ Sym2.eq_swap Sym2.eq_swap rfl)
      (hC.two3b_at hc₁ nc₁ hcd₁ hca₁ (Ne.symm ha₁d₁) Sym2.eq_swap rfl Sym2.eq_swap)
      (hC.two3b_at hd₁ nd₁ hdc₁ hdb₁ (Ne.symm hb₁c₁) Sym2.eq_swap Sym2.eq_swap Sym2.eq_swap)
      (not_all4 (hC.not_square (t := a₁) (by nodup_tac) ha₁ rfl rfl rfl rfl))
      (not_all4 (hC.not_square (v₁ := a) (v₂ := b) (v₃ := b₁) (v₄ := a₁) (t := c) (by nodup_tac)
        hc rfl rfl Sym2.eq_swap Sym2.eq_swap))

end Eppstein
