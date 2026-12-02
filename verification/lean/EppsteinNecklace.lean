import EppsteinTotalIso
import EppsteinSmallMaxGraphs

/-!
# Necklaces: the lower bound `E(n) ≥ 2^⌊n/3⌋` (Milestone 6; `proof.md` Proposition D1)

A *bead* is `K₄ - e` (4 vertices, 2 Hamilton paths between the ends of `e`) or `K₃,₃ - e`
(6 vertices, 4 paths). A *necklace* is a cyclic sequence of at least two beads, the second end of
each bead joined to the first end of the next.

**Vertices.** The necklace with `a` beads `K₄ - e` followed by `b` beads `K₃,₃ - e` lives on the
proof layer over `ℕ × ℕ`: vertex `(i, p)` is position `p` of bead `i`, the missing edge of every bead
is `{0, 3}`, the ends are `0` and `3`, and `K₃,₃ - e` has parts `{0, 1, 2}`, `{3, 4, 5}`.
* `nkR a b j`: adjacency of the necklace on beads `j, …, a + b - 1` (closing edge
  `(a + b - 1, 3) — (j, 0)`); `nkW`, `nkS` its multiplicities and vertex set; `nkX a j` is bead `j`.
* The full necklace is `j = 0`. It is simple and cubic (`nk_cubic`).

**The product formula** (`nk_prod`, `necklace_hcTot`), proved for all `a, b` by the exact 2-edge-cut
product of `EppsteinTwoCut` (`Cut2Hyp.hcW_cut`), not by computation:
* bead `j` and the rest form a 2-edge-cut (`nk_cut2`);
* the side `G_X` is the full bead (`K₄` or `K₃,₃`), which has 2 or 4 Hamilton cycles through the
  added edge (`bead_hcW_K4`, `bead_hcW_K33`: `hcW_le_K4`/`hcW_le_K33` above, and the explicit
  cycles of `K₄`, `K₃,₃` with double counting below);
* the side `G_Y` is the necklace on the remaining beads (`nk_rest_agree`);
so `h = 2^a · 4^b`.

**The family** (`necklace_exists`): for every even `n ≥ 8` there is a cubic graph on `Fin n` with
exactly `2^⌊n/3⌋` Hamilton cycles (`a = 0, 1, 2` beads `K₄ - e` for `n ≡ 0, 4, 2 (mod 6)`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

/-! ### Definitions -/

/-- Adjacency of positions inside a bead, the missing edge being `{0, 3}`: `K₄ - e` on positions
`0, …, 3` if `small`, else `K₃,₃ - e` with parts `{0, 1, 2}` and `{3, 4, 5}`. -/
def nkIn (small : Prop) (p q : ℕ) : Prop :=
  p ≠ q ∧ ¬(p = 0 ∧ q = 3) ∧ ¬(p = 3 ∧ q = 0) ∧ (small ∨ (p < 3 ∧ 3 ≤ q) ∨ (3 ≤ p ∧ q < 3))

/-- **Adjacency of the necklace on beads `j, …, a + b - 1`**: inside a bead; `(i, 3) — (i + 1, 0)`;
and the closing edge `(a + b - 1, 3) — (j, 0)`. -/
def nkR (a b j : ℕ) (x y : ℕ × ℕ) : Prop :=
  (x.1 = y.1 ∧ nkIn (x.1 < a) x.2 y.2) ∨
  (x.2 = 3 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨ (x.2 = 0 ∧ y.2 = 3 ∧ x.1 = y.1 + 1) ∨
  (x.1 + 1 = a + b ∧ x.2 = 3 ∧ y.1 = j ∧ y.2 = 0) ∨
  (y.1 + 1 = a + b ∧ y.2 = 3 ∧ x.1 = j ∧ x.2 = 0)

instance (small : Prop) [Decidable small] (p q : ℕ) : Decidable (nkIn small p q) := by
  unfold nkIn; infer_instance

instance (a b j : ℕ) (x y : ℕ × ℕ) : Decidable (nkR a b j x y) := by
  unfold nkR; infer_instance

theorem nkIn_symm {s : Prop} {p q : ℕ} (h : nkIn s p q) : nkIn s q p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨Ne.symm h1, fun h => h3 ⟨h.2, h.1⟩, fun h => h2 ⟨h.2, h.1⟩, ?_⟩
  rcases h4 with h4 | h4 | h4
  · exact Or.inl h4
  · exact Or.inr (Or.inr ⟨h4.2, h4.1⟩)
  · exact Or.inr (Or.inl ⟨h4.2, h4.1⟩)

theorem nkR_symm {a b j : ℕ} {x y : ℕ × ℕ} (h : nkR a b j x y) : nkR a b j y x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1.symm, by rw [← h1]; exact nkIn_symm h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
  · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))

theorem nkR_comm (a b j : ℕ) (x y : ℕ × ℕ) : nkR a b j x y ↔ nkR a b j y x :=
  ⟨nkR_symm, nkR_symm⟩

theorem nkR_mk (a b j x1 x2 y1 y2 : ℕ) : nkR a b j (x1, x2) (y1, y2) ↔
    (x1 = y1 ∧ nkIn (x1 < a) x2 y2) ∨ (x2 = 3 ∧ y2 = 0 ∧ y1 = x1 + 1) ∨
      (x2 = 0 ∧ y2 = 3 ∧ x1 = y1 + 1) ∨ (x1 + 1 = a + b ∧ x2 = 3 ∧ y1 = j ∧ y2 = 0) ∨
      (y1 + 1 = a + b ∧ y2 = 3 ∧ x1 = j ∧ x2 = 0) := Iff.rfl

/-- The multiplicities of the necklace on beads `j, …, a + b - 1` (0 or 1). -/
def nkW (a b j : ℕ) : Sym2 (ℕ × ℕ) → ℕ :=
  Sym2.lift ⟨fun x y => if nkR a b j x y then 1 else 0,
    fun x y => if_congr (nkR_comm a b j x y) rfl rfl⟩

theorem nkW_mk (a b j : ℕ) (x y : ℕ × ℕ) :
    nkW a b j s(x, y) = if nkR a b j x y then 1 else 0 := Sym2.lift_mk _ _ _

theorem nkW_le_one (a b j : ℕ) (p : Sym2 (ℕ × ℕ)) : nkW a b j p ≤ 1 := by
  induction p using Sym2.ind with
  | h x y => rw [nkW_mk]; split_ifs <;> omega

/-- The vertices of beads `j, …, a + b - 1`. -/
def nkS (a b j : ℕ) : Finset (ℕ × ℕ) :=
  (Ico j (a + b) ×ˢ range 6).filter fun x => x.1 < a → x.2 < 4

theorem mem_nkS {a b j : ℕ} {x : ℕ × ℕ} :
    x ∈ nkS a b j ↔ j ≤ x.1 ∧ x.1 < a + b ∧ x.2 < 6 ∧ (x.1 < a → x.2 < 4) := by
  simp [nkS, and_assoc]

/-- The vertices of bead `j`. -/
def nkX (a j : ℕ) : Finset (ℕ × ℕ) :=
  ({j} ×ˢ range 6).filter fun x => x.1 < a → x.2 < 4

theorem mem_nkX {a j : ℕ} {x : ℕ × ℕ} :
    x ∈ nkX a j ↔ x.1 = j ∧ x.2 < 6 ∧ (x.1 < a → x.2 < 4) := by
  rw [nkX, mem_filter, mem_product, mem_singleton, mem_range, and_assoc]

/-- **A full bead**: `K₄` on positions `0, …, 3` if the bead index is below `a`, else `K₃,₃`. -/
def bkR (a : ℕ) (x y : ℕ × ℕ) : Prop :=
  x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (x.1 < a ∨ (x.2 < 3 ∧ 3 ≤ y.2) ∨ (3 ≤ x.2 ∧ y.2 < 3))

instance (a : ℕ) (x y : ℕ × ℕ) : Decidable (bkR a x y) := by unfold bkR; infer_instance

theorem bkR_mk (a x1 x2 y1 y2 : ℕ) : bkR a (x1, x2) (y1, y2) ↔
    x1 = y1 ∧ x2 ≠ y2 ∧ (x1 < a ∨ (x2 < 3 ∧ 3 ≤ y2) ∨ (3 ≤ x2 ∧ y2 < 3)) := Iff.rfl

theorem bkR_symm {a : ℕ} {x y : ℕ × ℕ} (h : bkR a x y) : bkR a y x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, Ne.symm h2, ?_⟩
  rcases h3 with h3 | h3 | h3
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr (Or.inr ⟨h3.2, h3.1⟩)
  · exact Or.inr (Or.inl ⟨h3.2, h3.1⟩)

/-- The multiplicities of the full beads. -/
def bkW (a : ℕ) : Sym2 (ℕ × ℕ) → ℕ :=
  Sym2.lift ⟨fun x y => if bkR a x y then 1 else 0,
    fun x y => if_congr ⟨bkR_symm, bkR_symm⟩ rfl rfl⟩

theorem bkW_mk (a : ℕ) (x y : ℕ × ℕ) : bkW a s(x, y) = if bkR a x y then 1 else 0 :=
  Sym2.lift_mk _ _ _

theorem bkW_le_one (a : ℕ) (p : Sym2 (ℕ × ℕ)) : bkW a p ≤ 1 := by
  induction p using Sym2.ind with
  | h x y => rw [bkW_mk]; split_ifs <;> omega

theorem isSimpleMG_of_le_one {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (h : ∀ p, w p ≤ 1) : IsSimpleMG w S := fun p hp => by
  have := h p
  have := (mem_edges.1 hp).2.1
  omega

/-! ### The beads -/

theorem K33_adj_iff : ∀ p q : Fin 6,
    K33.Adj p q ↔ (p.val ≠ q.val ∧ ((p.val < 3 ∧ 3 ≤ q.val) ∨ (3 ≤ p.val ∧ q.val < 3))) := by
  decide

theorem nk_wOf_ne_zero_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) : wOf G s(x, y) ≠ 0 ↔ G.Adj x y := by
  rw [wOf]
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not]

/-- Bead `j` as a full bead is isomorphic to `G` on `Fin m` along `p ↦ (j, p)`. -/
theorem isoOn_bead {m a j : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hS : ∀ p, p < m ↔ p < 6 ∧ (j < a → p < 4))
    (hadj : ∀ p q : Fin m, p ≠ q → (G.Adj p q ↔ bkR a (j, p.val) (j, q.val))) :
    IsoOn (fun p : Fin m => (j, p.val)) (wOf G) univ (bkW a) (nkX a j) := by
  refine ⟨fun p _ q _ e => Fin.ext (Prod.mk.inj e).2, ?_, fun p _ q _ hpq => ?_⟩
  · ext ⟨i, p⟩
    simp only [mem_image, mem_univ, true_and, mem_nkX, Prod.mk.injEq]
    constructor
    · rintro ⟨q, rfl, rfl⟩
      exact ⟨rfl, ((hS q.val).1 q.2).1, ((hS q.val).1 q.2).2⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨p, (hS p).2 ⟨h1, h2⟩⟩, rfl, rfl⟩
  · rw [nk_wOf_ne_zero_iff, hadj p q hpq, bkW_mk]
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]

/-- The neighbours inside a full bead, from the adjacency of positions. -/
theorem bead_nbrs {a j p q r s : ℕ} {m : ℕ} (hm6 : m ≤ 6)
    (hmS : ∀ t, t < m ↔ t < 6 ∧ (j < a → t < 4))
    (hp : p < m) (hq : q < m) (hr : r < m) (hs : s < m)
    (h : ∀ t, t < m → (bkR a (j, p) (j, t) ↔ t = q ∨ t = r ∨ t = s)) :
    nbrs (bkW a) (nkX a j) (j, p) = {(j, q), (j, r), (j, s)} := by
  ext ⟨i, t⟩
  simp only [mem_nbrs, bkW_mk, mem_nkX, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨-, ⟨hi, ht6, ht4⟩, hr'⟩
    rw [hi] at hr'
    have htm : t < m := (hmS t).2 ⟨ht6, fun h => ht4 (by rw [hi]; exact h)⟩
    rcases (h t htm).1 hr' with h1 | h1 | h1
    · exact Or.inl ⟨hi, h1⟩
    · exact Or.inr (Or.inl ⟨hi, h1⟩)
    · exact Or.inr (Or.inr ⟨hi, h1⟩)
  · have key : ∀ u, u < m → (u = q ∨ u = r ∨ u = s) →
        (¬(j = j ∧ u = p) ∧ (j = j ∧ u < 6 ∧ (j < a → u < 4)) ∧ bkR a (j, p) (j, u)) := by
      intro u hu hu'
      have hb := (h u hu).2 hu'
      refine ⟨fun e => ((bkR_mk a j p j u).1 hb).2.1 e.2.symm, ⟨rfl, (hmS u).1 hu⟩, hb⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2]
    · exact key q hq (Or.inl rfl)
    · exact key r hr (Or.inr (Or.inl rfl))
    · exact key s hs (Or.inr (Or.inr rfl))

/-- **`K₃,₃`**: a bead `K₃,₃ - e` has 4 Hamilton paths between the ends of `e`. -/
theorem bead_hcW_K33 {a j : ℕ} (hj : a ≤ j) : hcW (bkW a) (nkX a j) s((j, 0), (j, 3)) = 4 := by
  have hs : IsSimpleMG (bkW a) (nkX a j) := isSimpleMG_of_le_one (bkW_le_one a)
  have hmS : ∀ t, t < 6 ↔ t < 6 ∧ (j < a → t < 4) := fun t => by
    constructor
    · intro h; exact ⟨h, fun h' => by omega⟩
    · exact fun h => h.1
  have hm : ∀ p, p < 6 → (j, p) ∈ nkX a j := fun p hp => mem_nkX.2 ⟨rfl, (hmS p).1 hp⟩
  have hb : ∀ p t : ℕ, bkR a (j, p) (j, t) ↔ (p ≠ t ∧ ((p < 3 ∧ 3 ≤ t) ∨ (3 ≤ p ∧ t < 3))) := by
    intro p t
    rw [bkR_mk]
    constructor
    · rintro ⟨-, h1, h2 | h2⟩
      · omega
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨rfl, h1, Or.inr h2⟩
  have n1 := bead_nbrs (p := 1) (q := 4) (r := 5) (s := 3) le_rfl hmS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have n4 := bead_nbrs (p := 4) (q := 1) (r := 2) (s := 0) le_rfl hmS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have n2 := bead_nbrs (p := 2) (q := 4) (r := 5) (s := 3) le_rfl hmS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have n5 := bead_nbrs (p := 5) (q := 1) (r := 2) (s := 0) le_rfl hmS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have n3 := bead_nbrs (p := 3) (q := 1) (r := 2) (s := 0) le_rfl hmS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have n0 := bead_nbrs (p := 0) (q := 4) (r := 5) (s := 3) le_rfl hmS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have hle : ∀ e, hcW (bkW a) (nkX a j) e ≤ 4 := fun e =>
    hcW_le_K33 hs (hm 1 (by norm_num)) (hm 4 (by norm_num)) (hm 2 (by norm_num))
      (hm 5 (by norm_num)) (hm 3 (by norm_num)) (hm 0 (by norm_num)) (by simp) n1 n4 n2 n5 n3 n0 e
  have hiso : IsoOn (fun p : Fin 6 => (j, p.val)) (wOf K33) univ (bkW a) (nkX a j) :=
    isoOn_bead K33 hmS fun p q hpq => by
      rw [K33_adj_iff, hb]
  have htot : 6 ≤ hcTot (bkW a) (nkX a j) := by
    rw [hiso.hcTot_eq hs (isSimpleMG_wOf K33), hcTot_wOf]
    exact K33_six_le
  have h2 := two_mul_hcTot_of_simple hs (hm 0 (by norm_num)) n0 (by simp) (by simp) (by simp)
  have := hle s((j, 0), (j, 4))
  have := hle s((j, 0), (j, 5))
  have := hle s((j, 0), (j, 3))
  omega

/-- **`K₄`**: a bead `K₄ - e` has 2 Hamilton paths between the ends of `e`. -/
theorem bead_hcW_K4 {a j : ℕ} (hj : j < a) : hcW (bkW a) (nkX a j) s((j, 0), (j, 3)) = 2 := by
  have hs : IsSimpleMG (bkW a) (nkX a j) := isSimpleMG_of_le_one (bkW_le_one a)
  have hmS : ∀ t, t < 4 ↔ t < 6 ∧ (j < a → t < 4) := fun t => by
    constructor
    · intro h; exact ⟨by omega, fun _ => h⟩
    · exact fun h => h.2 hj
  have hm : ∀ p, p < 4 → (j, p) ∈ nkX a j := fun p hp => mem_nkX.2 ⟨rfl, (hmS p).1 hp⟩
  have hb : ∀ p t : ℕ, bkR a (j, p) (j, t) ↔ p ≠ t := by
    intro p t
    rw [bkR_mk]
    exact ⟨fun h => h.2.1, fun h => ⟨rfl, h, Or.inl hj⟩⟩
  have n0 := bead_nbrs (p := 0) (q := 1) (r := 2) (s := 3) (by norm_num) hmS (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have n1 := bead_nbrs (p := 1) (q := 0) (r := 2) (s := 3) (by norm_num) hmS (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have n2 := bead_nbrs (p := 2) (q := 0) (r := 1) (s := 3) (by norm_num) hmS (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have n3 := bead_nbrs (p := 3) (q := 0) (r := 1) (s := 2) (by norm_num) hmS (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun t ht => by rw [hb]; omega)
  have hle : ∀ e, hcW (bkW a) (nkX a j) e ≤ 2 := fun e =>
    hcW_le_K4 hs (hm 0 (by norm_num)) (hm 1 (by norm_num)) (hm 2 (by norm_num))
      (hm 3 (by norm_num)) (by simp) n0 n1 n2 n3 e
  have hiso : IsoOn (fun p : Fin 4 => (j, p.val)) (wOf K4) univ (bkW a) (nkX a j) :=
    isoOn_bead K4 hmS fun p q hpq => by
      rw [hb, SimpleGraph.top_adj]
      exact not_congr Fin.val_inj.symm
  have htot : 3 ≤ hcTot (bkW a) (nkX a j) := by
    rw [hiso.hcTot_eq hs (isSimpleMG_wOf K4), hcTot_wOf]
    exact K4_three_le
  have h2 := two_mul_hcTot_of_simple hs (hm 0 (by norm_num)) n0 (by simp) (by simp) (by simp)
  have := hle s((j, 0), (j, 1))
  have := hle s((j, 0), (j, 2))
  have := hle s((j, 0), (j, 3))
  omega

/-! ### The 2-edge-cut between bead `j` and the rest -/

theorem nkS_sdiff (a b j : ℕ) : nkS a b j \ nkX a j = nkS a b (j + 1) := by
  ext ⟨i, p⟩
  simp only [mem_sdiff, mem_nkS, mem_nkX]
  omega

theorem nkS_last {a b j : ℕ} (h : j + 1 = a + b) : nkS a b j = nkX a j := by
  ext ⟨i, p⟩
  simp only [mem_nkS, mem_nkX]
  omega

/-- **Bead `j` and the rest form a 2-edge-cut**: the edges leaving bead `j` are the closing edge
`(j, 0) — (a + b - 1, 3)` and `(j, 3) — (j + 1, 0)`. -/
theorem nk_cut2 {a b j : ℕ} (hj : j + 1 < a + b) :
    Cut2Hyp (nkW a b j) (nkS a b j) (nkX a j) (j, 0) (j, 3) (a + b - 1, 3) (j + 1, 0) where
  hX := fun x hx => by
    rw [mem_nkX] at hx
    rw [mem_nkS]
    omega
  hx₁ := mem_nkX.2 ⟨rfl, by norm_num, fun _ => by norm_num⟩
  hx₂ := mem_nkX.2 ⟨rfl, by norm_num, fun _ => by norm_num⟩
  hy₁ := mem_sdiff.2 ⟨mem_nkS.2 ⟨by simp only; omega, by simp only; omega, by norm_num,
    fun _ => by norm_num⟩, fun h => by rw [mem_nkX] at h; simp only at h; omega⟩
  hy₂ := mem_sdiff.2 ⟨mem_nkS.2 ⟨by simp only; omega, by simp only; omega, by norm_num,
    fun _ => by norm_num⟩, fun h => by rw [mem_nkX] at h; simp only at h; omega⟩
  hx := by simp
  hy := by simp
  hcut := by
    intro f hf
    obtain ⟨x, y, hx, hy, hyX, rfl, hw⟩ := cross_mk hf
    have hr : nkR a b j x y := by
      by_contra h
      rw [nkW_mk, if_neg h] at hw
      exact hw rfl
    rw [mem_nkX] at hx hyX
    rw [mem_nkS] at hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at hx hy hyX
    have hy1 : y1 ≠ j := fun h => hyX ⟨h, hy.2.2.1, hy.2.2.2⟩
    rw [nkR_mk] at hr
    simp only [mem_insert, mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
    rcases hr with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · omega
    · omega
    · omega
    · omega
    · omega
  hw₁ := by
    have : nkR a b j (j, 0) (a + b - 1, 3) :=
      (nkR_mk _ _ _ _ _ _ _).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl, rfl, rfl⟩))))
    rw [nkW_mk, if_pos this]
    exact one_ne_zero
  hw₂ := by
    have : nkR a b j (j, 3) (j + 1, 0) := (nkR_mk _ _ _ _ _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    rw [nkW_mk, if_pos this]
    exact one_ne_zero
  tX := ⟨(j, 1), mem_nkX.2 ⟨rfl, by norm_num, fun _ => by norm_num⟩, by simp, by simp⟩
  tY := ⟨(j + 1, 1), mem_sdiff.2 ⟨mem_nkS.2 ⟨by simp only; omega, by simp only; omega,
    by norm_num, fun _ => by norm_num⟩, fun h => by rw [mem_nkX] at h; simp only at h; omega⟩,
    by simp, by simp⟩

/-- **The side of bead `j`** is the full bead: adding `(j, 0) — (j, 3)` to bead `j`. -/
theorem nk_bead_agree {a b j : ℕ} (hj : j + 1 < a + b) :
    ∀ p ∈ (nkX a j).sym2, addEdge (nkW a b j) (j, 0) (j, 3) p = bkW a p := by
  intro p hp
  induction p using Sym2.ind with
  | h x y =>
    obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.1 hp
    rw [mem_nkX] at hx hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at hx hy
    obtain ⟨hx1, -, -⟩ := hx
    obtain ⟨hy1, -, -⟩ := hy
    rw [hx1, hy1, addEdge, nkW_mk, bkW_mk]
    by_cases he : s((j, x2), (j, y2)) = s((j, 0), (j, 3))
    · rw [if_pos he]
      have h03 : (x2 = 0 ∧ y2 = 3) ∨ (x2 = 3 ∧ y2 = 0) := by
        rcases Sym2.eq_iff.1 he with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      have hn : ¬ nkR a b j (j, x2) (j, y2) := by
        rw [nkR_mk]
        rintro (⟨-, h1, h2, h3, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · omega
        · omega
        · omega
        · omega
        · omega
      have hb : bkR a (j, x2) (j, y2) := (bkR_mk _ _ _ _ _).2 ⟨rfl, by omega, by omega⟩
      rw [if_neg hn, if_pos hb]
    · rw [if_neg he]
      have h03 : ¬((x2 = 0 ∧ y2 = 3) ∨ (x2 = 3 ∧ y2 = 0)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact he rfl
        · exact he Sym2.eq_swap
      refine if_congr ?_ rfl rfl
      rw [nkR_mk, bkR_mk]
      constructor
      · rintro (⟨-, h1, -, -, h4⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact ⟨rfl, h1, h4⟩
        · omega
        · omega
        · omega
        · omega
      · rintro ⟨-, h1, h4⟩
        exact Or.inl ⟨rfl, h1, fun h => h03 (Or.inl h), fun h => h03 (Or.inr h), h4⟩

/-- **The other side** is the necklace on beads `j + 1, …`: adding `(a + b - 1, 3) — (j + 1, 0)`
to the rest. -/
theorem nk_rest_agree {a b j : ℕ} (hj : j + 1 < a + b) :
    ∀ p ∈ (nkS a b (j + 1)).sym2,
      addEdge (nkW a b j) (a + b - 1, 3) (j + 1, 0) p = nkW a b (j + 1) p := by
  intro p hp
  induction p using Sym2.ind with
  | h x y =>
    obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.1 hp
    rw [mem_nkS] at hx hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at hx hy
    rw [addEdge, nkW_mk, nkW_mk]
    by_cases he : s((x1, x2), (y1, y2)) = s((a + b - 1, 3), (j + 1, 0))
    · rw [if_pos he]
      have hxy : (x1 = a + b - 1 ∧ x2 = 3 ∧ y1 = j + 1 ∧ y2 = 0) ∨
          (x1 = j + 1 ∧ x2 = 0 ∧ y1 = a + b - 1 ∧ y2 = 3) := by
        rcases Sym2.eq_iff.1 he with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      have hn : ¬ nkR a b j (x1, x2) (y1, y2) := by
        rw [nkR_mk]
        rintro (⟨h0, h1, h2, h3, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ |
          ⟨h1, h2, h3, h4⟩)
        · omega
        · omega
        · omega
        · omega
        · omega
      have hp' : nkR a b (j + 1) (x1, x2) (y1, y2) := by
        rw [nkR_mk]
        rcases hxy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h2, h3, h4⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h4, h1, h2⟩)))
      rw [if_neg hn, if_pos hp']
    · rw [if_neg he]
      have hne : ¬((x1 = a + b - 1 ∧ x2 = 3 ∧ y1 = j + 1 ∧ y2 = 0) ∨
          (x1 = j + 1 ∧ x2 = 0 ∧ y1 = a + b - 1 ∧ y2 = 3)) := by
        rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact he (by rw [h1, h2, h3, h4])
        · exact he (by rw [h1, h2, h3, h4, Sym2.eq_swap])
      refine if_congr ?_ rfl rfl
      rw [nkR_mk, nkR_mk]
      constructor
      · rintro (h | h | h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exfalso; omega
        · exfalso; omega
      · rintro (h | h | h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact absurd (Or.inl ⟨by omega, h2, h3, h4⟩) hne
        · exact absurd (Or.inr ⟨h3, h4, by omega, h2⟩) hne

/-- **The last bead** with its closing edge is the full bead. -/
theorem nk_last_agree {a b j : ℕ} (hj : j + 1 = a + b) :
    ∀ p ∈ (nkX a j).sym2, nkW a b j p = bkW a p := by
  intro p hp
  induction p using Sym2.ind with
  | h x y =>
    obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.1 hp
    rw [mem_nkX] at hx hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at hx hy
    obtain ⟨hx1, -, -⟩ := hx
    obtain ⟨hy1, -, -⟩ := hy
    rw [hx1, hy1, nkW_mk, bkW_mk]
    refine if_congr ?_ rfl rfl
    rw [nkR_mk, bkR_mk]
    constructor
    · rintro (⟨-, h1, -, -, h4⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h2, -, h4⟩ | ⟨-, h2, -, h4⟩)
      · exact ⟨rfl, h1, h4⟩
      · omega
      · omega
      · exact ⟨rfl, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
      · exact ⟨rfl, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · rintro ⟨-, h1, h4⟩
      by_cases k1 : x2 = 3 ∧ y2 = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, k1.1, rfl, k1.2⟩)))
      by_cases k2 : x2 = 0 ∧ y2 = 3
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, k2.2, rfl, k2.1⟩)))
      exact Or.inl ⟨rfl, h1, k2, k1, h4⟩

/-! ### The product formula -/

/-- **The product formula**: the necklace on beads `j, …, a + b - 1` has
`∏ (2 or 4)` Hamilton cycles through its closing edge. -/
theorem nk_prod {a b : ℕ} : ∀ m j : ℕ, j + m + 1 = a + b →
    hcW (nkW a b j) (nkS a b j) s((j, 0), (a + b - 1, 3)) =
      ∏ i ∈ Ico j (a + b), (if i < a then 2 else 4)
  | 0, j, h => by
    rw [nkS_last (by omega), hcW_congr (nk_last_agree (by omega)),
      show a + b - 1 = j by omega, show Ico j (a + b) = {j} by ext; simp; omega, prod_singleton]
    split_ifs with hja
    · exact bead_hcW_K4 hja
    · exact bead_hcW_K33 (by omega)
  | m + 1, j, h => by
    have hj : j + 1 < a + b := by omega
    have H := nk_cut2 (a := a) (b := b) hj
    have hw2 : nkR a b j (j, 3) (j + 1, 0) :=
      (nkR_mk _ _ _ _ _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    rw [H.hcW_cut, nkW_mk, if_pos hw2, one_mul, hcW_congr (nk_bead_agree hj), nkS_sdiff,
      hcW_congr (nk_rest_agree hj), Sym2.eq_swap (a := (a + b - 1, 3)),
      nk_prod m (j + 1) (by omega), prod_eq_prod_Ico_succ_bot (show j < a + b by omega)]
    congr 1
    split_ifs with hja
    · exact bead_hcW_K4 hja
    · exact bead_hcW_K33 (by omega)

/-- **The Hamilton cycles of a necklace**: `h = 2^a · 4^b`. -/
theorem necklace_hcTot {a b : ℕ} (hk : 2 ≤ a + b) :
    hcTot (nkW a b 0) (nkS a b 0) = 2 ^ a * 4 ^ b := by
  have H := nk_cut2 (a := a) (b := b) (j := 0) (by omega)
  have hw : nkW a b 0 s((0, 0), (a + b - 1, 3)) = 1 := by
    have : nkR a b 0 (0, 0) (a + b - 1, 3) :=
      (nkR_mk _ _ _ _ _ _ _).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl, rfl, rfl⟩))))
    rw [nkW_mk, if_pos this]
  rw [hcTot_eq_hcW_of_forced hw fun C hC => (H.mem_cut hC).1, nk_prod (a + b - 1) 0 (by omega),
    ← range_eq_Ico, ← prod_range_mul_prod_Ico _ (show a ≤ a + b by omega),
    prod_congr rfl fun i hi => if_pos (mem_range.1 hi), prod_const, card_range,
    prod_congr rfl fun i hi => if_neg (by simp at hi; omega), prod_const, Nat.card_Ico,
    Nat.add_sub_cancel_left]

/-! ### The necklace is simple and cubic -/

/-- The three neighbours of `(i, p)` in the full necklace. -/
def nkNb (a b i p : ℕ) : Finset (ℕ × ℕ) :=
  if p = 0 then
    {(i, if i < a then 1 else 4), (i, if i < a then 2 else 5),
      (if i = 0 then a + b - 1 else i - 1, 3)}
  else if p = 3 then {(i, 1), (i, 2), (if i + 1 = a + b then 0 else i + 1, 0)}
  else if i < a then {(i, 0), (i, 3), (i, 3 - p)}
  else if p < 3 then {(i, 3), (i, 4), (i, 5)}
  else {(i, 0), (i, 1), (i, 2)}

theorem nk_nbrs {a b i p : ℕ} (hk : 2 ≤ a + b) (hv : (i, p) ∈ nkS a b 0) :
    nbrs (nkW a b 0) (nkS a b 0) (i, p) = nkNb a b i p := by
  rw [mem_nkS] at hv
  simp only at hv
  obtain ⟨-, hi, hp6, hp4⟩ := hv
  ext ⟨i', p'⟩
  simp only [mem_nbrs, nkW_mk, mem_nkS, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
    nkR_mk]
  interval_cases p <;> simp only [nkNb] <;> split_ifs <;> (try contradiction) <;> simp [nkIn] <;>
    omega

theorem card_three {α : Type*} [DecidableEq α] {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : ({x, y, z} : Finset α).card = 3 :=
  card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩

theorem card_nkNb {a b i p : ℕ} (hk : 2 ≤ a + b) (hv : (i, p) ∈ nkS a b 0) :
    (nkNb a b i p).card = 3 := by
  rw [mem_nkS] at hv
  simp only at hv
  obtain ⟨-, hi, hp6, hp4⟩ := hv
  unfold nkNb
  split_ifs <;> exact card_three (by simp only [ne_eq, Prod.mk.injEq]; omega)
    (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)

/-- **The necklace is simple and cubic.** -/
theorem nk_cubic {a b : ℕ} (hk : 2 ≤ a + b) : IsCubicMG (nkW a b 0) (nkS a b 0) := by
  have hs : IsSimpleMG (nkW a b 0) (nkS a b 0) := isSimpleMG_of_le_one (nkW_le_one a b 0)
  refine ⟨fun v hv => ?_, fun p _ => (nkW_le_one a b 0 p).trans (by norm_num)⟩
  obtain ⟨i, p⟩ := v
  rw [deg_eq_sum_nbrs, sum_congr rfl fun t ht => w_eq_one_of_nbrs hs hv ht, sum_const,
    smul_eq_mul, mul_one, nk_nbrs hk hv, card_nkNb hk hv]

theorem card_nkS (a b : ℕ) : (nkS a b 0).card = 4 * a + 6 * b := by
  have h : nkS a b 0 = (range a ×ˢ range 4) ∪ (Ico a (a + b) ×ˢ range 6) := by
    ext ⟨i, p⟩
    simp only [mem_nkS, mem_union, mem_product, mem_range, mem_Ico]
    omega
  have hd : Disjoint (range a ×ˢ range 4) (Ico a (a + b) ×ˢ range 6) := by
    rw [disjoint_left]
    rintro ⟨i, p⟩ h1 h2
    simp only [mem_product, mem_range, mem_Ico] at h1 h2
    omega
  rw [h, card_union_of_disjoint hd, card_product, card_product, card_range, card_range, card_range,
    Nat.card_Ico, Nat.add_sub_cancel_left]
  ring

/-! ### The family -/

/-- **The necklace on `Fin n`** with `a` beads `K₄ - e` and `b` beads `K₃,₃ - e`
(`n = 4a + 6b`, `a + b ≥ 2`): cubic, with exactly `2^a · 4^b` Hamilton cycles. -/
theorem exists_necklace {a b n : ℕ} (hk : 2 ≤ a + b) (hn : 4 * a + 6 * b = n) :
    ∃ G : SimpleGraph (Fin n), IsCubic G ∧ hcCount G = 2 ^ a * 4 ^ b := by
  obtain ⟨G, hG, hc⟩ := exists_fin_graph (nk_cubic hk) (isSimpleMG_of_le_one (nkW_le_one a b 0))
    ((card_nkS a b).trans hn)
  exact ⟨G, hG, hc.trans (necklace_hcTot hk)⟩

/-- **Proposition D1**: for every even `n ≥ 8` there is a cubic graph on `Fin n` with exactly
`2^⌊n/3⌋` Hamilton cycles (necklaces with `0`, `1` or `2` beads `K₄ - e`). -/
theorem necklace_exists {n : ℕ} (hn : 8 ≤ n) (he : Even n) :
    ∃ G : SimpleGraph (Fin n), IsCubic G ∧ hcCount G = 2 ^ (n / 3) := by
  obtain ⟨m, rfl⟩ := he
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rcases (by omega : (m + m) % 6 = 0 ∨ (m + m) % 6 = 2 ∨ (m + m) % 6 = 4) with h | h | h
  · obtain ⟨G, hG, hc⟩ :=
      exists_necklace (a := 0) (b := (m + m) / 6) (n := m + m) (by omega) (by omega)
    refine ⟨G, hG, hc.trans ?_⟩
    rw [h4, ← pow_mul, pow_zero, one_mul]
    congr 1
    omega
  · obtain ⟨G, hG, hc⟩ :=
      exists_necklace (a := 2) (b := (m + m - 8) / 6) (n := m + m) (by omega) (by omega)
    refine ⟨G, hG, hc.trans ?_⟩
    rw [h4, ← pow_mul, ← pow_add]
    congr 1
    omega
  · obtain ⟨G, hG, hc⟩ :=
      exists_necklace (a := 1) (b := (m + m - 4) / 6) (n := m + m) (by omega) (by omega)
    refine ⟨G, hG, hc.trans ?_⟩
    rw [h4, ← pow_mul, ← pow_add]
    congr 1
    omega

/-- **Tightness of Theorem C** for `6 ∣ n`, `n ≥ 12` (necklaces of `K₃,₃ - e`):
`h(G)³ = 2^n`. -/
theorem necklace_tight {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n) :
    ∃ G : SimpleGraph (Fin n), IsCubic G ∧ hcCount G ^ 3 = 2 ^ n := by
  obtain ⟨G, hG, hc⟩ := necklace_exists (n := n) (by omega)
    (by obtain ⟨k, rfl⟩ := h6; exact ⟨3 * k, by ring⟩)
  refine ⟨G, hG, ?_⟩
  rw [hc, ← pow_mul]
  congr 1
  omega

end Eppstein
