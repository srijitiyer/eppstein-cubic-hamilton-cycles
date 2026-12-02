import EppsteinGraph

/-!
# The potential of Theorem B: `α`, `k(X)`, `φ(X)`, integer tests, case inequalities (Milestone 4)

`proof.md` Part A (paper §2) writes `α = 2^{1/3}`, so `α³ = 2`, and for a graph `X`
`k(X) = e(X) − v(X)/2` and `φ(X) = α^{−k(X)}·pm(X)`.

* **The potential.** `alpha`, `kk`, `phi` are these quantities for a proof-layer graph `(w, S)`.
  `e(X)` is the number of edges of the underlying simple graph, `(edges w S).card`, so edge
  multiplicities play no role in Theorem B. `kk` is a real number (a half-integer when `v(X)` is
  odd), and `phi w S = pm w S · α^(−kk w S)` with a real power.
* **Integer tests** (`testB_iff`, `testBStar_iff`, `test7_iff`). For `p, k ∈ ℕ`:
  `p·α^{−k} ≤ α^{−1} ↔ 2p³ ≤ 2^k`, `p·α^{−k} ≤ α^{−2} ↔ 4p³ ≤ 2^k`,
  `p·α^{−k} ≤ 0.529 ↔ 10⁹·p³ ≤ 529³·2^k`. These are the exact tests of the closure checks of
  Milestone 5. The graph forms, with `k = e − v/2`, are in `EppsteinPM` (`phi_le_invAlpha_iff`, …).
* **Case inequalities** (`ineq_*`). With both children good, the case identities of the induction
  (`EppsteinThmBGen`) bound `φ(H)` by `c·β` with the multipliers
  `c = α^{−1}` (Case 1, at worst), `2α^{−3} = 1` (Case 2), `α^{−2} + α^{−5}` (3a), `2α^{−4}` (3b) and
  `α^{−3} + α^{−4}` (3c). All are at most `1`. So with good children every case closes for **every**
  threshold `β ∈ [0, 1]`; the B, B\* and D5 tables of `proof.md` (Part A, §E1, D5) are these
  multipliers. In the paper's form at `β = α^{−1}`: `2α^{−4} = α^{−1}`, `α^{−3} + α^{−6} = 3/4`,
  `α^{−4} + α^{−5} < α^{−1}`.
* **Cycles.** `φ(C_{2j}) = 2α^{−j}`: `2α^{−4} = α^{−1}` (`C₈`), `2α^{−5} = α^{−2}` (`C₁₀`),
  `2α^{−6} = 1/2 ≤ 0.529` (`C₁₂`), and `2α^{−j}` decreases in `j`.
* **D6** (`ineq_D6`): `0.529·(α + α^{−2}) < 1`, the inequality of Corollary D6.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

/-! ### `α = 2^{1/3}` -/

/-- `α = 2^{1/3}`. -/
noncomputable def alpha : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

theorem alpha_pos : 0 < alpha := Real.rpow_pos_of_pos two_pos _

/-- `α³ = 2`. -/
theorem alpha_cube : alpha ^ 3 = 2 := by
  unfold alpha
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem one_lt_alpha : 1 < alpha := Real.one_lt_rpow (by norm_num) (by norm_num)

theorem alpha_pow_pos (n : ℕ) : 0 < alpha ^ n := pow_pos alpha_pos n

theorem inv_alpha_pos : 0 < alpha⁻¹ := inv_pos.2 alpha_pos

theorem inv_alpha_lt_one : alpha⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_alpha

theorem inv_alpha_cube : alpha⁻¹ ^ 3 = 1 / 2 := by
  rw [inv_pow, alpha_cube]; norm_num

/-- `α^{−n} = (α^{−1})^n`. -/
theorem inv_alpha_pow (n : ℕ) : (alpha ^ n)⁻¹ = alpha⁻¹ ^ n := (inv_pow _ _).symm

theorem inv_alpha_pow_pos (n : ℕ) : 0 < (alpha ^ n)⁻¹ := inv_pos.2 (alpha_pow_pos n)

/-- `α^{−n} ≤ 1`. -/
theorem inv_alpha_pow_le_one (n : ℕ) : (alpha ^ n)⁻¹ ≤ 1 := by
  rw [inv_alpha_pow]
  exact pow_le_one₀ inv_alpha_pos.le inv_alpha_lt_one.le

/-- `α^{−n}` is non-increasing in `n`. -/
theorem inv_alpha_pow_anti {m n : ℕ} (h : m ≤ n) : (alpha ^ n)⁻¹ ≤ (alpha ^ m)⁻¹ := by
  rw [inv_alpha_pow, inv_alpha_pow]
  exact pow_le_pow_of_le_one inv_alpha_pos.le inv_alpha_lt_one.le h

/-- `α^{−(m+n)} = α^{−m}·α^{−n}`. -/
theorem inv_alpha_pow_add (m n : ℕ) : (alpha ^ (m + n))⁻¹ = (alpha ^ m)⁻¹ * (alpha ^ n)⁻¹ := by
  rw [pow_add, mul_inv]

/-- `α^{−3} = 1/2`. -/
theorem inv_alpha_pow_three : (alpha ^ 3)⁻¹ = 1 / 2 := by
  rw [alpha_cube]; norm_num

/-- `α^{−(n+3)} = α^{−n}/2`. -/
theorem inv_alpha_pow_add_three (n : ℕ) : (alpha ^ (n + 3))⁻¹ = (alpha ^ n)⁻¹ / 2 := by
  rw [inv_alpha_pow_add, inv_alpha_pow_three]; ring

/-! ### The case inequalities -/

/-- **Case 1**: `α^{−d} ≤ 1`, and `α^{−d} ≤ α^{−1}` when `d ≥ 1`. -/
theorem ineq_case1 {d : ℕ} (hd : 1 ≤ d) : (alpha ^ d)⁻¹ ≤ alpha⁻¹ := by
  have := inv_alpha_pow_anti hd
  rwa [pow_one] at this

/-- **Case 2**: `2α^{−3} = 1`. -/
theorem ineq_case2 : 2 * (alpha ^ 3)⁻¹ = 1 := by
  rw [inv_alpha_pow_three]; norm_num

/-- **Case 3a**: `α^{−2} + α^{−5} ≤ 1` (about `0.945`). -/
theorem ineq_case3a : (alpha ^ 2)⁻¹ + (alpha ^ 5)⁻¹ ≤ 1 := by
  rw [inv_alpha_pow, inv_alpha_pow]
  have h := inv_alpha_pos
  have h3 := inv_alpha_cube
  nlinarith [sq_nonneg alpha⁻¹, sq_nonneg (alpha⁻¹ ^ 2 - 2 / 3), mul_pos h h, pow_pos h 3]

/-- **Case 3b**: `2α^{−4} = α^{−1}`. -/
theorem ineq_case3b_eq : 2 * (alpha ^ 4)⁻¹ = alpha⁻¹ := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, inv_alpha_pow_add_three, pow_one]; ring

/-- **Case 3b**: `2α^{−4} ≤ 1` (about `0.794`). -/
theorem ineq_case3b : 2 * (alpha ^ 4)⁻¹ ≤ 1 := by
  rw [ineq_case3b_eq]; exact inv_alpha_lt_one.le

/-- **Case 3c**: `α^{−3} + α^{−4} ≤ 1` (about `0.897`). -/
theorem ineq_case3c : (alpha ^ 3)⁻¹ + (alpha ^ 4)⁻¹ ≤ 1 := by
  rw [inv_alpha_pow_three, show (4 : ℕ) = 1 + 3 from rfl, inv_alpha_pow_add_three, pow_one]
  have := inv_alpha_lt_one
  linarith

/-- The paper's Case 3a at `β = α^{−1}`: `α^{−3} + α^{−6} = 3/4`. -/
theorem ineq_case3a_B : (alpha ^ 3)⁻¹ + (alpha ^ 6)⁻¹ = 3 / 4 := by
  rw [show (alpha ^ 6)⁻¹ = (alpha ^ 3)⁻¹ / 2 from inv_alpha_pow_add_three 3, inv_alpha_pow_three]
  norm_num

/-- The paper's Case 3c at `β = α^{−1}`: `α^{−4} + α^{−5} < α^{−1}`. -/
theorem ineq_case3c_B : (alpha ^ 4)⁻¹ + (alpha ^ 5)⁻¹ < alpha⁻¹ := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, show (5 : ℕ) = 2 + 3 from rfl, inv_alpha_pow_add_three,
    inv_alpha_pow_add_three, pow_one, inv_alpha_pow]
  have h := inv_alpha_pos
  have h1 := inv_alpha_lt_one
  nlinarith

/-! ### Cycles -/

/-- `C₈`: `2α^{−4} = α^{−1}`. -/
theorem ineq_cycle8 : 2 * (alpha ^ 4)⁻¹ = alpha⁻¹ := ineq_case3b_eq

/-- `C₁₀`: `2α^{−5} = α^{−2}`. -/
theorem ineq_cycle10 : 2 * (alpha ^ 5)⁻¹ = (alpha ^ 2)⁻¹ := by
  rw [show (5 : ℕ) = 2 + 3 from rfl, inv_alpha_pow_add_three]; ring

/-- `C₁₂`: `2α^{−6} = 1/2`. -/
theorem ineq_cycle12 : 2 * (alpha ^ 6)⁻¹ = 1 / 2 := by
  rw [show (alpha ^ 6)⁻¹ = (alpha ^ 3)⁻¹ / 2 from inv_alpha_pow_add_three 3, inv_alpha_pow_three]
  norm_num

/-- `2α^{−j}` is non-increasing in `j`. -/
theorem ineq_cycle_anti {i j : ℕ} (h : i ≤ j) : 2 * (alpha ^ j)⁻¹ ≤ 2 * (alpha ^ i)⁻¹ := by
  have := inv_alpha_pow_anti h
  linarith

/-! ### Thresholds -/

/-- The threshold of Theorem D5, `0.529`. -/
noncomputable def beta7 : ℝ := 529 / 1000

theorem beta7_pos : 0 < beta7 := by unfold beta7; norm_num

theorem beta7_le_one : beta7 ≤ 1 := by unfold beta7; norm_num

/-- `2α^{−6} = 1/2 ≤ 0.529`: the cycles of length at least 12 satisfy Theorem D5. -/
theorem ineq_cycle12_D5 : 2 * (alpha ^ 6)⁻¹ ≤ beta7 := by
  rw [ineq_cycle12]; unfold beta7; norm_num

/-- `α < 2000/1587`, since `(2000/1587)³ > 2`. -/
theorem alpha_lt_D6 : alpha < 2000 / 1587 := by
  by_contra h
  push_neg at h
  have := pow_le_pow_left₀ (by norm_num) h 3
  rw [alpha_cube] at this
  norm_num at this

/-- **Corollary D6**: `0.529·(α + α^{−2}) < 1` (the value is about `0.99975`). -/
theorem ineq_D6 : beta7 * (alpha + (alpha ^ 2)⁻¹) < 1 := by
  have h2 : (alpha ^ 2)⁻¹ = alpha / 2 := by
    have := alpha_cube
    have hp := alpha_pos
    field_simp
    nlinarith
  rw [h2]
  unfold beta7
  have := alpha_lt_D6
  nlinarith

/-- `α^{−1} ≤ 1` and `α^{−2} ≤ 1`: the thresholds of Theorems B and B\* lie in `[0, 1]`. -/
theorem inv_alpha_le_one : alpha⁻¹ ≤ 1 := inv_alpha_lt_one.le

theorem inv_alpha_sq_le_one : (alpha ^ 2)⁻¹ ≤ 1 := inv_alpha_pow_le_one 2

/-! ### Integer tests -/

/-- For nonnegative reals, `x ≤ y ↔ x³ ≤ y³`. -/
theorem le_iff_cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ≤ y ↔ x ^ 3 ≤ y ^ 3 :=
  (pow_le_pow_iff_left₀ hx hy (by norm_num)).symm

/-- `(p·α^{−k})³ = p³/2^k`. -/
theorem pmul_cube (p k : ℕ) : ((p : ℝ) * (alpha ^ k)⁻¹) ^ 3 = (p : ℝ) ^ 3 / 2 ^ k := by
  rw [mul_pow, inv_pow, ← pow_mul, mul_comm k 3, pow_mul, alpha_cube, div_eq_mul_inv]

/-- **The integer test of Theorem B**: `p·α^{−k} ≤ α^{−1} ↔ 2p³ ≤ 2^k`. -/
theorem testB_iff (p k : ℕ) : 2 * p ^ 3 ≤ 2 ^ k ↔ (p : ℝ) * (alpha ^ k)⁻¹ ≤ alpha⁻¹ := by
  rw [le_iff_cube_le (by have := inv_alpha_pow_pos k; positivity) inv_alpha_pos.le, pmul_cube,
    inv_alpha_cube, div_le_iff₀ (by positivity)]
  constructor
  · intro h
    have : ((2 * p ^ 3 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  · intro h
    have : ((2 * p ^ 3 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- **The integer test of Theorem B\***: `p·α^{−k} ≤ α^{−2} ↔ 4p³ ≤ 2^k`. -/
theorem testBStar_iff (p k : ℕ) : 4 * p ^ 3 ≤ 2 ^ k ↔ (p : ℝ) * (alpha ^ k)⁻¹ ≤ (alpha ^ 2)⁻¹ := by
  have h2 : ((alpha ^ 2)⁻¹) ^ 3 = 1 / 4 := by
    rw [inv_pow, ← pow_mul, show 2 * 3 = 3 + 3 from rfl, pow_add, alpha_cube]; norm_num
  rw [le_iff_cube_le (by have := inv_alpha_pow_pos k; positivity) (inv_alpha_pow_pos 2).le,
    pmul_cube, h2, div_le_iff₀ (by positivity)]
  constructor
  · intro h
    have : ((4 * p ^ 3 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  · intro h
    have : ((4 * p ^ 3 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- **The integer test of Theorem D5**: `p·α^{−k} ≤ 0.529 ↔ 10⁹·p³ ≤ 529³·2^k`. -/
theorem test7_iff (p k : ℕ) :
    10 ^ 9 * p ^ 3 ≤ 529 ^ 3 * 2 ^ k ↔ (p : ℝ) * (alpha ^ k)⁻¹ ≤ beta7 := by
  rw [le_iff_cube_le (by have := inv_alpha_pow_pos k; positivity) beta7_pos.le, pmul_cube,
    div_le_iff₀ (by positivity)]
  unfold beta7
  constructor
  · intro h
    have : ((10 ^ 9 * p ^ 3 : ℕ) : ℝ) ≤ ((529 ^ 3 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  · intro h
    have : ((10 ^ 9 * p ^ 3 : ℕ) : ℝ) ≤ ((529 ^ 3 * 2 ^ k : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this

/-! ### `k(X)` and `φ(X)` for `(w, S)` -/

variable {V : Type*} [DecidableEq V]

/-- `k(X) = e(X) − v(X)/2` (a real number; `e` counts the edges of the underlying simple graph). -/
noncomputable def kk (w : Sym2 V → ℕ) (S : Finset V) : ℝ :=
  ((edges w S).card : ℝ) - (S.card : ℝ) / 2

/-- **The potential** `φ(X) = α^{−k(X)}·pm(X)`. -/
noncomputable def phi (w : Sym2 V → ℕ) (S : Finset V) : ℝ :=
  (pm w S : ℝ) * alpha ^ (-(kk w S))

theorem phi_nonneg (w : Sym2 V → ℕ) (S : Finset V) : 0 ≤ phi w S :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg alpha_pos.le _)

theorem phi_eq_zero_of_pm {w : Sym2 V → ℕ} {S : Finset V} (h : pm w S = 0) : phi w S = 0 := by
  rw [phi, h, Nat.cast_zero, zero_mul]

/-- `α^{−(x + d)} = α^{−x}·α^{−d}` for a natural number `d`. -/
theorem rpow_neg_add_nat (x : ℝ) (d : ℕ) :
    alpha ^ (-(x + d)) = alpha ^ (-x) * (alpha ^ d)⁻¹ := by
  rw [neg_add, Real.rpow_add alpha_pos, Real.rpow_neg alpha_pos.le (d : ℝ), Real.rpow_natCast]

/-- **Removal identity, one child.** If `pm(S) = pm(S')` and `k(S) = k(S') + d`, then
`φ(S) = α^{−d}·φ(S')`. -/
theorem phi_eq_one {w : Sym2 V → ℕ} {S S' : Finset V} {d : ℕ} (hpm : pm w S = pm w S')
    (hk : kk w S = kk w S' + d) : phi w S = (alpha ^ d)⁻¹ * phi w S' := by
  rw [phi, phi, hk, rpow_neg_add_nat, hpm]; ring

/-- **Removal identity, two children.** If `pm(S) = pm(S₁) + pm(S₂)`, `k(S) = k(S₁) + d₁` and
`k(S) = k(S₂) + d₂`, then `φ(S) = α^{−d₁}·φ(S₁) + α^{−d₂}·φ(S₂)`. -/
theorem phi_eq_two {w : Sym2 V → ℕ} {S S₁ S₂ : Finset V} {d₁ d₂ : ℕ}
    (hpm : pm w S = pm w S₁ + pm w S₂) (hk₁ : kk w S = kk w S₁ + d₁) (hk₂ : kk w S = kk w S₂ + d₂) :
    phi w S = (alpha ^ d₁)⁻¹ * phi w S₁ + (alpha ^ d₂)⁻¹ * phi w S₂ := by
  have e1 : alpha ^ (-(kk w S)) = alpha ^ (-(kk w S₁)) * (alpha ^ d₁)⁻¹ := by
    rw [hk₁, rpow_neg_add_nat]
  have e2 : alpha ^ (-(kk w S)) = alpha ^ (-(kk w S₂)) * (alpha ^ d₂)⁻¹ := by
    rw [hk₂, rpow_neg_add_nat]
  rw [phi, phi, phi, hpm, Nat.cast_add, add_mul]
  rw [show (pm w S₁ : ℝ) * alpha ^ (-(kk w S)) = (pm w S₁ : ℝ) * alpha ^ (-(kk w S)) from rfl]
  nth_rewrite 1 [e1]
  rw [e2]
  ring

/-- `k(X) ∈ ℕ` when `v(X)` is even and `e(X) ≥ v(X)/2`. -/
theorem kk_eq_nat {w : Sym2 V → ℕ} {S : Finset V} (heven : Even S.card)
    (hle : S.card / 2 ≤ (edges w S).card) :
    kk w S = (((edges w S).card - S.card / 2 : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ := heven
  have h2 : S.card / 2 = m := by omega
  rw [kk, Nat.cast_sub hle, h2, hm]
  push_cast
  ring

/-- `φ(X) = pm(X)·α^{−(e − v/2)}` with a natural exponent, for even `v(X)` and `e(X) ≥ v(X)/2`. -/
theorem phi_eq_nat {w : Sym2 V → ℕ} {S : Finset V} (heven : Even S.card)
    (hle : S.card / 2 ≤ (edges w S).card) :
    phi w S = (pm w S : ℝ) * (alpha ^ ((edges w S).card - S.card / 2))⁻¹ := by
  rw [phi, kk_eq_nat heven hle, Real.rpow_neg alpha_pos.le, Real.rpow_natCast]

end Eppstein
