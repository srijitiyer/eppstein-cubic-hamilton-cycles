import Mathlib.Tactic

/-!
# The bound function `F(N) = 2^⌊N/3⌋` (Milestone 2)

`proof.md` Part B uses four properties of `F(N) = 2^⌊N/3⌋`:

* `F` is non-decreasing (`F_mono`);
* `F(N₁)·F(N₂) ≤ F(N₁ + N₂)` (`F_mul_le`);
* `2·F(N - 3) = F(N)` (`two_mul_F`, stated as `2·F(N) = F(N + 3)`);
* `F(N - 3) + F(N - 4) ≤ F(N)` (`F_add_F_le`, stated as `F(N) + F(N + 1) ≤ F(N + 4)`),

and the consequence `2·F(N - 4) ≤ F(N)` (`two_mul_F_le`).
-/

namespace Eppstein

/-- `F(N) = 2^⌊N/3⌋`. -/
def F (N : ℕ) : ℕ := 2 ^ (N / 3)

theorem F_pos (N : ℕ) : 0 < F N := Nat.pow_pos two_pos

theorem F_mono {a b : ℕ} (h : a ≤ b) : F a ≤ F b :=
  Nat.pow_le_pow_right two_pos (Nat.div_le_div_right h)

theorem F_mul_le (a b : ℕ) : F a * F b ≤ F (a + b) := by
  rw [F, F, F, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- `2·F(N) = F(N + 3)`. -/
theorem two_mul_F (N : ℕ) : 2 * F N = F (N + 3) := by
  rw [F, F, show (N + 3) / 3 = N / 3 + 1 by omega, pow_succ]
  ring

/-- `2·F(N - 3) = F(N)` for `N ≥ 3`. -/
theorem two_mul_F_sub (N : ℕ) (h : 3 ≤ N) : 2 * F (N - 3) = F N := by
  rw [two_mul_F, Nat.sub_add_cancel h]

/-- `2·F(N) ≤ F(N + 4)`. -/
theorem two_mul_F_le (N : ℕ) : 2 * F N ≤ F (N + 4) := by
  rw [two_mul_F]
  exact F_mono (by omega)

/-- `F(N) + F(N + 1) ≤ F(N + 4)`, i.e. `F(M - 4) + F(M - 3) ≤ F(M)`. -/
theorem F_add_F_le (N : ℕ) : F N + F (N + 1) ≤ F (N + 4) := by
  have h1 : F N ≤ F (N + 1) := F_mono (by omega)
  have h2 : 2 * F (N + 1) = F (N + 4) := two_mul_F (N + 1)
  omega

/-- `2·F(N - 4) ≤ F(N)`. -/
theorem two_mul_F_sub_le (N : ℕ) (h : 4 ≤ N) : 2 * F (N - 4) ≤ F N := by
  have := two_mul_F_le (N - 4)
  rwa [Nat.sub_add_cancel h] at this

/-- `F(N - 3) + F(N - 4) ≤ F(N)` for `N ≥ 4`. -/
theorem F_sub_add_le (N : ℕ) (h : 4 ≤ N) : F (N - 3) + F (N - 4) ≤ F N := by
  have := F_add_F_le (N - 4)
  rw [show N - 4 + 1 = N - 3 by omega, Nat.sub_add_cancel h] at this
  omega

end Eppstein
