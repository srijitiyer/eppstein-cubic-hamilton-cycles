import EppsteinExpFrames

/-!
# E3: the expansion factors, and the non-excess bound (Milestone 7)

`proof.md` E3, paper Lemma `expansion` (the factor `F(S)`) and the proof of Theorem `exact`.

For an embedded frame (`FrameEmb F w T v p`) whose ports are adjacent exactly along the pairs `A`
(`PortAdj F w p A`), configuration `μ` covers `U_μ = S ∪ W_μ` with `|U_μ| = k + |L_μ|` and
`e(U_μ) = |E| + |L_μ| + e_A(L_μ)` (`card_frameU`, `card_edges_frameU`). So the child exponent is
`k(X_μ) = n − d_μ` with `d_μ = 5|U_μ|/2 − e(U_μ)` (`xpD`, a natural number for our frames), and
the child bound gives `pm(X_μ) ≤ α^{n−2}·α^{−d_μ}`. The **factor** is `∑_μ α^{−d_μ}`.

**Exact arithmetic** (`xpNorm`, `xpNorm_sound`). With `α³ = 2`, `α^{D}·∑_μ α^{−d_μ}` is
`X + Yα + Zα²` with `X, Y, Z ∈ ℕ` (`xpXYZ`), and `X + Yα + Zα² ≤ B` is decided exactly through the
norm of `Q(∛2)`: with `P = B − X ≥ 0`, it holds iff `2Y³ + 4Z³ + 6PYZ ≤ P³`
(`a³ + b³ + c³ − 3abc = (a + b + c)·½((a−b)² + (b−c)² + (c−a)²)` with `a = P`, `b = −Yα`,
`c = −Zα²`). `xpFacOK` packages this with the bookkeeping conditions, checked by kernel `decide`.

**Factors** (`factor_C5`, `factor_C6`, `factor_theta`, `factor_theta_heawood`):
* pentagon, no adjacent ports: `5α^{−9} + 5α^{−12} = 15/16`;
* hexagon, no adjacent (opposite) ports: `2α^{−9} + 9α^{−12} + 6α^{−15} = 1`;
* `θ(3,3,3)`: for each of the 63 sets `A ⊊ thetaPairs` of port adjacencies the factor is at most 1
  (largest `≈ 0.9717`); for `A = thetaPairs` (the Heawood graph, `n = 14`) it exceeds 1.

**The non-excess bound** (`expSum_le_of_good`, `hcTot_le_of_good`): if every child is good, then
`expSum ≤ α^{n−2}` and `h(G) ≤ 2^{(n−2)/3}`, i.e. `h(G) ≤ 2^⌊n/3⌋` for `n ≡ 2 (mod 3)`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

/-! ### Exact arithmetic in `ℚ(∛2)` -/

/-- `α^j = 2^⌊j/3⌋ · α^{j mod 3}`. -/
theorem alpha_pow_eq (j : ℕ) : alpha ^ j = 2 ^ (j / 3) * alpha ^ (j % 3) := by
  conv_lhs => rw [← Nat.div_add_mod j 3, pow_add, pow_mul, alpha_cube]

/-- The coefficients `(X, Y, Z)` of `∑_{d ∈ ds} α^{D − d} = X + Yα + Zα²`. -/
def xpXYZ (D : ℕ) : List ℕ → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | d :: ds =>
    let t := xpXYZ D ds
    if (D - d) % 3 = 0 then (t.1 + 2 ^ ((D - d) / 3), t.2.1, t.2.2)
    else if (D - d) % 3 = 1 then (t.1, t.2.1 + 2 ^ ((D - d) / 3), t.2.2)
    else (t.1, t.2.1, t.2.2 + 2 ^ ((D - d) / 3))

theorem xpXYZ_spec (D : ℕ) (ds : List ℕ) :
    (ds.map fun d => alpha ^ (D - d)).sum =
      ((xpXYZ D ds).1 : ℝ) + (xpXYZ D ds).2.1 * alpha + (xpXYZ D ds).2.2 * alpha ^ 2 := by
  induction ds with
  | nil => simp [xpXYZ]
  | cons d ds ih =>
    rw [List.map_cons, List.sum_cons, ih, alpha_pow_eq]
    have h3 := Nat.mod_lt (D - d) (by norm_num : 3 > 0)
    simp only [xpXYZ]
    split_ifs with h0 h1
    · rw [h0]; push_cast; ring
    · rw [h1]; push_cast; ring
    · have h2 : (D - d) % 3 = 2 := by omega
      rw [h2]; push_cast; ring

/-- **The exact test** `X + Yα + Zα² ≤ B`. -/
def xpNorm (X Y Z B : ℕ) : Bool :=
  decide (X ≤ B) && decide (2 * Y ^ 3 + 4 * Z ^ 3 + 6 * (B - X) * Y * Z ≤ (B - X) ^ 3)

/-- **The cubic inequality behind the norm test**: for `a, b, c ≥ 0`,
`b³ + c³ + 3abc ≤ a³` implies `b + c ≤ a`. (With `s = b + c`,
`(s − a)(s² + sa + a² − 3bc) = b³ + c³ + 3abc − a³`, and the second factor is positive.) -/
theorem le_of_cube_ineq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b ^ 3 + c ^ 3 + 3 * a * b * c ≤ a ^ 3) : b + c ≤ a := by
  by_contra hlt
  push_neg at hlt
  have hs : 0 < b + c - a := by linarith
  have hbc : 0 < b + c := by linarith
  have hq : 0 < (b + c) ^ 2 + (b + c) * a + a ^ 2 - 3 * b * c := by
    nlinarith [sq_nonneg (b - c), mul_nonneg ha hb, mul_nonneg ha hc, sq_nonneg a, mul_pos hbc hbc]
  have e : (b + c - a) * ((b + c) ^ 2 + (b + c) * a + a ^ 2 - 3 * b * c) =
      b ^ 3 + c ^ 3 + 3 * a * b * c - a ^ 3 := by ring
  have := mul_pos hs hq
  linarith

theorem xpNorm_sound {X Y Z B : ℕ} (h : xpNorm X Y Z B = true) :
    (X : ℝ) + Y * alpha + Z * alpha ^ 2 ≤ B := by
  simp only [xpNorm, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hXB, hN⟩ := h
  have hN' : (2 * Y ^ 3 + 4 * Z ^ 3 + 6 * (B - X : ℕ) * Y * Z : ℝ) ≤ ((B - X : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hN
  have hb3 : ((Y : ℝ) * alpha) ^ 3 = 2 * (Y : ℝ) ^ 3 := by rw [mul_pow, alpha_cube]; ring
  have hc3 : ((Z : ℝ) * alpha ^ 2) ^ 3 = 4 * (Z : ℝ) ^ 3 := by
    rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, alpha_cube]; ring
  have habc : 3 * ((B - X : ℕ) : ℝ) * ((Y : ℝ) * alpha) * ((Z : ℝ) * alpha ^ 2) =
      6 * ((B - X : ℕ) : ℝ) * Y * Z := by
    have e : alpha * alpha ^ 2 = alpha ^ 3 := by ring
    calc 3 * ((B - X : ℕ) : ℝ) * ((Y : ℝ) * alpha) * ((Z : ℝ) * alpha ^ 2)
        = 3 * ((B - X : ℕ) : ℝ) * Y * Z * (alpha * alpha ^ 2) := by ring
      _ = 6 * ((B - X : ℕ) : ℝ) * Y * Z := by rw [e, alpha_cube]; ring
  have key := le_of_cube_ineq (a := ((B - X : ℕ) : ℝ)) (b := (Y : ℝ) * alpha)
    (c := (Z : ℝ) * alpha ^ 2) (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) alpha_pos.le)
    (mul_nonneg (Nat.cast_nonneg _) (pow_pos alpha_pos 2).le)
    (by rw [hb3, hc3, habc]; linarith)
  rw [Nat.cast_sub hXB] at key
  linarith

/-! ### The factor of a frame -/

/-- The number of pairs of `A` with both ends in `L`. -/
def xpEA (A : List (ℕ × ℕ)) (L : List ℕ) : ℕ :=
  (A.filter fun e => L.contains e.1 && L.contains e.2).length

/-- `d_μ = 5|U_μ|/2 − e(U_μ)` with `|U_μ| = k + |L_μ|`, `e(U_μ) = |E| + |L_μ| + e_A(L_μ)`. -/
def xpD (F : FramePat) (A : List (ℕ × ℕ)) (μ : ℕ) : ℕ :=
  5 * (F.k + (F.confL μ).length) / 2 - (F.E.length + (F.confL μ).length + xpEA A (F.confL μ))

/-- The bookkeeping of one configuration: `|U|` even, `e(U) ≤ 5|U|/2`, and the frame sends at most
10 edges out (`3|U| ≤ 2e(U) + 10`). -/
def xpExpOK (F : FramePat) (A : List (ℕ × ℕ)) (μ : ℕ) : Bool :=
  decide ((F.k + (F.confL μ).length) % 2 = 0) &&
    decide (F.E.length + (F.confL μ).length + xpEA A (F.confL μ) ≤ 5 * (F.k + (F.confL μ).length) / 2) &&
    decide (3 * (F.k + (F.confL μ).length) ≤
      2 * (F.E.length + (F.confL μ).length + xpEA A (F.confL μ)) + 10)

/-- `A` lists port pairs, each unordered pair at most once. -/
def xpClean (F : FramePat) (A : List (ℕ × ℕ)) : Bool :=
  decide A.Nodup && A.all fun e => decide (e.1 ≠ e.2) && F.port.contains e.1 &&
    F.port.contains e.2 && !A.contains (e.2, e.1)

/-- **The factor test** for the configuration list `ms` of `F` with port adjacencies `A`:
`∑_{μ ∈ ms} α^{−d_μ} ≤ 1`, exactly (scaled by `α^{3K} = 2^K`). -/
def xpFacOK (F : FramePat) (A : List (ℕ × ℕ)) (ms : List ℕ) (K : ℕ) : Bool :=
  xpClean F A && ms.all (fun μ => xpExpOK F A μ && decide (xpD F A μ ≤ 3 * K)) &&
    xpNorm (xpXYZ (3 * K) (ms.map (xpD F A))).1 (xpXYZ (3 * K) (ms.map (xpD F A))).2.1
      (xpXYZ (3 * K) (ms.map (xpD F A))).2.2 (2 ^ K)

/-- `∑_{d ∈ ds} α^{−d} = (X + Yα + Zα²)/2^K` with `(X, Y, Z) = xpXYZ (3K) ds`, for `d ≤ 3K`. -/
theorem sum_inv_alpha_pow_eq (ds : List ℕ) (K : ℕ) (hd : ∀ d ∈ ds, d ≤ 3 * K) :
    (ds.map fun d => (alpha ^ d)⁻¹).sum =
      (((xpXYZ (3 * K) ds).1 : ℝ) + (xpXYZ (3 * K) ds).2.1 * alpha + (xpXYZ (3 * K) ds).2.2 * alpha ^ 2) /
        2 ^ K := by
  have hD : alpha ^ (3 * K) = 2 ^ K := by rw [pow_mul, alpha_cube]
  have hpos : 0 < alpha ^ (3 * K) := alpha_pow_pos _
  have key : ∀ d ∈ ds, (alpha ^ d)⁻¹ = alpha ^ (3 * K - d) * (alpha ^ (3 * K))⁻¹ := by
    intro d hdd
    rw [← pow_sub_mul_pow alpha (hd d hdd), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (alpha_pow_pos _).ne', one_mul]
  rw [List.map_congr_left key, List.sum_map_mul_right, xpXYZ_spec, hD, div_eq_mul_inv]

theorem xpFacOK_spec {F : FramePat} {A : List (ℕ × ℕ)} {ms : List ℕ} {K : ℕ}
    (h : xpFacOK F A ms K = true) :
    xpClean F A = true ∧ (∀ μ ∈ ms, xpExpOK F A μ = true) ∧
      (ms.map fun μ => (alpha ^ xpD F A μ)⁻¹).sum ≤ 1 := by
  simp only [xpFacOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hall⟩, hn⟩ := h
  refine ⟨hc, fun μ hμ => (hall μ hμ).1, ?_⟩
  have hd : ∀ d ∈ ms.map (xpD F A), d ≤ 3 * K := by
    intro d hdd
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 hdd
    exact (hall μ hμ).2
  have e : (ms.map fun μ => (alpha ^ xpD F A μ)⁻¹) =
      ((ms.map (xpD F A)).map fun d => (alpha ^ d)⁻¹) := by rw [List.map_map]; rfl
  rw [e, sum_inv_alpha_pow_eq _ K hd, div_le_one (by positivity)]
  exact_mod_cast xpNorm_sound hn

/-! ### The three frames -/

theorem xpD_pent : pent.confMus.map (xpD pent []) = [12, 12, 12, 9, 12, 9, 9, 12, 9, 9] := by
  rw [confMus_pent]; decide

theorem xpD_hex : hex.confMus.map (xpD hex []) =
    [15, 15, 15, 12, 15, 12, 12, 15, 12, 12, 12, 9, 15, 12, 12, 12, 9] := by
  rw [confMus_hex]; decide

theorem alpha_pow_nine : alpha ^ 9 = 8 := by
  rw [show (9 : ℕ) = 3 * 3 by norm_num, pow_mul, alpha_cube]; norm_num

theorem alpha_pow_twelve : alpha ^ 12 = 16 := by
  rw [show (12 : ℕ) = 3 * 4 by norm_num, pow_mul, alpha_cube]; norm_num

theorem alpha_pow_fifteen : alpha ^ 15 = 32 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num, pow_mul, alpha_cube]; norm_num

/-- **E3, pentagon** (no adjacent ports): the factor is `5α^{−9} + 5α^{−12} = 15/16`. -/
theorem factor_C5 : (pent.confMus.map fun μ => (alpha ^ xpD pent [] μ)⁻¹).sum = 15 / 16 := by
  have : (pent.confMus.map fun μ => (alpha ^ xpD pent [] μ)⁻¹) =
      ((pent.confMus.map (xpD pent [])).map fun d => (alpha ^ d)⁻¹) := by rw [List.map_map]; rfl
  rw [this, xpD_pent]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, alpha_pow_nine,
    alpha_pow_twelve]
  norm_num

/-- **E3, hexagon** (no adjacent opposite ports): the factor is
`2α^{−9} + 9α^{−12} + 6α^{−15} = 1/4 + 9/16 + 6/32 = 1`. -/
theorem factor_C6 : (hex.confMus.map fun μ => (alpha ^ xpD hex [] μ)⁻¹).sum = 1 := by
  have : (hex.confMus.map fun μ => (alpha ^ xpD hex [] μ)⁻¹) =
      ((hex.confMus.map (xpD hex [])).map fun d => (alpha ^ d)⁻¹) := by rw [List.map_map]; rfl
  rw [this, xpD_hex]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, alpha_pow_nine,
    alpha_pow_twelve, alpha_pow_fifteen]
  norm_num

theorem xpFacOK_pent : xpFacOK pent [] pent.confMus 4 = true := by rw [confMus_pent]; decide

theorem xpFacOK_hex : xpFacOK hex [] hex.confMus 5 = true := by rw [confMus_hex]; decide

set_option maxRecDepth 10000 in
/-- **E3, `θ(3,3,3)`**: for every set `A` of port adjacencies other than all six (the Heawood
pattern), the exact factor test passes. -/
theorem xpFacOK_theta : ∀ A ∈ thetaPairs.sublists, A ≠ thetaPairs → xpFacOK theta A theta.confMus 6 = true := by
  rw [confMus_theta]; decide

/-- **E3, `θ(3,3,3)`**: the factor is at most 1 for each admissible adjacency pattern. -/
theorem factor_theta {A : List (ℕ × ℕ)} (hA : A ∈ thetaPairs.sublists) (hne : A ≠ thetaPairs) :
    (theta.confMus.map fun μ => (alpha ^ xpD theta A μ)⁻¹).sum ≤ 1 :=
  (xpFacOK_spec (xpFacOK_theta A hA hne)).2.2

/-- **The Heawood pattern**: with all six port adjacencies the factor of `θ(3,3,3)` exceeds 1:
it is `(36α + 12α²)/64 ≈ 1.0063`. -/
theorem factor_theta_heawood :
    1 < (theta.confMus.map fun μ => (alpha ^ xpD theta thetaPairs μ)⁻¹).sum := by
  have hd : theta.confMus.map (xpD theta thetaPairs) =
      [14, 14, 14, 14, 14, 14, 13, 13, 14, 13, 11, 13, 14, 11, 14, 13, 14, 13, 14, 14, 11] := by
    rw [confMus_theta]; decide
  have e : (theta.confMus.map fun μ => (alpha ^ xpD theta thetaPairs μ)⁻¹) =
      ((theta.confMus.map (xpD theta thetaPairs)).map fun d => (alpha ^ d)⁻¹) := by
    rw [List.map_map]; rfl
  rw [e, hd, sum_inv_alpha_pow_eq _ 6 (by decide)]
  have hxyz : xpXYZ (3 * 6) [14, 14, 14, 14, 14, 14, 13, 13, 14, 13, 11, 13, 14, 11, 14, 13, 14, 13, 14,
      14, 11] = (0, 36, 12) := by decide
  rw [hxyz]
  have h1 : (1.2599 : ℝ) < alpha := by
    by_contra h
    push_neg at h
    have := pow_le_pow_left₀ alpha_pos.le h 3
    rw [alpha_cube] at this
    norm_num at this
  rw [lt_div_iff₀ (by norm_num)]
  push_cast
  nlinarith

/-! ### Frame bookkeeping: `|U|` and `e(U)` -/

variable {V : Type*} [DecidableEq V]

/-- The far ends `W` of configuration `μ` of an embedded frame. -/
def frameFar (F : FramePat) (p : ℕ → V) (μ : ℕ) : Finset V := ((F.confL μ).map p).toFinset

theorem frameU_eq (F : FramePat) (v p : ℕ → V) (μ : ℕ) :
    frameU F v p μ = frameS F v ∪ frameFar F p μ := rfl

theorem xpClean_spec {F : FramePat} {A : List (ℕ × ℕ)} (h : xpClean F A = true) :
    A.Nodup ∧ ∀ e ∈ A, e.1 ≠ e.2 ∧ e.1 ∈ F.port ∧ e.2 ∈ F.port ∧ (e.2, e.1) ∉ A := by
  simp only [xpClean, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at h
  obtain ⟨hnd, hall⟩ := h
  refine ⟨hnd, fun e he => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall e he
  refine ⟨h1, ?_, ?_, fun h => h4 _ h rfl⟩
  · simpa using h2
  · simpa using h3

theorem xpEA_eq (A : List (ℕ × ℕ)) (L : List ℕ) :
    xpEA A L = (A.filter fun e => decide (e.1 ∈ L) && decide (e.2 ∈ L)).length := by
  simp [xpEA]

namespace FrameEmb

variable {F : FramePat} {w : Sym2 V → ℕ} {T : Finset V} {v p : ℕ → V}

section
variable (hF : F.wf = true) (hR : FrameEmb F w T v p)
include hF hR

theorem card_frameS : (frameS F v).card = F.k := by
  rw [frameS, card_image_of_injOn (fun i hi j hj h => hR.vinj i (mem_range.1 hi) j (mem_range.1 hj) h),
    card_range]

theorem confL_port {μ : ℕ} (hμ : μ ∈ F.confMus) {j : ℕ} (hj : j ∈ F.confL μ) : j ∈ F.port := by
  obtain ⟨hjk, hc⟩ := FramePat.mem_confL.1 hj
  obtain ⟨-, hok⟩ := FramePat.mem_confMus.1 hμ
  exact ((FramePat.confOK_iff.1 hok).1 j hjk).2.resolve_left (by simp [hc])

theorem card_frameFar {μ : ℕ} (hμ : μ ∈ F.confMus) : (frameFar F p μ).card = (F.confL μ).length := by
  rw [frameFar, List.toFinset_card_of_nodup, List.length_map]
  exact (List.nodup_range.filter _).map_on fun x hx y hy h =>
    hR.pinj x (confL_port hF hR hμ hx) y (confL_port hF hR hμ hy) h

theorem disjoint_SW {μ : ℕ} (hμ : μ ∈ F.confMus) : Disjoint (frameS F v) (frameFar F p μ) := by
  rw [disjoint_left]
  intro x hxS hxW
  obtain ⟨i, hi, rfl⟩ := mem_frameS.1 hxS
  obtain ⟨j, hj, hji⟩ := List.mem_map.1 (List.mem_toFinset.1 hxW)
  exact hR.pout j (confL_port hF hR hμ hj) i hi hji

theorem card_frameU {μ : ℕ} (hμ : μ ∈ F.confMus) :
    (frameU F v p μ).card = F.k + (F.confL μ).length := by
  rw [frameU_eq, card_union_of_disjoint (disjoint_SW hF hR hμ), card_frameS hF hR,
    card_frameFar hF hR hμ]

theorem frameU_subset (μ : ℕ) (hμ : μ ∈ F.confMus) : frameU F v p μ ⊆ T := by
  intro x hx
  rcases mem_union.1 hx with h | h
  · exact frameS_subset hF hR h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact hR.pmem j (confL_port hF hR hμ hj)

theorem card_edges_frameS : (edges w (frameS F v)).card = F.E.length := by
  have e : edges w (frameS F v) = (range F.E.length).image (frameEdge F v) := by
    ext f
    rw [mem_edgesS hF hR, mem_image]
    simp only [mem_range]
  rw [e, card_image_of_injOn (fun i hi j hj h => frameEdge_inj hF hR (mem_range.1 hi)
    (mem_range.1 hj) h), card_range]

theorem nbrs_frameS_port {j : ℕ} (hj : j ∈ F.port) : nbrs w (frameS F v) (p j) = {v j} := by
  have hjk := port_lt hF hR hj
  ext y
  rw [mem_nbrs, mem_singleton]
  constructor
  · rintro ⟨hyp, hyS, hw⟩
    obtain ⟨i, hi, rfl⟩ := mem_frameS.1 hyS
    have hpn : p j ∈ nbrs w T (v i) := mem_nbrs.2 ⟨hR.pout j hj i hi, hR.pmem j hj,
      by rw [Sym2.eq_swap]; exact hw⟩
    rcases hR.nbr i hi (p j) hpn with ⟨j', hj', e⟩ | ⟨hip, e⟩
    · exact absurd e (hR.pout j hj j' hj')
    · rw [hR.pinj j hj i hip e]
  · rintro rfl
    exact ⟨fun h => hR.pout j hj j hjk h.symm, mem_frameS.2 ⟨j, hjk, rfl⟩,
      by rw [Sym2.eq_swap]; exact hR.padj j hj⟩

theorem card_edges_frameFar {A : List (ℕ × ℕ)} (hA : PortAdj F w p A) (hc : xpClean F A = true)
    {μ : ℕ} (hμ : μ ∈ F.confMus) : (edges w (frameFar F p μ)).card = xpEA A (F.confL μ) := by
  obtain ⟨hnd, hcl⟩ := xpClean_spec hc
  set L := F.confL μ
  set A' := A.filter fun e => decide (e.1 ∈ L) && decide (e.2 ∈ L) with hA'
  have hmemA' : ∀ e, e ∈ A' ↔ e ∈ A ∧ e.1 ∈ L ∧ e.2 ∈ L := by
    intro e; simp [hA']
  have e : edges w (frameFar F p μ) = (A'.map fun e => s(p e.1, p e.2)).toFinset := by
    ext f
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · intro hf
      induction f using Sym2.ind with
      | h y z =>
        obtain ⟨hy, hz, hw, hyz⟩ := mk_mem_edges.1 hf
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
        have hij : i ≠ j := fun h => hyz (by rw [h])
        rcases (hA i (confL_port hF hR hμ hi) j (confL_port hF hR hμ hj) hij).1 hw with h | h
        · exact ⟨(i, j), (hmemA' _).2 ⟨h, hi, hj⟩, rfl⟩
        · exact ⟨(j, i), (hmemA' _).2 ⟨h, hj, hi⟩, Sym2.eq_swap⟩
    · rintro ⟨⟨i, j⟩, he, rfl⟩
      obtain ⟨heA, hi, hj⟩ := (hmemA' _).1 he
      obtain ⟨hij, hip, hjp, -⟩ := hcl _ heA
      refine mk_mem_edges.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨i, hi, rfl⟩),
        List.mem_toFinset.2 (List.mem_map.2 ⟨j, hj, rfl⟩), ?_, fun h => hij (hR.pinj i hip j hjp h)⟩
      exact (hA i hip j hjp hij).2 (Or.inl heA)
  rw [e, List.toFinset_card_of_nodup, List.length_map, xpEA_eq]
  refine (hnd.filter _).map_on fun x hx y hy hxy => ?_
  obtain ⟨hxA, -, -⟩ := (hmemA' x).1 hx
  obtain ⟨hyA, -, -⟩ := (hmemA' y).1 hy
  obtain ⟨-, hx1, hx2, hxr⟩ := hcl x hxA
  obtain ⟨-, hy1, hy2, -⟩ := hcl y hyA
  rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext (hR.pinj _ hx1 _ hy1 h1) (hR.pinj _ hx2 _ hy2 h2)
  · exfalso
    apply hxr
    have e1 := hR.pinj _ hx1 _ hy2 h1
    have e2 := hR.pinj _ hx2 _ hy1 h2
    rw [e1, e2]
    exact hyA

theorem card_edges_frameU {A : List (ℕ × ℕ)} (hA : PortAdj F w p A) (hc : xpClean F A = true)
    {μ : ℕ} (hμ : μ ∈ F.confMus) :
    (edges w (frameU F v p μ)).card = F.E.length + (F.confL μ).length + xpEA A (F.confL μ) := by
  rw [frameU_eq, card_edges_union (disjoint_SW hF hR hμ), card_edges_frameS hF hR,
    card_edges_frameFar hF hR hA hc hμ]
  have : ∀ y ∈ frameFar F p μ, (nbrs w (frameS F v) y).card = 1 := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    rw [nbrs_frameS_port hF hR (confL_port hF hR hμ hj), card_singleton]
  rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_one, card_frameFar hF hR hμ]
  ring

end

end FrameEmb

/-! ### The non-excess bound -/

/-- A 3-edge-connected graph with a vertex is connected. -/
theorem gconn_of_ec3 {w : Sym2 V → ℕ} {T : Finset V} (hec : EC3 w T) {a : V} (ha : a ∈ T) :
    GConn w T := by
  refine ⟨⟨a, ha⟩, fun x hx y hy => ?_⟩
  by_contra hxy
  have hK : compOf w T x ⊆ T := compOf_subset x
  have hxK : x ∈ compOf w T x := self_mem_compOf hx
  have hyK : y ∉ compOf w T x := fun h => hxy (mem_compOf.1 h).2
  have h3 := hec _ hK x hxK y hy hyK
  have h0 : cross (compOf w T x) (edges w T) = ∅ := by
    refine eq_empty_of_forall_not_mem fun f hf => ?_
    obtain ⟨hfE, hf1⟩ := mem_cross.1 hf
    induction f using Sym2.ind with
    | h a b =>
      obtain ⟨ha, hb, hw, hab⟩ := mk_mem_edges.1 hfE
      rcases (cross_mk_iff _ hab).1 hf1 with ⟨haK, hbK⟩ | ⟨haK, hbK⟩
      · exact hbK (mem_compOf.2 ⟨hb, (mem_compOf.1 haK).2.tail ⟨ha, hb, hab, hw⟩⟩)
      · exact haK (mem_compOf.2 ⟨ha, (mem_compOf.1 hbK).2.tail
          ⟨hb, ha, Ne.symm hab, by rw [Sym2.eq_swap]; exact hw⟩⟩)
  rw [h0, card_empty] at h3
  omega

variable {F : FramePat} {w : Sym2 V → ℕ} {T : Finset V} {v p : ℕ → V}

/-- **The child bound for a configuration of an embedded frame**:
`pm(X_μ) ≤ α^{n−2}·α^{−d_μ}` (from `pm(X) ≤ α^{k(X)−2}` and `k(X_μ) = n − d_μ`). -/
theorem pm_frame_child_le (hF : F.wf = true) {A : List (ℕ × ℕ)} (hc : xpClean F A = true)
    (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hconn : GConn w T) (hgirth : GirthGe 5 w T)
    (hR : FrameEmb F w T v p) (hA : PortAdj F w p A) (hk : 0 < F.k) {μ : ℕ}
    (hμ : μ ∈ F.confMus) (hok : xpExpOK F A μ = true) (hgood : ChildGood w (T \ frameU F v p μ)) :
    (pm w (T \ frameU F v p μ) : ℝ) ≤ alpha ^ ((T.card : ℝ) - 2) * (alpha ^ xpD F A μ)⁻¹ := by
  have hU := FrameEmb.frameU_subset hF hR μ hμ
  have hUne : (frameU F v p μ).Nonempty := ⟨v 0, mem_union_left _ (mem_frameS.2 ⟨0, hk, rfl⟩)⟩
  have hdeg : ∀ x ∈ T, (nbrs w T x).card ≤ 3 := fun x hx => (card_nbrs_of_simple hG hs hx).le
  have h1 := pm_child_le hconn hdeg hgirth hU hUne hgood
  rw [kk_sdiff_cubic hG hs hU, FrameEmb.card_frameU hF hR hμ,
    FrameEmb.card_edges_frameU hF hR hA hc hμ] at h1
  simp only [xpExpOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨heven, hle⟩, -⟩ := hok
  have h2 : 2 ∣ 5 * (F.k + (F.confL μ).length) :=
    Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero heven) 5
  have hd : ((xpD F A μ : ℕ) : ℝ) = 5 / 2 * ((F.k + (F.confL μ).length : ℕ) : ℝ) -
      ((F.E.length + (F.confL μ).length + xpEA A (F.confL μ) : ℕ) : ℝ) := by
    unfold xpD
    rw [Nat.cast_sub hle, Nat.cast_div h2 (by norm_num)]
    push_cast
    ring
  refine h1.trans (le_of_eq ?_)
  rw [← Real.rpow_natCast alpha (xpD F A μ), ← Real.rpow_neg alpha_pos.le,
    ← Real.rpow_add alpha_pos]
  congr 1
  rw [hd]
  ring

/-- **The non-excess bound on the expansion sum** (E2 + child bound + E3): if every child of the
frame's configurations is good and the factor test passes, `expSum ≤ α^{n−2}`. -/
theorem expSum_le_of_good (hF : F.wf = true) {A : List (ℕ × ℕ)} {K : ℕ}
    (hfac : xpFacOK F A F.confMus K = true) (hG : IsCubicMG w T) (hs : IsSimpleMG w T)
    (hconn : GConn w T) (hgirth : GirthGe 5 w T) (hR : FrameEmb F w T v p) (hA : PortAdj F w p A)
    (hk : 0 < F.k) (hgood : ∀ μ ∈ F.confMus, ChildGood w (T \ frameU F v p μ)) :
    (expSum w T (frameS F v) : ℝ) ≤ alpha ^ ((T.card : ℝ) - 2) := by
  obtain ⟨hc, hexp, hsum⟩ := xpFacOK_spec hfac
  rw [expSum_frame hF hR, Nat.cast_list_sum, List.map_map]
  calc (F.confMus.map ((Nat.cast : ℕ → ℝ) ∘ fun μ => pm w (T \ frameU F v p μ))).sum
      ≤ (F.confMus.map fun μ => alpha ^ ((T.card : ℝ) - 2) * (alpha ^ xpD F A μ)⁻¹).sum :=
        List.sum_le_sum fun μ hμ =>
          pm_frame_child_le hF hc hG hs hconn hgirth hR hA hk hμ (hexp μ hμ) (hgood μ hμ)
    _ = alpha ^ ((T.card : ℝ) - 2) * (F.confMus.map fun μ => (alpha ^ xpD F A μ)⁻¹).sum :=
        List.sum_map_mul_left _ _ _
    _ ≤ alpha ^ ((T.card : ℝ) - 2) * 1 :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg alpha_pos.le _)
    _ = _ := mul_one _

/-- `α^{n−2} = 2^⌊n/3⌋` for `n ≡ 2 (mod 3)`. -/
theorem alpha_rpow_sub_two {n : ℕ} (hn : n % 3 = 2) : alpha ^ ((n : ℝ) - 2) = 2 ^ (n / 3) := by
  have e : (n : ℝ) - 2 = ((3 * (n / 3) : ℕ) : ℝ) := by
    have := Nat.div_add_mod n 3
    rw [hn] at this
    have : (n : ℝ) = 3 * (n / 3 : ℕ) + 2 := by exact_mod_cast this.symm
    rw [this]; push_cast; ring
  rw [e, Real.rpow_natCast, pow_mul, alpha_cube]

/-- **The non-excess case of Theorem E** (`proof.md` E3–E5): for an embedded frame with good
children everywhere and a passing factor test, `h(G) ≤ 2^⌊n/3⌋` when `n ≡ 2 (mod 3)`. -/
theorem hcTot_le_of_good (hF : F.wf = true) {A : List (ℕ × ℕ)} {K : ℕ}
    (hfac : xpFacOK F A F.confMus K = true) (hG : IsCubicMG w T) (hs : IsSimpleMG w T)
    (hec : EC3 w T) (hgirth : GirthGe 5 w T) (hR : FrameEmb F w T v p) (hA : PortAdj F w p A)
    (hk : 0 < F.k) {j₀ : ℕ} (hj₀ : j₀ ∈ F.port) (hn : T.card % 3 = 2)
    (hgood : ∀ μ ∈ F.confMus, ChildGood w (T \ frameU F v p μ)) :
    hcTot w T ≤ 2 ^ (T.card / 3) := by
  have hconn := gconn_of_ec3 hec (hR.vmem 0 hk)
  have hE2 := hcTot_le_expansion hG hs (FrameEmb.frameS_subset hF hR) (hR.pmem j₀ hj₀)
    (FrameEmb.p_not_mem hF hR hj₀)
  have hX := expSum_le_of_good hF hfac hG hs hconn hgirth hR hA hk hgood
  rw [alpha_rpow_sub_two hn] at hX
  have : (hcTot w T : ℝ) ≤ 2 ^ (T.card / 3) :=
    le_trans (by exact_mod_cast hE2) hX
  exact_mod_cast this

/-- **The non-excess case, with the dichotomy**: if no configuration of the frame has an excess
child (and the graph is bigger than the frame with its ports), `h(G) ≤ 2^⌊n/3⌋`. -/
theorem hcTot_le_of_noExcess (hF : F.wf = true) {A : List (ℕ × ℕ)} {K : ℕ}
    (hfac : xpFacOK F A F.confMus K = true) (hG : IsCubicMG w T) (hs : IsSimpleMG w T)
    (hec : EC3 w T) (hgirth : GirthGe 5 w T) (hR : FrameEmb F w T v p) (hA : PortAdj F w p A)
    (hk : 0 < F.k) {j₀ : ℕ} (hj₀ : j₀ ∈ F.port) (hn : T.card % 3 = 2)
    (hbig : F.k + F.port.length < T.card)
    (hno : ∀ μ ∈ F.confMus, ¬ Excess w (T \ frameU F v p μ)) :
    hcTot w T ≤ 2 ^ (T.card / 3) := by
  obtain ⟨hc, hexp, -⟩ := xpFacOK_spec hfac
  refine hcTot_le_of_good hF hfac hG hs hec hgirth hR hA hk hj₀ hn fun μ hμ => ?_
  have hU := FrameEmb.frameU_subset hF hR μ hμ
  have hUne : (frameU F v p μ).Nonempty := ⟨v 0, mem_union_left _ (mem_frameS.2 ⟨0, hk, rfl⟩)⟩
  have hLp : (F.confL μ).length ≤ F.port.length := by
    have hnd : (F.confL μ).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine (card_le_card (s := (F.confL μ).toFinset) (t := F.port.toFinset) fun j hj => ?_).trans
      (List.toFinset_card_le _)
    exact List.mem_toFinset.2 (FrameEmb.confL_port hF hR hμ (List.mem_toFinset.1 hj))
  have hX : (T \ frameU F v p μ).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    intro hTU
    have := card_le_card hTU
    rw [FrameEmb.card_frameU hF hR hμ] at this
    omega
  have hdef : 3 * (frameU F v p μ).card ≤ 2 * (edges w (frameU F v p μ)).card + 10 := by
    have h3 := hexp μ hμ
    simp only [xpExpOK, Bool.and_eq_true, decide_eq_true_eq] at h3
    rw [FrameEmb.card_frameU hF hR hμ, FrameEmb.card_edges_frameU hF hR hA hc hμ]
    exact h3.2
  exact (childGood_or_excess hG hs hec hU hUne hX hdef).resolve_right (hno μ hμ)

/-! ### The three frame cases -/

/-- **Girth 5, pentagon with no adjacent ports** (`proof.md` E4): unless some configuration is
excess, `h(G) ≤ 2^⌊n/3⌋` (the factor is `15/16`). -/
theorem hcTot_le_pent (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hgirth : GirthGe 5 w T) (hR : FrameEmb pent w T v p) (hA : PortAdj pent w p [])
    (hn : T.card % 3 = 2) (hbig : 10 < T.card)
    (hno : ∀ μ ∈ pent.confMus, ¬ Excess w (T \ frameU pent v p μ)) :
    hcTot w T ≤ 2 ^ (T.card / 3) :=
  hcTot_le_of_noExcess pent_wf xpFacOK_pent hG hs hec hgirth hR hA (by decide) (j₀ := 0) (by decide)
    hn hbig hno

/-- **Girth 6, hexagon with no adjacent opposite ports** (`proof.md` E5): unless some configuration
is excess, `h(G) ≤ 2^⌊n/3⌋` (the factor is exactly 1). -/
theorem hcTot_le_hex (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hgirth : GirthGe 5 w T) (hR : FrameEmb hex w T v p) (hA : PortAdj hex w p [])
    (hn : T.card % 3 = 2) (hbig : 12 < T.card)
    (hno : ∀ μ ∈ hex.confMus, ¬ Excess w (T \ frameU hex v p μ)) :
    hcTot w T ≤ 2 ^ (T.card / 3) :=
  hcTot_le_of_noExcess hex_wf xpFacOK_hex hG hs hec hgirth hR hA (by decide) (j₀ := 0) (by decide)
    hn hbig hno

/-- **Girth 6, the `θ`-expansion** (`proof.md` E5): for port adjacencies `A ⊊ thetaPairs` (all six
would make `G` the Heawood graph), unless some configuration is excess, `h(G) ≤ 2^⌊n/3⌋`. -/
theorem hcTot_le_theta (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hgirth : GirthGe 5 w T) (hR : FrameEmb theta w T v p) {A : List (ℕ × ℕ)}
    (hA : PortAdj theta w p A) (hAs : A ∈ thetaPairs.sublists) (hAne : A ≠ thetaPairs)
    (hn : T.card % 3 = 2) (hbig : 14 < T.card)
    (hno : ∀ μ ∈ theta.confMus, ¬ Excess w (T \ frameU theta v p μ)) :
    hcTot w T ≤ 2 ^ (T.card / 3) :=
  hcTot_le_of_noExcess theta_wf (xpFacOK_theta A hAs hAne) hG hs hec hgirth hR hA (by decide)
    (j₀ := 1) (by decide) hn hbig hno

end Eppstein
