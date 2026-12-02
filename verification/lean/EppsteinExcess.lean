import EppsteinExcessReal
import EppsteinClosureN20
import EppsteinClosureE6a
import EppsteinClosureE6b
import EppsteinClosureE6c

/-!
# The excess case of Part E (Milestone 8)

**`excess_hcTot_le`** (`proof.md` E6, and the `n = 20` check): a 3-edge-connected simple cubic
graph of girth at least 5 with `n ≡ 2 (mod 6)`, `n ≥ 20`, and an excess configuration of a
pentagon, hexagon or `θ(3,3,3)` frame (`ExcessFrame`, Milestone 7) has `h(G) ≤ 2^⌊n/3⌋`.

The proof: E2 (`hcTot_le_of_expSum`) reduces it to the expansion sum; the expansion sum is the
check's leaf value of the canonical placement of the real graph (`expSum_le_of_rep`), after
relabelling the frame by an automorphism so that the configuration's unmatched set is one of the
check's representatives (`expSum_le_sym`); the checks are the `native_decide` files
`EppsteinClosureN20` (`n = 20`) and `EppsteinClosureE6a/b/c` (`n ≥ 26`, `n ≡ 2 mod 6`). For
`n ≥ 44` no member combination reaches the order, so the check is vacuous there.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace XS

open Cl Finset Classical

variable {V : Type*} [DecidableEq V]

/-! ### Automorphisms of the frame patterns -/

/-- `σ` (the list of images) is an automorphism of `F`, preserving the port vertices. -/
def autOK (F : FramePat) (σ : List ℕ) : Bool :=
  σ.length == F.k && decide σ.Nodup && σ.all (fun x => decide (x < F.k)) &&
    (List.range F.k).all (fun i => (List.range F.k).all fun j =>
      F.adjB (σ.getD i 0) (σ.getD j 0) == F.adjB i j) &&
    (List.range F.k).all fun i => F.port.contains (σ.getD i 0) == F.port.contains i

section Aut

variable {F : FramePat} {σ : List ℕ}

theorem autOK_spec (h : autOK F σ = true) :
    σ.length = F.k ∧ σ.Nodup ∧ (∀ x ∈ σ, x < F.k) ∧
      (∀ i < F.k, ∀ j < F.k, F.adjB (σ.getD i 0) (σ.getD j 0) = F.adjB i j) ∧
      ∀ i < F.k, (σ.getD i 0 ∈ F.port ↔ i ∈ F.port) := by
  unfold autOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun i hi => ?_⟩
  have := h5 i hi
  rw [Bool.eq_iff_iff] at this
  simpa using this

theorem autOK_lt (h : autOK F σ = true) {i : ℕ} (hi : i < F.k) : σ.getD i 0 < F.k := by
  obtain ⟨h1, -, h3, -, -⟩ := autOK_spec h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact h3 _ (List.getElem_mem _)

theorem autOK_inj (h : autOK F σ = true) {i j : ℕ} (hi : i < F.k) (hj : j < F.k)
    (e : σ.getD i 0 = σ.getD j 0) : i = j := by
  obtain ⟨h1, h2, -, -, -⟩ := autOK_spec h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at e
  exact (h2.getElem_inj_iff).1 e

theorem autOK_surj (h : autOK F σ = true) {j : ℕ} (hj : j < F.k) : ∃ i < F.k, σ.getD i 0 = j := by
  obtain ⟨h1, h2, h3, -, -⟩ := autOK_spec h
  have hsub : σ.toFinset ⊆ Finset.range F.k := fun x hx =>
    Finset.mem_range.2 (h3 x (List.mem_toFinset.1 hx))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range, List.toFinset_card_of_nodup h2, h1])
  have : j ∈ σ := List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hj)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 this
  exact ⟨i, by omega, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]⟩

end Aut

section AutEmb

variable {F : FramePat} {σ : List ℕ} {w : Sym2 V → ℕ} {T : Finset V} {v p : ℕ → V}

/-- **Relabelling an embedded frame by an automorphism.** -/
theorem frameEmb_aut (hF : F.wf = true) (hσ : autOK F σ = true) (hR : FrameEmb F w T v p) :
    FrameEmb F w T (fun i => v (σ.getD i 0)) (fun i => p (σ.getD i 0)) := by
  obtain ⟨-, -, -, hadj, hport⟩ := autOK_spec hσ
  have hpk : ∀ {i}, i ∈ F.port → i < F.k := fun hi => FrameEmb.port_lt hF hR hi
  refine ⟨fun i hi => hR.vmem _ (autOK_lt hσ hi), fun i hi j hj e => autOK_inj hσ hi hj
    (hR.vinj _ (autOK_lt hσ hi) _ (autOK_lt hσ hj) e), fun i hi j hj hne => ?_,
    fun i hi => hR.pmem _ ((hport i (hpk hi)).2 hi),
    fun i hi j hj => hR.pout _ ((hport i (hpk hi)).2 hi) _ (autOK_lt hσ hj),
    fun i hi => hR.padj _ ((hport i (hpk hi)).2 hi),
    fun i hi j hj e => autOK_inj hσ (hpk hi) (hpk hj)
      (hR.pinj _ ((hport i (hpk hi)).2 hi) _ ((hport j (hpk hj)).2 hj) e),
    fun i hi y hy => ?_⟩
  · rw [hR.adj _ (autOK_lt hσ hi) _ (autOK_lt hσ hj) (fun e => hne (autOK_inj hσ hi hj e)),
      hadj i hi j hj]
  · rcases hR.nbr _ (autOK_lt hσ hi) y hy with ⟨j', hj', rfl⟩ | ⟨hp, rfl⟩
    · obtain ⟨j, hj, e⟩ := autOK_surj hσ hj'
      exact Or.inl ⟨j, hj, by simp only [e]⟩
    · exact Or.inr ⟨(hport i hi).1 hp, rfl⟩

theorem frameS_aut (hσ : autOK F σ = true) :
    frameS F (fun i => v (σ.getD i 0)) = frameS F v := by
  ext x
  simp only [mem_frameS]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, autOK_lt hσ hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi, e⟩ := autOK_surj hσ hj
    exact ⟨i, hi, by simp only [e]⟩

end AutEmb

/-- The two lists have the same elements. -/
def sameSet (a b : List ℕ) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

theorem sameSet_spec {a b : List ℕ} (h : sameSet a b = true) (x : ℕ) : x ∈ a ↔ x ∈ b := by
  unfold sameSet at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.elem_eq_mem,
    decide_eq_true_eq] at h
  exact ⟨fun hx => h.1 x hx, fun hx => h.2 x hx⟩

/-- **The excess bound for every configuration**, by relabelling the frame so that the unmatched
set is a representative. -/
theorem expSum_le_sym {F : FramePat} (hF : F.wf = true) {sp : SPat} (hC : Compat F sp)
    (hk : 0 < sp.Sn) {auts reps : List (List ℕ)} (hauts : auts.all (autOK F) = true)
    (hcov : ∀ L ∈ F.confMus.map F.confL, ∃ σ ∈ auts, ∃ L0 ∈ reps,
      sameSet (L0.map fun i => σ.getD i 0) L = true)
    (hreps : ∀ L0 ∈ reps, L0.Nodup ∧ ∀ x ∈ L0, x < F.k) {okN : ℕ → Bool}
    (hchk : ∀ fr ∈ framesOf sp reps, FrameChecked MSBStar okN richBStar fr)
    {w : Sym2 V → ℕ} {T : Finset V} (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hg : GirthGe sp.g w T) {v p : ℕ → V} (hR : FrameEmb F w T v p) {μ : ℕ} (hμ : μ ∈ F.confMus)
    (hx : Excess w (T \ frameU F v p μ)) (hn : okN T.card = true) :
    expSum w T (frameS F v) ≤ 2 ^ ((T.card - 2) / 3) := by
  obtain ⟨σ, hσ, L0, hL0, hsame⟩ := hcov _ (List.mem_map_of_mem hμ)
  have hσ' : autOK F σ = true := List.all_eq_true.1 hauts σ hσ
  obtain ⟨hnd, hlt⟩ := hreps L0 hL0
  have hset := sameSet_spec hsame
  have hR' := frameEmb_aut hF hσ' hR
  obtain ⟨-, -, -, -, hport⟩ := autOK_spec hσ'
  have hLp : ∀ x ∈ L0, x ∈ F.port := by
    intro x hx
    have hm : σ.getD x 0 ∈ F.confL μ := (hset _).1 (List.mem_map_of_mem hx)
    exact (hport x (hlt x hx)).1 (FrameEmb.confL_port hF hR hμ hm)
  have hU : frameS F (fun i => v (σ.getD i 0)) ∪ (L0.map fun i => p (σ.getD i 0)).toFinset =
      frameU F v p μ := by
    rw [frameS_aut hσ', frameU]
    congr 1
    ext y
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hset _).1 (List.mem_map_of_mem hx), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 ((hset z).2 hz)
      exact ⟨x, hx, by rw [e]⟩
  have := expSum_le_of_rep hF hC hk hchk hG hs hec hg hR' hL0 hnd hLp (by rw [hU]; exact hx) hn
  rwa [frameS_aut hσ'] at this

/-! ### The data: automorphisms, compatibility, the checks -/

/-- The dihedral group of the pentagon. -/
def autsC5 : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 4, 3, 2, 1], [1, 0, 4, 3, 2], [1, 2, 3, 4, 0], [2, 1, 0, 4, 3],
    [2, 3, 4, 0, 1], [3, 2, 1, 0, 4], [3, 4, 0, 1, 2], [4, 0, 1, 2, 3], [4, 3, 2, 1, 0]]

/-- The dihedral group of the hexagon. -/
def autsC6 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [0, 5, 4, 3, 2, 1], [1, 0, 5, 4, 3, 2], [1, 2, 3, 4, 5, 0],
    [2, 1, 0, 5, 4, 3], [2, 3, 4, 5, 0, 1], [3, 2, 1, 0, 5, 4], [3, 4, 5, 0, 1, 2],
    [4, 3, 2, 1, 0, 5], [4, 5, 0, 1, 2, 3], [5, 0, 1, 2, 3, 4], [5, 4, 3, 2, 1, 0]]

/-- The automorphism group of `θ(3,3,3)` (order 12: permute the paths, swap the hubs). -/
def autsTh : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 7, 6, 5, 4], [0, 5, 4, 3, 2, 1, 6, 7],
    [0, 5, 4, 3, 7, 6, 1, 2], [0, 6, 7, 3, 2, 1, 5, 4], [0, 6, 7, 3, 4, 5, 1, 2],
    [3, 2, 1, 0, 5, 4, 7, 6], [3, 2, 1, 0, 6, 7, 4, 5], [3, 4, 5, 0, 1, 2, 7, 6],
    [3, 4, 5, 0, 6, 7, 2, 1], [3, 7, 6, 0, 1, 2, 4, 5], [3, 7, 6, 0, 5, 4, 2, 1]]

theorem autsC5_ok : autsC5.all (autOK pent) = true := by decide
theorem autsC6_ok : autsC6.all (autOK hex) = true := by decide
theorem autsTh_ok : autsTh.all (autOK theta) = true := by decide

theorem covC5 : ∀ L ∈ pent.confMus.map pent.confL, ∃ σ ∈ autsC5, ∃ L0 ∈ repsC5,
    sameSet (L0.map fun i => σ.getD i 0) L = true := by
  rw [confL_pent]; decide

theorem covC6 : ∀ L ∈ hex.confMus.map hex.confL, ∃ σ ∈ autsC6, ∃ L0 ∈ repsC6,
    sameSet (L0.map fun i => σ.getD i 0) L = true := by
  rw [confL_hex]; decide

theorem covTh : ∀ L ∈ theta.confMus.map theta.confL, ∃ σ ∈ autsTh, ∃ L0 ∈ repsTh,
    sameSet (L0.map fun i => σ.getD i 0) L = true := by
  rw [confL_theta]; decide

theorem repsC5_ok : ∀ L0 ∈ repsC5, L0.Nodup ∧ ∀ x ∈ L0, x < pent.k := by decide
theorem repsC6_ok : ∀ L0 ∈ repsC6, L0.Nodup ∧ ∀ x ∈ L0, x < hex.k := by decide
theorem repsTh_ok : ∀ L0 ∈ repsTh, L0.Nodup ∧ ∀ x ∈ L0, x < theta.k := by decide

theorem compat_pent : Compat pent spC5 where
  Sn := rfl
  edges_lt := by decide
  adj := by decide
  confL := by
    rw [show (pent.confMus.map fun μ => maskOf (pent.confL μ)) = (pent.confMus.map pent.confL).map maskOf
      by rw [List.map_map]; rfl, confL_pent]
    decide

theorem compat_hex : Compat hex spC6 where
  Sn := rfl
  edges_lt := by decide
  adj := by decide
  confL := by
    rw [show (hex.confMus.map fun μ => maskOf (hex.confL μ)) = (hex.confMus.map hex.confL).map maskOf
      by rw [List.map_map]; rfl, confL_hex]
    decide

theorem compat_theta : Compat theta spTh where
  Sn := rfl
  edges_lt := by decide
  adj := by decide
  confL := by
    rw [show (theta.confMus.map fun μ => maskOf (theta.confL μ)) = (theta.confMus.map theta.confL).map maskOf
      by rw [List.map_map]; rfl, confL_theta]
    decide

/-- The `n = 20` check covers every frame. -/
theorem allFrames_checkedN20 : ∀ fr ∈ allFrames, FrameChecked MSBStar okN20 richBStar fr :=
  frameChecked_of_ranges [(0, allFrames.length)]
    (fun j hj => ⟨_, List.mem_singleton_self _, Nat.zero_le _, hj⟩)
    (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact checkN20)

/-- The E6 check (three files) covers every frame. -/
theorem allFrames_checkedE6 : ∀ fr ∈ allFrames, FrameChecked MSBStar okE6 richBStar fr :=
  frameChecked_of_ranges [(0, 60), (60, 61), (61, allFrames.length)]
    (fun j hj => by
      rcases Nat.lt_or_ge j 60 with h | h
      · exact ⟨(0, 60), by simp, Nat.zero_le _, h⟩
      · rcases Nat.lt_or_ge j 61 with h' | h'
        · exact ⟨(60, 61), by simp, h, h'⟩
        · exact ⟨(61, allFrames.length), by simp, h', hj⟩)
    (fun r hr => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact checkE6a
      · exact checkE6b
      · exact checkE6c)

theorem framesC5_sub : ∀ fr ∈ framesOf spC5 repsC5, fr ∈ allFrames := fun _ h =>
  List.mem_append_left _ (List.mem_append_left _ h)
theorem framesC6_sub : ∀ fr ∈ framesOf spC6 repsC6, fr ∈ allFrames := fun _ h =>
  List.mem_append_left _ (List.mem_append_right _ h)
theorem framesTh_sub : ∀ fr ∈ framesOf spTh repsTh, fr ∈ allFrames := fun _ h =>
  List.mem_append_right _ h

end XS

open XS Cl in
/-- **The excess case of Part E** (`proof.md` E6 and the `n = 20` check; Milestone 8): a
3-edge-connected simple cubic graph of girth at least 5 on `n ≡ 2 (mod 6)`, `n ≥ 20` vertices
with an excess configuration of a pentagon, hexagon or `θ(3,3,3)` frame has `h(G) ≤ 2^⌊n/3⌋`. -/
theorem excess_hcTot_le {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {T : Finset V}
    (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T) (hg : GirthGe 5 w T)
    (h6 : T.card % 6 = 2) (h20 : 20 ≤ T.card) (hx : ExcessFrame w T) :
    hcTot w T ≤ 2 ^ (T.card / 3) := by
  have hdiv : T.card / 3 = (T.card - 2) / 3 := by omega
  obtain ⟨okN, hn, hall⟩ : ∃ okN : ℕ → Bool, okN T.card = true ∧
      ∀ fr ∈ allFrames, FrameChecked MSBStar okN richBStar fr := by
    by_cases h : T.card = 20
    · exact ⟨okN20, by simp [okN20, h], allFrames_checkedN20⟩
    · refine ⟨okE6, ?_, allFrames_checkedE6⟩
      simp only [okE6, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega
  rw [hdiv]
  rcases hx with ⟨v, p, hR, -, μ, hμ, hxμ⟩ | ⟨hg6, v, p, hR, -, μ, hμ, hxμ⟩ |
      ⟨hg6, v, p, A, hR, -, -, -, μ, hμ, hxμ⟩
  · exact hcTot_le_of_expSum pent_wf hG hs hR (j₀ := 0) (by decide)
      (expSum_le_sym pent_wf compat_pent (by decide) autsC5_ok covC5 repsC5_ok
        (fun fr h => hall fr (framesC5_sub fr h)) hG hs hec hg hR hμ hxμ hn)
  · exact hcTot_le_of_expSum hex_wf hG hs hR (j₀ := 0) (by decide)
      (expSum_le_sym hex_wf compat_hex (by decide) autsC6_ok covC6 repsC6_ok
        (fun fr h => hall fr (framesC6_sub fr h)) hG hs hec hg6 hR hμ hxμ hn)
  · exact hcTot_le_of_expSum theta_wf hG hs hR (j₀ := 1) (by decide)
      (expSum_le_sym theta_wf compat_theta (by decide) autsTh_ok covTh repsTh_ok
        (fun fr h => hall fr (framesTh_sub fr h)) hG hs hec hg6 hR hμ hxμ hn)

end Eppstein
