import EppsteinClosureDefs
import Mathlib.Data.Nat.Bitwise

/-!
# The closure checker: lemmas about its parts (Milestone 5)

Correctness of the computable pieces of `EppsteinClosureDefs`:
* bits: `lowBit_spec`, `sumRange_eq`, `finsetOf` (the vertex set of a mask);
* members: `nbrs_memW`, `Mem.deg_eq_card`, `Mem.degSum_eq`, and **the `pm` table**
  (`pmTableOf_spec`, `compile_T`): entry `mask` is `pm` of the member restricted to `mask`;
* member data: `phi_le_one_of_memberOK`;
* the list utilities: `allCombos_spec`, `prodLists_mem`, `allLists_mem`, `groupsOf_spec`;
* the verifiers: `verifyCycle_sound` (a cycle of the graph of `adj`), `verifyIso_sound` (an
  isomorphism `IsoOn` from the member).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace Cl

open Finset

/-! ### Bits -/

theorem lowBitAux_spec (mask : ℕ) : ∀ (k i : ℕ), (∃ j, i ≤ j ∧ j < i + k ∧ mask.testBit j = true) →
    i ≤ lowBitAux mask k i ∧ lowBitAux mask k i < i + k ∧
      mask.testBit (lowBitAux mask k i) = true ∧
      ∀ j, i ≤ j → j < lowBitAux mask k i → mask.testBit j = false
  | 0, i, ⟨j, h1, h2, _⟩ => by omega
  | k + 1, i, ⟨j, h1, h2, h3⟩ => by
    simp only [lowBitAux]
    split_ifs with h
    · exact ⟨le_rfl, by omega, h, fun j' h1' h2' => by omega⟩
    · have hj : i + 1 ≤ j := by
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact absurd h3 h
        · omega
      obtain ⟨a1, a2, a3, a4⟩ := lowBitAux_spec mask k (i + 1) ⟨j, hj, by omega, h3⟩
      refine ⟨by omega, by omega, a3, fun j' h1' h2' => ?_⟩
      rcases Nat.eq_or_lt_of_le h1' with rfl | hlt
      · simpa using h
      · exact a4 j' (by omega) h2'

/-- A set bit of a number below `2^n` is below `n`. -/
theorem lt_of_testBit_of_lt {mask n i : ℕ} (hm : mask < 2 ^ n) (h : mask.testBit i = true) :
    i < n := by
  by_contra hle
  push_neg at hle
  have := Nat.testBit_implies_ge h
  have : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hle
  omega

/-- **The lowest set bit.** -/
theorem lowBit_spec {mask n : ℕ} (h0 : mask ≠ 0) (hm : mask < 2 ^ n) :
    mask.testBit (lowBit mask n) = true ∧ lowBit mask n < n ∧
      ∀ j < lowBit mask n, mask.testBit j = false := by
  obtain ⟨i, hi⟩ := Nat.ne_zero_implies_bit_true h0
  have hin := lt_of_testBit_of_lt hm hi
  obtain ⟨-, a2, a3, a4⟩ := lowBitAux_spec mask n 0 ⟨i, Nat.zero_le _, by omega, hi⟩
  exact ⟨a3, by simpa using a2, fun j hj => a4 j (Nat.zero_le _) hj⟩

theorem sumRange_eq (f : ℕ → ℕ) : ∀ n, sumRange f n = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by rw [sumRange, sumRange_eq f n, Finset.sum_range_succ]

theorem testBit_xor_two_pow (x i j : ℕ) :
    (x ^^^ 2 ^ i).testBit j = (x.testBit j ^^ decide (i = j)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

/-- The vertex set of a mask. -/
def finsetOf (n mask : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => mask.testBit i.1 = true

theorem mem_finsetOf {n mask : ℕ} {i : Fin n} : i ∈ finsetOf n mask ↔ mask.testBit i.1 = true := by
  simp [finsetOf]

theorem finsetOf_zero (n : ℕ) : finsetOf n 0 = ∅ := by
  ext i; simp [finsetOf]

theorem finsetOf_full (n : ℕ) : finsetOf n (2 ^ n - 1) = Finset.univ := by
  ext i; simp [finsetOf, i.2]

/-- Clearing bit `x` erases `x`. -/
theorem finsetOf_xor {n mask x : ℕ} (hxn : x < n) (hx : mask.testBit x = true) :
    finsetOf n (mask ^^^ 2 ^ x) = (finsetOf n mask).erase ⟨x, hxn⟩ := by
  ext i
  simp only [mem_finsetOf, mem_erase, testBit_xor_two_pow]
  by_cases h : x = i.1
  · have : i = ⟨x, hxn⟩ := Fin.ext h.symm
    subst this
    simp [hx]
  · have : i ≠ ⟨x, hxn⟩ := fun e => h (by rw [e])
    simp [h, this]

/-! ### Lists and finsets of naturals -/

theorem length_filter_range (p : ℕ → Bool) : ∀ n,
    ((List.range n).filter p).length = ∑ i ∈ Finset.range n, if p i then 1 else 0
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_range p n,
      Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]

theorem card_filter_fin (p : ℕ → Bool) (n : ℕ) :
    (Finset.univ.filter fun i : Fin n => p i.1 = true).card = ((List.range n).filter p).length := by
  rw [length_filter_range, Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if p i = true then 1 else 0)]

theorem sum_map_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n, Finset.sum_range_succ]
    simp

theorem toArray_getD_map_range (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).toArray.getD i 0 = f i := by
  simp [hi]

theorem toArray_getD_map_range' {α : Type} [Inhabited α] (f : ℕ → α) (d : α) {n i : ℕ}
    (hi : i < n) : ((List.range n).map f).toArray.getD i d = f i := by
  simp [hi]

/-! ### Members -/

namespace Mem

theorem w_apply (M : Mem) (k : ℕ) (i j : Fin k) :
    M.w k s(i, j) = if M.adjB i.1 j.1 then 1 else 0 := rfl

theorem w_ne_zero (M : Mem) (k : ℕ) (i j : Fin k) : M.w k s(i, j) ≠ 0 ↔ M.adjB i.1 j.1 = true := by
  rw [w_apply]; split_ifs with h <;> simp [h]

theorem adjB_ne {M : Mem} {i j : ℕ} (h : M.adjB i j = true) : i ≠ j := by
  intro e; subst e; rw [adjB_self] at h; exact Bool.false_ne_true h

end Mem

/-- The neighbours in a member graph. -/
theorem nbrs_memW (M : Mem) (k : ℕ) (A : Finset (Fin k)) (x : Fin k) :
    nbrs (M.w k) A x = A.filter fun y => M.adjB x.1 y.1 = true := by
  ext y
  simp only [mem_nbrs, mem_filter, Mem.w_ne_zero]
  constructor
  · rintro ⟨-, hy, h⟩; exact ⟨hy, h⟩
  · rintro ⟨hy, h⟩
    exact ⟨fun e => Mem.adjB_ne h (by rw [e]), hy, h⟩

theorem Mem.deg_eq_card (M : Mem) {i : ℕ} (hi : i < M.n) :
    M.deg i = (nbrs (M.w M.n) Finset.univ ⟨i, hi⟩).card := by
  rw [nbrs_memW, deg, ← card_filter_fin]

theorem Mem.degSum_eq (M : Mem) :
    M.degSum = 2 * (Eppstein.edges (M.w M.n) Finset.univ).card := by
  rw [← sum_card_nbrs, degSum, sum_map_range, ← Fin.sum_univ_eq_sum_range (fun i => M.deg i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact M.deg_eq_card i.2

theorem Mem.testBit_nbMask (M : Mem) (i j : ℕ) :
    (M.nbMask i).testBit j = (decide (j < M.n) && M.adjB i j) := by
  unfold nbMask
  have key : ∀ (L : List ℕ) (acc : ℕ), (L.foldl (fun acc j => acc ||| 2 ^ j) acc).testBit j =
      (acc.testBit j || decide (j ∈ L)) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x L ih =>
      intro acc
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases h : x = j
      · subst h; simp
      · simp [h, Ne.symm h]
  rw [key, Nat.zero_testBit, Bool.false_or]
  simp only [List.mem_filter, List.mem_range]
  by_cases h1 : j < M.n <;> by_cases h2 : M.adjB i j = true <;> simp [h1, h2]

/-! ### The `pm` table -/

/-- The value the table should hold: `pm` of the member restricted to `mask`. -/
noncomputable def pmM (M : Mem) (mask : ℕ) : ℕ := pm (M.w M.n) (finsetOf M.n mask)

theorem pmStep_spec (M : Mem) {nb : Array ℕ} (hnb : ∀ x < M.n, nb.getD x 0 = M.nbMask x)
    {T : Array ℕ} {mask : ℕ} (hmask : mask < 2 ^ M.n)
    (hT : ∀ j < mask, T.getD j 0 = pmM M j) : pmStep nb M.n T mask = pmM M mask := by
  unfold pmStep
  split_ifs with h0
  · subst h0; rw [pmM, finsetOf_zero, pm_empty']
  obtain ⟨hx, hxn, hlow⟩ := lowBit_spec h0 hmask
  simp only
  generalize lowBit mask M.n = x at hx hxn hlow ⊢
  have hxX : (⟨x, hxn⟩ : Fin M.n) ∈ finsetOf M.n mask := mem_finsetOf.2 hx
  rw [hnb x hxn, sumRange_eq, pmM, pm_expand hxX, nbrs_memW, ← Fin.sum_univ_eq_sum_range]
  have hsum : ∀ (F : Fin M.n → ℕ),
      ∑ y ∈ (finsetOf M.n mask).filter (fun y => M.adjB (⟨x, hxn⟩ : Fin M.n).1 y.1 = true), F y =
        ∑ y : Fin M.n, if (y ∈ finsetOf M.n mask ∧ M.adjB x y.1 = true) then F y else 0 := by
    intro F
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp
  rw [hsum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hbit : ((mask ^^^ 2 ^ x) &&& M.nbMask x).testBit y.1 =
      (decide (y ∈ finsetOf M.n mask) && M.adjB x y.1) := by
    rw [Nat.testBit_and, testBit_xor_two_pow, M.testBit_nbMask]
    simp only [mem_finsetOf, y.2, decide_true, Bool.true_and]
    by_cases hyx : x = y.1
    · rw [← hyx, Mem.adjB_self]; simp
    · simp [hyx]
  rw [hbit]
  by_cases hc : y ∈ finsetOf M.n mask ∧ M.adjB x y.1 = true
  · obtain ⟨hyX, hadj⟩ := hc
    have hyx' : x ≠ y.1 := Mem.adjB_ne hadj
    have hyb : (mask ^^^ 2 ^ x).testBit y.1 = true := by
      rw [testBit_xor_two_pow]; simp [hyx', mem_finsetOf.1 hyX]
    rw [if_pos (show y ∈ finsetOf M.n mask ∧ M.adjB x y.1 = true from ⟨hyX, hadj⟩)]
    simp only [hyX, decide_true, hadj, Bool.and_self, if_true]
    have hxy : x < y.1 := by
      rcases Nat.lt_or_ge y.1 x with h | h
      · exact absurd (mem_finsetOf.1 hyX) (by rw [hlow _ h]; simp)
      · exact lt_of_le_of_ne h hyx'
    have hlt : mask ^^^ 2 ^ x ^^^ 2 ^ y.1 < mask := by
      apply Nat.lt_of_testBit y.1
      · rw [testBit_xor_two_pow]; simp [hyb]
      · exact mem_finsetOf.1 hyX
      · intro j hj
        rw [testBit_xor_two_pow, testBit_xor_two_pow]
        have h1 : x ≠ j := by omega
        have h2 : y.1 ≠ j := by omega
        simp [h1, h2]
    rw [hT _ hlt, pmM, finsetOf_xor y.2 hyb, finsetOf_xor hxn hx]
  · have : (decide (y ∈ finsetOf M.n mask) && M.adjB x y.1) = false := by
      cases hb : M.adjB x y.1
      · simp
      · have : y ∉ finsetOf M.n mask := fun hy => hc ⟨hy, hb⟩
        simp [this]
    rw [this, if_neg hc]
    simp

theorem length_filter_range' (p : ℕ → Bool) (f : ℕ → ℕ) : ∀ n,
    (((List.range n).filter p).map f).sum = ∑ i ∈ Finset.range n, if p i then f i else 0
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      length_filter_range' p f n, Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]

/-- The neighbour-list step equals the mask step. -/
theorem pmStepL_eq (M : Mem) {nbL : Array (List ℕ)} {nb : Array ℕ}
    (hL : ∀ x < M.n, nbL.getD x [] = (List.range M.n).filter (M.adjB x))
    (hb : ∀ x < M.n, nb.getD x 0 = M.nbMask x) (T : Array ℕ) {mask : ℕ}
    (hmask : mask < 2 ^ M.n) : pmStepL nbL M.n T mask = pmStep nb M.n T mask := by
  unfold pmStepL pmStep
  split_ifs with h0
  · rfl
  obtain ⟨-, hxn, -⟩ := lowBit_spec h0 hmask
  simp only
  generalize lowBit mask M.n = x at hxn ⊢
  rw [hL x hxn, hb x hxn, length_filter_range', sumRange_eq]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyn : y < M.n := Finset.mem_range.1 hy
  rw [Nat.testBit_and, M.testBit_nbMask]
  simp only [hyn, decide_true, Bool.true_and]
  cases h1 : M.adjB x y <;> cases h2 : (mask ^^^ 2 ^ x).testBit y <;> simp

theorem foldTable_spec (M : Mem) (st : Array ℕ → ℕ → ℕ)
    (hst : ∀ (T : Array ℕ) (mask : ℕ), mask < 2 ^ M.n → (∀ j < mask, T.getD j 0 = pmM M j) →
      st T mask = pmM M mask) :
    ∀ k ≤ 2 ^ M.n, ((List.range k).foldl (fun T mask => T.push (st T mask)) #[]).size = k ∧
      ∀ j < k, ((List.range k).foldl (fun T mask => T.push (st T mask)) #[]).getD j 0 =
        pmM M j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨hs, hv⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set T := (List.range k).foldl (fun T mask => T.push (st T mask)) #[]
    refine ⟨by rw [Array.size_push, hs], fun j hj => ?_⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split_ifs with hjk
    · subst hjk
      rw [Option.getD_some, hs]
      exact hst T _ (by omega) hv
    · have hjk' : j < k := by omega
      rw [← Array.getD_eq_getD_getElem?]
      exact hv j hjk'

theorem pmTableOf_aux (M : Mem) {nb : Array ℕ} (hnb : ∀ x < M.n, nb.getD x 0 = M.nbMask x) :
    ∀ k ≤ 2 ^ M.n, ((List.range k).foldl (fun T mask => T.push (pmStep nb M.n T mask)) #[]).size = k ∧
      ∀ j < k, ((List.range k).foldl (fun T mask => T.push (pmStep nb M.n T mask)) #[]).getD j 0 =
        pmM M j :=
  foldTable_spec M _ fun _ _ hm hT => pmStep_spec M hnb hm hT

/-- **The `pm` table is correct**: entry `mask` is `pm(M[mask])`. -/
theorem pmTableOf_spec (M : Mem) {nb : Array ℕ} (hnb : ∀ x < M.n, nb.getD x 0 = M.nbMask x)
    {mask : ℕ} (hm : mask < 2 ^ M.n) : (pmTableOf nb M.n).getD mask 0 = pmM M mask :=
  (pmTableOf_aux M hnb (2 ^ M.n) le_rfl).2 mask hm

/-- **The neighbour-list table is correct.** -/
theorem pmTableL_spec (M : Mem) {nbL : Array (List ℕ)}
    (hL : ∀ x < M.n, nbL.getD x [] = (List.range M.n).filter (M.adjB x)) {mask : ℕ}
    (hm : mask < 2 ^ M.n) : (pmTableL nbL M.n).getD mask 0 = pmM M mask := by
  have hb : ∀ x < M.n, ((List.range M.n).map M.nbMask).toArray.getD x 0 = M.nbMask x :=
    fun x hx => toArray_getD_map_range _ hx
  exact (foldTable_spec M _ (fun T mask hm hT => by
    rw [pmStepL_eq M hL hb T hm]; exact pmStep_spec M hb hm hT) (2 ^ M.n) le_rfl).2 mask hm

theorem compile_T (M : Mem) {mask : ℕ} (hm : mask < 2 ^ M.n) :
    (compile M).T.getD mask 0 = pmM M mask :=
  pmTableL_spec M (fun x hx => toArray_getD_map_range' _ [] hx) hm

theorem compile_dA (M : Mem) {i : ℕ} (hi : i < M.n) : (compile M).dA.getD i 0 = M.deg i :=
  toArray_getD_map_range _ hi

theorem compile_M (M : Mem) : (compile M).M = M := rfl

theorem compile_ds (M : Mem) : (compile M).ds = M.degSum := rfl

theorem compile_fr (M : Mem) : (compile M).fr = M.free := rfl

/-! ### Member data -/

theorem test1_iff (p k : ℕ) : p ^ 3 ≤ 2 ^ k ↔ (p : ℝ) * (alpha ^ k)⁻¹ ≤ 1 := by
  rw [le_iff_cube_le (by have := inv_alpha_pow_pos k; positivity) zero_le_one, pmul_cube, one_pow,
    div_le_iff₀ (by positivity), one_mul]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- `φ(X) ≤ 1 ↔ pm(X)³ ≤ 2^(e − v/2)`. -/
theorem phi_le_one_iff {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V) :
    phi w S ≤ 1 ↔ pm w S ^ 3 ≤ 2 ^ ((edges w S).card - S.card / 2) := by
  by_cases h0 : pm w S = 0
  · rw [phi_eq_zero_of_pm h0, h0]
    exact ⟨fun _ => by simp, fun _ => zero_le_one⟩
  · obtain ⟨heven, hle⟩ := even_and_le_of_pm_ne_zero h0
    rw [phi_eq_nat heven hle, test1_iff]

/-- **Member data**: `memberOK M` gives `φ(M) ≤ 1`. -/
theorem phi_le_one_of_memberOK {M : Mem} (h : memberOK M = true) :
    phi (M.w M.n) Finset.univ ≤ 1 := by
  rw [phi_le_one_iff]
  have hT := compile_T M (mask := 2 ^ M.n - 1) (by
    have := Nat.one_le_two_pow (n := M.n); omega)
  rw [pmM, finsetOf_full] at hT
  unfold memberOK memberOKC at h
  rw [compile_M, compile_ds, hT, M.degSum_eq] at h
  simp only [decide_eq_true_eq] at h
  rw [Finset.card_univ, Fintype.card_fin]
  simpa using h

/-! ### List utilities -/

theorem allCombos_spec {α : Type} : ∀ (Ls : List (List α)) (f : List α → Bool),
    allCombos Ls f = true → ∀ xs, List.Forall₂ (fun x L => x ∈ L) xs Ls → f xs = true
  | [], f, h, xs, hxs => by cases hxs; exact h
  | L :: Ls, f, h, xs, hxs => by
    cases hxs with
    | cons hx hrest =>
      simp only [allCombos, List.all_eq_true] at h
      exact allCombos_spec Ls _ (h _ hx) _ hrest

theorem prodLists_mem : ∀ (os : List (List ℕ)) (q : List ℕ),
    List.Forall₂ (fun x L => x ∈ L) q os → q ∈ prodLists os
  | [], q, h => by cases h; simp [prodLists]
  | o :: os, q, h => by
    cases h with
    | cons hx hrest =>
      simp only [prodLists, List.mem_flatMap, List.mem_map]
      exact ⟨_, hx, _, prodLists_mem os _ hrest, rfl⟩

theorem allLists_mem : ∀ (m k : ℕ) (L : List ℕ), L.length = m → (∀ x ∈ L, x < k) →
    L ∈ allLists m k
  | 0, k, L, hL, _ => by rw [List.length_eq_zero_iff] at hL; subst hL; simp [allLists]
  | m + 1, k, L, hL, hk => by
    cases L with
    | nil => simp at hL
    | cons x L =>
      simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨x, hk x (by simp), L, allLists_mem m k L (by simpa using hL)
        fun y hy => hk y (by simp [hy]), rfl⟩

/-- The list `[f 0, …, f (m-1)]`. -/
theorem forall₂_range {α : Type} (f : ℕ → α) (o : ℕ → List α) (m : ℕ)
    (h : ∀ s < m, f s ∈ o s) :
    List.Forall₂ (fun x L => x ∈ L) ((List.range m).map f) ((List.range m).map o) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append]
    exact List.rel_append (ih fun s hs => h s (by omega))
      (by simpa using h m (by omega))

theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {m s : ℕ} (hs : s < m) :
    ((List.range m).map f).getD s d = f s := by
  simp [hs]

/-! ### Grouping by interface vector -/

theorem groups_fold_spec {β : Type} (val : β → Bool) (key : β → List ℕ) :
    ∀ (L : List β) (h : Std.HashMap (List ℕ) (List β)) (D : List β),
      (∀ q ∈ D, val q = true → ∃ qs, h[key q]? = some qs ∧ q ∈ qs) →
      ∀ q ∈ D ++ L, val q = true → ∃ qs,
        (L.foldl (fun (h : Std.HashMap (List ℕ) (List β)) q =>
          if val q then h.insert (key q) (q :: h.getD (key q) []) else h) h)[key q]? = some qs ∧
          q ∈ qs := by
  intro L
  induction L with
  | nil => intro h D hD q hq hv; rw [List.append_nil] at hq; exact hD q hq hv
  | cons q₀ L ih =>
    intro h D hD q hq hv
    rw [List.foldl_cons]
    apply ih _ (D ++ [q₀]) _ q (by simpa using hq) hv
    intro q' hq' hv'
    by_cases h₀ : val q₀ = true
    · simp only [h₀, if_true]
      rw [Std.HashMap.getElem?_insert]
      by_cases hk : key q₀ = key q'
      · simp only [hk, beq_self_eq_true, if_true, Option.some.injEq, exists_eq_left',
          List.mem_cons]
        rcases List.mem_append.1 hq' with hq' | hq'
        · right
          obtain ⟨qs, hqs, hmem⟩ := hD q' hq' hv'
          rw [Std.HashMap.getD_eq_getD_getElem?, hqs, Option.getD_some]
          exact hmem
        · left; simpa using hq'
      · have : (key q₀ == key q') = false := by simpa using hk
        simp only [this, Bool.false_eq_true, if_false]
        rcases List.mem_append.1 hq' with hq' | hq'
        · exact hD q' hq' hv'
        · rw [List.mem_singleton] at hq'; subst hq'; exact absurd rfl hk
    · simp only [Bool.not_eq_true] at h₀
      simp only [h₀, Bool.false_eq_true, if_false]
      rcases List.mem_append.1 hq' with hq' | hq'
      · exact hD q' hq' hv'
      · rw [List.mem_singleton] at hq'; subst hq'; rw [h₀] at hv'; exact absurd hv' (by simp)

/-- **Every valid placement lies in the group of its vector.** -/
theorem groupsOf_spec (P : Pat) (C : MemC) (a : ℕ → ℕ) (ρ : ℕ) {q : List ℕ}
    (hq : q ∈ cands P C a ρ) (hv : validPl P C a ρ q = true) :
    ∃ qs, (vecOf P C a ρ q, qs) ∈ groupsOf P C a ρ ∧ q ∈ qs := by
  obtain ⟨qs, hqs, hmem⟩ := groups_fold_spec (validPl P C a ρ) (vecOf P C a ρ) (cands P C a ρ) ∅ []
    (by simp) q (by simpa using hq) hv
  exact ⟨qs, Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hqs, hmem⟩

/-! ### Graphs given by a symmetric Boolean adjacency -/

section AdjGraph

/-- The graph of a symmetric Boolean adjacency on frame vertices. -/
def adjW (adj : FV → FV → Bool) (hs : ∀ x y, adj x y = adj y x) : Sym2 FV → ℕ :=
  Sym2.lift ⟨fun x y => if adj x y then 1 else 0, fun x y => by simp only [hs x y]⟩

theorem adjW_ne_zero {adj : FV → FV → Bool} {hs : ∀ x y, adj x y = adj y x} {x y : FV} :
    adjW adj hs s(x, y) ≠ 0 ↔ adj x y = true := by
  simp only [adjW, Sym2.lift_mk]
  split_ifs with h <;> simp [h]

theorem chainB_sound {adj : FV → FV → Bool} {hs : ∀ x y, adj x y = adj y x} {S : Finset FV} :
    ∀ (x : FV) (l : List FV), x ∈ S → (∀ z ∈ l, z ∈ S) →
      chainB adj x l = true → List.Chain (GAdj (adjW adj hs) S) x l
  | x, [], _, _, _ => List.Chain.nil
  | x, y :: l, hx, hl, h => by
    simp only [chainB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨hne, hadj⟩, hrest⟩ := h
    have hy : y ∈ S := hl y (by simp)
    exact List.Chain.cons ⟨hx, hy, hne, adjW_ne_zero.2 hadj⟩
      (chainB_sound y l hy (fun z hz => hl z (by simp [hz])) hrest)

/-- **A verified cycle is a cycle** of the graph of `adj`, with fewer than `g` vertices. -/
theorem verifyCycle_sound {adj : FV → FV → Bool} (hs : ∀ x y, adj x y = adj y x)
    {verts : List FV} {g : ℕ} {c : List FV} (h : verifyCycle adj verts g c = true) :
    ∃ x t, IsCycleL (adjW adj hs) verts.toFinset x t ∧ t.length + 1 < g := by
  cases c with
  | nil => simp [verifyCycle] at h
  | cons x t =>
    simp only [verifyCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hmem : ∀ v ∈ x :: t, v ∈ verts.toFinset := fun v hv => by
      obtain ⟨v', hv', e⟩ := List.any_eq_true.1 (h4 v hv)
      rw [decide_eq_true_eq] at e
      exact List.mem_toFinset.2 (e ▸ hv')
    refine ⟨x, t, ⟨h1, h3, hmem, ?_⟩, h2⟩
    exact chainB_sound x (t ++ [x]) (hmem x (by simp))
      (fun z hz => by
        rcases List.mem_append.1 hz with hz | hz
        · exact hmem z (by simp [hz])
        · rw [List.mem_singleton] at hz; subst hz; exact hmem z (by simp)) h5

/-- **A verified isomorphism is an isomorphism** from member `k` onto the graph of `adj` on
`verts`. -/
theorem verifyIso_sound {MS : List Mem} {adj : FV → FV → Bool} (hs : ∀ x y, adj x y = adj y x)
    {verts : List FV} {k : ℕ} {σ : List FV} (h : verifyIso MS adj verts k σ = true) :
    k < MS.length ∧
      IsoOn (fun i : Fin (MS.getD k default).n => σ.getD i.1 (Sum.inl 0))
        ((MS.getD k default).w (MS.getD k default).n) Finset.univ (adjW adj hs) verts.toFinset := by
  simp only [verifyIso, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hk, hσl⟩, hvl⟩, hσn⟩, hvn⟩, hσv⟩, hadj⟩ := h
  set M := MS.getD k default
  have hget : ∀ i : Fin M.n, σ.getD i.1 (Sum.inl 0) = σ[i.1]'(by rw [hσl]; exact i.2) := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hσl]; exact i.2),
      Option.getD_some]
  have hinj : ∀ i j : Fin M.n, σ.getD i.1 (Sum.inl 0) = σ.getD j.1 (Sum.inl 0) → i = j := by
    intro i j e
    rw [hget, hget] at e
    exact Fin.ext ((hσn.getElem_inj_iff).1 e)
  refine ⟨hk, fun i _ j _ e => hinj i j e, ?_, fun i _ j _ hij => ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hget]
      obtain ⟨v', hv', e⟩ := List.any_eq_true.1 (hσv _ (List.getElem_mem _))
      rw [decide_eq_true_eq] at e
      exact List.mem_toFinset.2 (e ▸ hv')
    · rw [Finset.card_image_of_injective _ (fun i j e => hinj i j e), Finset.card_univ,
        Fintype.card_fin, List.toFinset_card_of_nodup hvn, hvl]
  · rw [Mem.w_ne_zero, adjW_ne_zero, ← hadj i.1 i.2 j.1 j.2]

end AdjGraph

end Cl

end Eppstein
