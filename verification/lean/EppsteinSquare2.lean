import EppsteinSquare

/-!
# Step 5 of Theorem M: 5b, and Lemma 5c as an induction step (Milestone 3)

* **5b** (`step5b`): `a' = c' = z`, `b' ≠ d'`.
* **The 5c reduction** (`step5c_core`): for a square with four distinct ports, every edge `e` off
  the edges of `Q` satisfies `h(G, e) ≤ h(G₁, f₁) + h(G₂, f₂)` for edges `fᵢ` of the cubic
  multigraphs `G₁ = G - Q + a'b' + c'd'`, `G₂ = G - Q + b'c' + d'a'` (Lemma 5c, exact form, of
  `EppsteinSquare5c`); so bounds `F(n - 3)` on both give `F(n)` (`step5c_of_bounds`).
* **5c(i)** (`step5c_i`): no two opposite sides covered; then `N(Gᵢ) ≤ n - 3` and the induction
  hypothesis gives the bounds.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

namespace SqPorts

variable {a b c d a₁ b₁ c₁ d₁ : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁)
include P

/-- **Reflecting the square** `abcd ↦ adcb`. -/
theorem reflect : SqPorts w S a d c b a₁ d₁ c₁ b₁ := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  exact ⟨P.ha, P.hd, P.hc, P.hb, nbrs_swap12 P.na, P.ndd, nbrs_swap12 P.nc, P.nb, by nodup_tac,
    ⟨P.pa.1, P.pa.2.2.2, P.pa.2.2.1, P.pa.2.1⟩, ⟨P.pd.1, P.pd.2.2.2, P.pd.2.2.1, P.pd.2.1⟩,
    ⟨P.pc.1, P.pc.2.2.2, P.pc.2.2.1, P.pc.2.1⟩, ⟨P.pb.1, P.pb.2.2.2, P.pb.2.2.1, P.pb.2.1⟩,
    Ne.symm P.hda, Ne.symm P.hcd, Ne.symm P.hbc, Ne.symm P.hab⟩

/-- An edge of `G` away from `Q` is an edge of every square reduction. -/
theorem mem_edges_sq {x₁ y₁ x₂ y₂ : V} {e : Sym2 V} (he : e ∈ edges w S) (ha : a ∉ e)
    (hb : b ∉ e) (hc : c ∉ e) (hd : d ∉ e) :
    e ∈ edges (addEdge (addEdge w x₁ y₁) x₂ y₂) (sqS S a b c d) := by
  have := mem_edges.1 he
  refine mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz => ?_, ?_, this.2.2⟩
  · refine mem_sqS.2 ⟨(Finset.mem_sym2_iff.1 this.1) z hz, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact ha hz
    · rintro rfl; exact hb hz
    · rintro rfl; exact hc hz
    · rintro rfl; exact hd hz
  · have h1 : w e ≤ addEdge w x₁ y₁ e := by unfold addEdge; split_ifs <;> omega
    have h2 : addEdge w x₁ y₁ e ≤ addEdge (addEdge w x₁ y₁) x₂ y₂ e := by
      unfold addEdge; split_ifs <;> omega
    have := this.2.1
    omega

end SqPorts

theorem mem_edges_added {w : Sym2 V → ℕ} {T : Finset V} {x y x₂ y₂ : V} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) : s(x, y) ∈ edges (addEdge (addEdge w x y) x₂ y₂) T := by
  refine mk_mem_edges.2 ⟨hx, hy, ?_, hxy⟩
  have : 1 ≤ addEdge w x y s(x, y) := by rw [addEdge_self]; omega
  have h2 : addEdge w x y s(x, y) ≤ addEdge (addEdge w x y) x₂ y₂ s(x, y) := by
    unfold addEdge; split_ifs <;> omega
  omega

theorem mem_edges_added₂ {w : Sym2 V → ℕ} {T : Finset V} {x y x₂ y₂ : V} (hx : x₂ ∈ T)
    (hy : y₂ ∈ T) (hxy : x₂ ≠ y₂) : s(x₂, y₂) ∈ edges (addEdge (addEdge w x y) x₂ y₂) T :=
  mk_mem_edges.2 ⟨hx, hy, by rw [addEdge_self]; omega, hxy⟩

/-- The edges of `Q` excluded from `e`. -/
def OffQ (a b c d : V) (e : Sym2 V) : Prop :=
  e ≠ s(a, b) ∧ e ≠ s(b, c) ∧ e ≠ s(c, d) ∧ e ≠ s(d, a)

/-! ### 5b -/

/-- In 5b the third neighbour `z₂` of `z = a' = c'` is not `b'`: else `Q ∪ {z, b'}` is left by
two edges. -/
theorem z₂_ne (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) {a b c d z b₁ d₁ z₂ : V}
    (P : SqPorts w S a b c d z b₁ z d₁) (hbd₁ : b₁ ≠ d₁) (nz : nbrs w S z = {a, c, z₂}) :
    z₂ ≠ b₁ := by
  intro h
  have hzb : z ∈ nbrs w S b₁ := by
    rw [← h]; exact mem_nbrs_symm P.ha₁ (by rw [nz]; simp)
  obtain ⟨t, ht, htb, htz, nb₁⟩ := exists_third (card_nbrs_of_simple hG hs P.hb₁) P.b_b₁ hzb
    (Ne.symm P.pa.2.1)
  have hK : ({a, b, c, d, z, b₁} : Finset V) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [P.ha, P.hb, P.hc, P.hd, P.ha₁, P.hb₁]
  have hcr : (cross {a, b, c, d, z, b₁} (edges w S)).card ≤ 2 := by
    refine card_le_two_of_subset (f := s(d, d₁)) (g := s(b₁, t)) (cross_subset_of ?_)
    intro x hx y hy hyK
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [P.na] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp at hyK
    · rw [P.nb] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp at hyK
    · rw [P.nc] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp at hyK
    · rw [P.ndd] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp at hyK
      · simp at hyK
      · simp
    · rw [nz] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp at hyK
      · simp at hyK
      · simp [h] at hyK
    · rw [nb₁] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp at hyK
      · simp at hyK
      · simp
  have hd₁K := hec.mem hK (mem_insert_self a _) hcr P.hd₁
  simp only [mem_insert, mem_singleton] at hd₁K
  rcases hd₁K with h1 | h1 | h1 | h1 | h1 | h1
  exacts [P.pd.1 h1, P.pd.2.1 h1, P.pd.2.2.1 h1, P.pd.2.2.2 h1, P.hda h1, hbd₁ h1.symm]

/-- **Step 5b**: `a' = c' = z`, `b' ≠ d'`; `h(G, e) ≤ 2·F(n - 4) ≤ F(n)`. -/
theorem step5b {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V} (hG : IsCubicMG w S)
    (hs : IsSimpleMG w S) (hec : EC3 w S) (IH : MIH V S.card) {a b c d z b₁ d₁ : V}
    (P : SqPorts w S a b c d z b₁ z d₁) (hbd₁ : b₁ ≠ d₁) {e : Sym2 V} (he : e ∈ edges w S)
    (heQ : OffQ a b c d e) : hcW w S e ≤ F (bigN w S) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  obtain ⟨z₂, hz₂, hz₂a, hz₂c, nz⟩ := exists_third (card_nbrs_of_simple hG hs P.ha₁) P.a_a₁
    P.c_c₁ hac
  have hz₂b₁ := z₂_ne hG hs hec P hbd₁ nz
  have hz₂d₁ := z₂_ne hG hs hec P.reflect (Ne.symm hbd₁) nz
  have hz₂z := ne_of_nbrs hz₂
  have hz₂b : z₂ ≠ b := by
    intro h
    have : z ∈ nbrs w S z₂ := mem_nbrs_symm P.ha₁ hz₂
    rw [h, P.nb] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1
    exacts [P.pa.1 h1, P.pa.2.2.1 h1, P.hab h1]
  have hz₂d : z₂ ≠ d := by
    intro h
    have : z ∈ nbrs w S z₂ := mem_nbrs_symm P.ha₁ hz₂
    rw [h, P.ndd] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1
    exacts [P.pa.1 h1, P.pa.2.2.1 h1, P.hda h1.symm]
  have hz₂S : z₂ ∈ S := mem_S_of_nbrs hz₂
  have hnd8 : [a, b, c, d, z, b₁, d₁, z₂].Nodup := by
    obtain ⟨p1, p2, p3, p4⟩ := P.pa
    obtain ⟨q1, q2, q3, q4⟩ := P.pb
    obtain ⟨r1, r2, r3, r4⟩ := P.pd
    have := P.hab; have := P.hda
    nodup_tac
  have H : Sq5bHyp w S a b c d z b₁ d₁ z₂ :=
    ⟨P.ha, P.hb, P.hc, P.hd, P.ha₁, P.hb₁, P.hd₁, hz₂S, hnd8, P.na, P.nb, P.nc, P.ndd, nz,
      w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp), w_eq_one_of_nbrs hs P.hb (by rw [P.nb]; simp),
      w_eq_one_of_nbrs hs P.hc (by rw [P.nc]; simp),
      w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp),
      w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp),
      w_eq_one_of_nbrs hs P.hc (by rw [P.nc]; simp),
      w_eq_one_of_nbrs hs P.hb (by rw [P.nb]; simp),
      w_eq_one_of_nbrs hs P.hd (by rw [P.ndd]; simp), w_eq_one_of_nbrs hs P.ha₁ hz₂⟩
  have hne : s(z, b₁) ≠ s(z, d₁) := fun e => hbd₁ (Sym2.congr_right.1 e)
  have hcub : IsCubicMG (sqW w z b₁ d₁) (sqS S a b c d) :=
    P.sq_cubic hG hs P.a₁S' P.b₁S' P.a₁S' P.d₁S' P.hab (Ne.symm P.hda) hne (fun _ _ => rfl)
  have hN : bigN (sqW w z b₁ d₁) (sqS S a b c d) + 4 ≤ bigN w S := by
    have h1 := bigN_sq_le hs (fun t ht => (mem_sqS.1 ht).1) hne (w := w) (T := sqS S a b c d)
    rw [H.w_zb₁, H.w_zd₁] at h1
    simp only [zero_ne_one, if_false, add_zero] at h1
    have h2 := P.card_sqS
    rw [bigN_of_simple hs]
    exact (Nat.add_le_add_right h1 4).trans h2.le
  have hlt := P.card_lt
  have hb2 : ∀ f ∈ edges (sqW w z b₁ d₁) (sqS S a b c d),
      2 * hcW (sqW w z b₁ d₁) (sqS S a b c d) f ≤ F (bigN w S) := fun f hf =>
    (Nat.mul_le_mul_left 2 (IH _ _ _ hcub hf hlt)).trans (F_step_two (by omega))
  have ezb : s(z, b₁) ∈ edges (sqW w z b₁ d₁) (sqS S a b c d) :=
    mk_mem_edges.2 ⟨P.a₁S', P.b₁S', by rw [H.sqW_zb₁]; norm_num, P.hab⟩
  have ezd : s(z, d₁) ∈ edges (sqW w z b₁ d₁) (sqS S a b c d) :=
    mk_mem_edges.2 ⟨P.a₁S', P.d₁S', by rw [H.sqW_zd₁]; norm_num, Ne.symm P.hda⟩
  have ezz : s(z, z₂) ∈ edges (sqW w z b₁ d₁) (sqS S a b c d) :=
    mk_mem_edges.2 ⟨P.a₁S', P.mem_sqS' hz₂S hz₂a hz₂b hz₂c hz₂d, by rw [H.sqW_zz₂]; norm_num,
      Ne.symm hz₂z⟩
  have hsum : hcW (sqW w z b₁ d₁) (sqS S a b c d) s(z, b₁) +
      hcW (sqW w z b₁ d₁) (sqS S a b c d) s(z, d₁) ≤ F (bigN w S) := by
    have := IH _ _ _ hcub ezb hlt
    have := IH _ _ _ hcub ezd hlt
    have := F_step_two (N' := bigN (sqW w z b₁ d₁) (sqS S a b c d)) (N := bigN w S) (by omega)
    omega
  obtain ⟨n1, n2, n3, n4⟩ := heQ
  by_cases hon : a ∈ e ∨ b ∈ e ∨ c ∈ e ∨ d ∈ e ∨ z ∈ e
  · rcases hon with h | h | h | h | h
    · obtain ⟨t, ht, rfl⟩ := edge_at he h
      rw [P.na] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> subst h'
      · exact absurd rfl n1
      · exact absurd Sym2.eq_swap n4
      · rw [H.hcW_az]; exact hsum
    · obtain ⟨t, ht, rfl⟩ := edge_at he h
      rw [P.nb] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> subst h'
      · exact absurd Sym2.eq_swap n1
      · exact absurd rfl n2
      · rw [H.hcW_bb₁]; exact hb2 _ ezb
    · obtain ⟨t, ht, rfl⟩ := edge_at he h
      rw [P.nc] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> subst h'
      · exact absurd Sym2.eq_swap n2
      · exact absurd rfl n3
      · rw [H.hcW_cz]; exact hsum
    · obtain ⟨t, ht, rfl⟩ := edge_at he h
      rw [P.ndd] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> subst h'
      · exact absurd rfl n4
      · exact absurd Sym2.eq_swap n3
      · rw [H.hcW_dd₁]; exact hb2 _ ezd
    · obtain ⟨t, ht, rfl⟩ := edge_at he h
      rw [nz] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> subst h'
      · rw [Sym2.eq_swap, H.hcW_az]; exact hsum
      · rw [Sym2.eq_swap, H.hcW_cz]; exact hsum
      · rw [H.hcW_zz₂]; exact hb2 _ ezz
  · push_neg at hon
    obtain ⟨ha', hb', hc', hd', hz'⟩ := hon
    rw [H.hcW_eq_outside ha' hb' hc' hd' hz']
    exact hb2 _ (P.mem_edges_sq he ha' hb' hc' hd')

/-! ### 5c: the reduction as an induction step -/

theorem sq5cHyp_of (hs : IsSimpleMG w S) {a b c d a₁ b₁ c₁ d₁ : V}
    (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁) (hbd₁ : b₁ ≠ d₁) :
    Sq5cHyp w S a b c d a₁ b₁ c₁ d₁ := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  obtain ⟨p1, p2, p3, p4⟩ := P.pa
  obtain ⟨q1, q2, q3, q4⟩ := P.pb
  obtain ⟨r1, r2, r3, r4⟩ := P.pc
  obtain ⟨s1, s2, s3, s4⟩ := P.pd
  have := P.hab; have := P.hbc; have := P.hcd; have := P.hda
  exact ⟨P.ha, P.hb, P.hc, P.hd, P.ha₁, P.hb₁, P.hc₁, P.hd₁, by nodup_tac, P.na, P.nb, P.nc, P.ndd,
    w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp), w_eq_one_of_nbrs hs P.hb (by rw [P.nb]; simp),
    w_eq_one_of_nbrs hs P.hc (by rw [P.nc]; simp), w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp),
    w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp), w_eq_one_of_nbrs hs P.hb (by rw [P.nb]; simp),
    w_eq_one_of_nbrs hs P.hc (by rw [P.nc]; simp), w_eq_one_of_nbrs hs P.hd (by rw [P.ndd]; simp)⟩

theorem sq1_cubic (hG : IsCubicMG w S) (hs : IsSimpleMG w S) {a b c d a₁ b₁ c₁ d₁ : V}
    (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁) (hbd₁ : b₁ ≠ d₁) :
    IsCubicMG (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) := by
  have := P.hbc; have := P.hda
  exact P.sq_cubic hG hs P.a₁S' P.b₁S' P.c₁S' P.d₁S' P.hab P.hcd (by sym2_ne) (fun _ _ => rfl)

theorem sq2_cubic (hG : IsCubicMG w S) (hs : IsSimpleMG w S) {a b c d a₁ b₁ c₁ d₁ : V}
    (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁) (hbd₁ : b₁ ≠ d₁) :
    IsCubicMG (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) := by
  have := P.hda; have := P.hbc; have := P.hab; have := P.hcd
  exact P.sq_cubic hG hs P.b₁S' P.c₁S' P.d₁S' P.a₁S' P.hbc P.hda (by sym2_ne)
    (fun _ _ => by omega)

/-- **Lemma 5c as a reduction**: `h(G, e) ≤ h(G₁, f₁) + h(G₂, f₂)` for every `e` off `E(Q)`. -/
theorem step5c_core (hs : IsSimpleMG w S) {a b c d a₁ b₁ c₁ d₁ : V}
    (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁) (hbd₁ : b₁ ≠ d₁) {e : Sym2 V}
    (he : e ∈ edges w S) (heQ : OffQ a b c d e) :
    ∃ f₁ ∈ edges (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d), ∃ f₂ ∈ edges (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d),
      hcW w S e ≤ hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) f₁ +
        hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) f₂ := by
  have H := sq5cHyp_of hs P hac₁ hbd₁
  obtain ⟨n1, n2, n3, n4⟩ := heQ
  have e1ab : s(a₁, b₁) ∈ edges (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) :=
    mem_edges_added P.a₁S' P.b₁S' P.hab
  have e1cd : s(c₁, d₁) ∈ edges (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) :=
    mem_edges_added₂ P.c₁S' P.d₁S' P.hcd
  have e2bc : s(b₁, c₁) ∈ edges (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) :=
    mem_edges_added P.b₁S' P.c₁S' P.hbc
  have e2da : s(d₁, a₁) ∈ edges (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) :=
    mem_edges_added₂ P.d₁S' P.a₁S' P.hda
  by_cases hon : a ∈ e ∨ b ∈ e ∨ c ∈ e ∨ d ∈ e
  · rcases hon with h | h | h | h
    · obtain ⟨t, ht, rfl⟩ := edge_at he h
      rw [P.na] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> subst h'
      · exact absurd rfl n1
      · exact absurd Sym2.eq_swap n4
      · exact ⟨_, e1ab, _, e2da, H.hcW_aa₁.le⟩
    · obtain ⟨t, ht, rfl⟩ := edge_at he h
      rw [P.nb] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> subst h'
      · exact absurd Sym2.eq_swap n1
      · exact absurd rfl n2
      · exact ⟨_, e1ab, _, e2bc, H.hcW_bb₁.le⟩
    · obtain ⟨t, ht, rfl⟩ := edge_at he h
      rw [P.nc] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> subst h'
      · exact absurd Sym2.eq_swap n2
      · exact absurd rfl n3
      · exact ⟨_, e1cd, _, e2bc, H.hcW_cc₁.le⟩
    · obtain ⟨t, ht, rfl⟩ := edge_at he h
      rw [P.ndd] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> subst h'
      · exact absurd rfl n4
      · exact absurd Sym2.eq_swap n3
      · exact ⟨_, e1cd, _, e2da, H.hcW_dd₁.le⟩
  · push_neg at hon
    obtain ⟨ha', hb', hc', hd'⟩ := hon
    exact ⟨e, P.mem_edges_sq he ha' hb' hc' hd', e, P.mem_edges_sq he ha' hb' hc' hd',
      H.hcW_le_off ha' hb' hc' hd'⟩

/-- **Bounds `F(n - 3)` on both reduced graphs give `F(n)`.** -/
theorem step5c_of_bounds (hs : IsSimpleMG w S) {a b c d a₁ b₁ c₁ d₁ : V}
    (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁) (hbd₁ : b₁ ≠ d₁) {e : Sym2 V}
    (he : e ∈ edges w S) (heQ : OffQ a b c d e)
    (h₁ : ∀ f ∈ edges (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d),
      hcW (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) f ≤ F (S.card - 3))
    (h₂ : ∀ f ∈ edges (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d),
      hcW (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) f ≤ F (S.card - 3)) :
    hcW w S e ≤ F (bigN w S) := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hle⟩ := step5c_core hs P hac₁ hbd₁ he heQ
  have h3 := P.card_sqS
  rw [bigN_of_simple hs, ← two_mul_F_sub S.card (by omega)]
  have := h₁ f₁ hf₁
  have := h₂ f₂ hf₂
  omega

/-- **Step 5c(i)**: no two opposite sides covered. -/
theorem step5c_i {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V} (hG : IsCubicMG w S)
    (hs : IsSimpleMG w S) (IH : MIH V S.card) {a b c d a₁ b₁ c₁ d₁ : V}
    (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁) (hbd₁ : b₁ ≠ d₁)
    (h13 : w s(a₁, b₁) = 0 ∨ w s(c₁, d₁) = 0) (h24 : w s(b₁, c₁) = 0 ∨ w s(d₁, a₁) = 0)
    {e : Sym2 V} (he : e ∈ edges w S) (heQ : OffQ a b c d e) : hcW w S e ≤ F (bigN w S) := by
  have h3 := P.card_sqS
  have hT : sqS S a b c d ⊆ S := fun t ht => (mem_sqS.1 ht).1
  have hN1 : bigN (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) ≤ S.card - 3 := by
    have hb := bigN_sq_le hs hT (w := w) (x₁ := a₁) (y₁ := b₁) (x₂ := c₁) (y₂ := d₁)
      (by have := P.hbc; have := P.hda; sym2_ne)
    have hle : (if w s(a₁, b₁) = 1 then 1 else 0) + (if w s(c₁, d₁) = 1 then 1 else 0) ≤ 1 := by
      have e1 : (if w s(a₁, b₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have e2 : (if w s(c₁, d₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      rcases h13 with h | h
      · have : (if w s(a₁, b₁) = 1 then 1 else 0) = 0 := by simp [h]
        omega
      · have : (if w s(c₁, d₁) = 1 then 1 else 0) = 0 := by simp [h]
        omega
    show bigN (addEdge (addEdge w a₁ b₁) c₁ d₁) (sqS S a b c d) ≤ S.card - 3
    omega
  have hN2 : bigN (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) ≤ S.card - 3 := by
    have hb := bigN_sq_le hs hT (w := w) (x₁ := b₁) (y₁ := c₁) (x₂ := d₁) (y₂ := a₁)
      (by have := P.hda; have := P.hbc; have := P.hab; have := P.hcd; sym2_ne)
    have hle : (if w s(b₁, c₁) = 1 then 1 else 0) + (if w s(d₁, a₁) = 1 then 1 else 0) ≤ 1 := by
      have e1 : (if w s(b₁, c₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have e2 : (if w s(d₁, a₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      rcases h24 with h | h
      · have : (if w s(b₁, c₁) = 1 then 1 else 0) = 0 := by simp [h]
        omega
      · have : (if w s(d₁, a₁) = 1 then 1 else 0) = 0 := by simp [h]
        omega
    show bigN (addEdge (addEdge w b₁ c₁) d₁ a₁) (sqS S a b c d) ≤ S.card - 3
    omega
  exact step5c_of_bounds hs P hac₁ hbd₁ he heQ
    (fun f hf => (IH _ _ _ (sq1_cubic hG hs P hac₁ hbd₁) hf P.card_lt).trans (F_mono hN1))
    (fun f hf => (IH _ _ _ (sq2_cubic hG hs P hac₁ hbd₁) hf P.card_lt).trans (F_mono hN2))

end Eppstein
