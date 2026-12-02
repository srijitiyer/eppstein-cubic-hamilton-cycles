import EppsteinGirthCycles
import EppsteinTotal

/-!
# E4: a pentagon with adjacent ports (Milestone 7)

`proof.md` E4, paper proof of Theorem `exact` (first case). Let `C = a b c d e` be a 5-cycle of a
simple cubic graph of girth at least 5, with ports `pa, …, pe`, and suppose `pa ∼ pc`. Lemma D2 at
the edge `ab` (`u = a`, `v = b`, `a₁ = e`, `a₂ = pa`, `b₁ = c`, `b₂ = pb`) gives
`h(G) ≤ h(G₁) + h(G₂)` with `G₁ = G − a − b + ec + pa pb` and `G₂ = G − a − b + e pb + pa c`.
* `C` gives the triangle `c d e` in `G₁`, with outer neighbours `pc, pd, pe`;
* the 5-cycle `a b c pc pa` gives the triangle `c pa pc` in `G₂`, with outer neighbours `d`, `xa`
  (third neighbour of `pa`) and `y` (third neighbour of `pc`).

The outer neighbours are distinct in both cases (girth 5), so the contractions `Gᵢ/Tᵢ` are
**simple** cubic graphs on `n − 4` vertices (`h(Gᵢ) = h(Gᵢ/Tᵢ)`, Step 3). Hence
`h(G) ≤ 2·B` for any bound `B` on `h` of simple cubic graphs on `n − 4` vertices
(`pent_adjacent`); with `B = 2^⌊(n−4)/3⌋` and `n ≡ 2 (mod 3)` this is `h(G) ≤ 2^⌊n/3⌋`
(`pent_adjacent_F`).

**Finding.** The paper allows a digon after the contraction (`max{E(n−4), F(n−3)}`); at girth 5
both contracted graphs are simple, so only `E(n−4)` is needed.

Also here: the reduced graphs of Lemma D2 are simple cubic (`D2Hyp.w1_cubic`, `w1_simple`,
`w2_cubic`, `w2_simple`), and a triangle contraction of a simple cubic graph with distinct outer
neighbours is simple cubic on `n − 2` vertices (`TriHyp.contract_simple`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S T : Finset V}

/-! ### Lemma D2: the reduced graphs are simple cubic -/

namespace D2Hyp

variable {u v a₁ a₂ b₁ b₂ : V} (H : D2Hyp w S u v a₁ a₂ b₁ b₂)
include H

/-- Swapping `b₁` and `b₂` exchanges `G₁` and `G₂`. -/
theorem swapB : D2Hyp w S u v a₁ a₂ b₂ b₁ := by
  have hnd := H.nodup
  refine ⟨H.hu, H.hv, H.nu, by rw [H.nv]; ext t; simp only [mem_insert, mem_singleton]; tauto, ?_,
    H.w12, H.w11, H.w22, H.w21, H.wuv, H.wua₁, H.wua₂, H.wvb₂, H.wvb₁⟩
  have p : [u, v, a₁, a₂, b₁, b₂].Perm [u, v, a₁, a₂, b₂, b₁] :=
    List.Perm.append_left [u, v, a₁, a₂] (List.Perm.swap b₂ b₁ [])
  exact p.nodup_iff.1 hnd

theorem mem_S'' {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) : t ∈ (S.erase u).erase v :=
  mem_erase.2 ⟨htv, mem_erase.2 ⟨htu, ht⟩⟩

theorem card_S' : ((S.erase u).erase v).card + 2 = S.card := by
  obtain ⟨huv, -⟩ := H.dist
  rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm huv, H.hv⟩), card_erase_of_mem H.hu]
  have : 2 ≤ S.card := by
    have := card_le_card (show ({u, v} : Finset V) ⊆ S by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [H.hu, H.hv])
    rwa [card_pair huv] at this
  omega

/-- **`G₁` is simple.** -/
theorem w1_simple (hs : IsSimpleMG w S) :
    IsSimpleMG (d2W₁ w a₁ a₂ b₁ b₂) ((S.erase u).erase v) := by
  obtain ⟨huv, hua₁, hua₂, hub₁, hub₂, hva₁, hva₂, hvb₁, hvb₂, ha₁a₂, ha₁b₁, ha₁b₂, ha₂b₁,
    ha₂b₂, hb₁b₂⟩ := H.dist
  have hne : s(a₁, b₁) ≠ s(a₂, b₂) := by sym2_ne
  intro p hp
  have hp' := mem_edges.1 hp
  by_cases h2 : p = s(a₂, b₂)
  · subst h2
    rw [d2W₁, addEdge_self, addEdge_ne (Ne.symm hne), H.w22]
  · by_cases h1 : p = s(a₁, b₁)
    · subst h1
      rw [d2W₁, addEdge_ne h2, addEdge_self, H.w11]
    · rw [d2W₁, addEdge_ne h2, addEdge_ne h1] at hp' ⊢
      refine hs p (mem_edges.2 ⟨Finset.sym2_mono ?_ hp'.1, hp'.2.1, hp'.2.2⟩)
      exact (erase_subset _ _).trans (erase_subset _ _)

/-- `w(t, u)` for `t ≠ u, v`. -/
theorem w_tu {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) :
    w s(t, u) = if t = a₁ ∨ t = a₂ then 1 else 0 := by
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [Sym2.eq_swap]; exact H.wua₁
    · rw [Sym2.eq_swap]; exact H.wua₂
  · push_neg at h
    refine w_eq_zero_of_not_nbr ht htu ?_
    rw [H.nu]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨htv, h.1, h.2⟩

theorem w_tv {t : V} (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) :
    w s(t, v) = if t = b₁ ∨ t = b₂ then 1 else 0 := by
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [Sym2.eq_swap]; exact H.wvb₁
    · rw [Sym2.eq_swap]; exact H.wvb₂
  · push_neg at h
    refine w_eq_zero_of_not_nbr ht htv ?_
    rw [H.nv]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨htu, h.1, h.2⟩

/-- **`G₁` is cubic.** -/
theorem w1_cubic (hG : IsCubicMG w S) (hs : IsSimpleMG w S) :
    IsCubicMG (d2W₁ w a₁ a₂ b₁ b₂) ((S.erase u).erase v) := by
  obtain ⟨huv, hua₁, hua₂, hub₁, hub₂, hva₁, hva₂, hvb₁, hvb₂, ha₁a₂, ha₁b₁, ha₁b₂, ha₂b₁,
    ha₂b₂, hb₁b₂⟩ := H.dist
  refine ⟨fun t ht => ?_, fun p hp => by rw [H.w1_simple hs p hp]; norm_num⟩
  obtain ⟨htv, ht'⟩ := mem_erase.1 ht
  obtain ⟨htu, htS⟩ := mem_erase.1 ht'
  have ma₁ := H.mem_S'' H.mem_a₁ (Ne.symm hua₁) (Ne.symm hva₁)
  have ma₂ := H.mem_S'' H.mem_a₂ (Ne.symm hua₂) (Ne.symm hva₂)
  have mb₁ := H.mem_S'' H.mem_b₁ (Ne.symm hub₁) (Ne.symm hvb₁)
  have mb₂ := H.mem_S'' H.mem_b₂ (Ne.symm hub₂) (Ne.symm hvb₂)
  have e1 := deg_erase (w := w) (S := S) H.hu (Ne.symm htu)
  have e2 := deg_erase (w := w) (S := S.erase u) (mem_erase.2 ⟨Ne.symm huv, H.hv⟩) (Ne.symm htv)
  have e4 := deg_addEdge (w := w) (S := (S.erase u).erase v) (v := t) ha₁b₁ ma₁ mb₁
  have e3 := deg_addEdge (w := addEdge w a₁ b₁) (S := (S.erase u).erase v) (v := t) ha₂b₂ ma₂ mb₂
  rw [d2W₁, e3, e4]
  have h3 := hG.1 t htS
  rw [H.w_tu htS htu htv] at e1
  rw [H.w_tv htS htu htv] at e2
  by_cases h1 : t = a₁
  · subst h1; split_ifs at e1 e2 <;> simp_all
  by_cases h2 : t = a₂
  · subst h2; split_ifs at e1 e2 <;> simp_all
  by_cases h3' : t = b₁
  · subst h3'; split_ifs at e1 e2 <;> simp_all
  by_cases h4 : t = b₂
  · subst h4; split_ifs at e1 e2 <;> simp_all
  split_ifs at e1 e2 <;> simp_all

theorem w2_simple (hs : IsSimpleMG w S) :
    IsSimpleMG (d2W₂ w a₁ a₂ b₁ b₂) ((S.erase u).erase v) :=
  H.swapB.w1_simple hs

theorem w2_cubic (hG : IsCubicMG w S) (hs : IsSimpleMG w S) :
    IsCubicMG (d2W₂ w a₁ a₂ b₁ b₂) ((S.erase u).erase v) :=
  H.swapB.w1_cubic hG hs

end D2Hyp

/-! ### Contracting a triangle of a simple cubic graph -/

/-- **`G/T` is simple cubic on `n − 2` vertices** when `G` is simple cubic and the triangle's outer
neighbours are distinct (`TriHyp`). -/
theorem TriHyp.contract_simple {a b c a₁ b₁ c₁ : V} (H : TriHyp w S a b c a₁ b₁ c₁)
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) :
    IsCubicMG (triW w a b₁ c₁) ((S.erase b).erase c) ∧
      IsSimpleMG (triW w a b₁ c₁) ((S.erase b).erase c) ∧
      ((S.erase b).erase c).card + 2 = S.card := by
  have hcub := H.triW_cubic hG
  have hN := H.bigN_le
  have hbc : b ≠ c := H.dist.2.2.2.2.2.1
  have hcard : ((S.erase b).erase c).card + 2 = S.card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hbc, H.hc⟩), card_erase_of_mem H.hb]
    have : 2 ≤ S.card := by
      have := card_le_card (show ({b, c} : Finset V) ⊆ S by
        intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [H.hb, H.hc])
      rwa [card_pair hbc] at this
    omega
  rw [bigN_of_simple hs] at hN
  exact ⟨hcub, isSimpleMG_of_bigN hcub (by unfold bigN at hN ⊢; omega), hcard⟩

/-! ### E4 -/

/-- Edges of `w` survive adding an edge. -/
theorem addEdge_ne_zero_of {x y : V} {p : Sym2 V} (h : w p ≠ 0) : addEdge w x y p ≠ 0 := by
  unfold addEdge; split_ifs <;> omega

theorem addEdge_self_ne_zero (x y : V) : addEdge w x y s(x, y) ≠ 0 := by
  rw [addEdge_self]; omega

theorem mem_nbrs_of_w {w' : Sym2 V → ℕ} {S' : Finset V} {x t : V} (ht : t ∈ S') (hne : t ≠ x)
    (hw : w' s(x, t) ≠ 0) : t ∈ nbrs w' S' x := mem_nbrs.2 ⟨hne, ht, hw⟩

/-- If `q ∼ p` then `p` is one of the three neighbours of `q`. -/
theorem not_adj_of_nbrs3 {p q r₁ r₂ r₃ : V} (hp : p ∈ T) (hn : nbrs w T q = {r₁, r₂, r₃})
    (h : q ∈ nbrs w T p) (h1 : p ≠ r₁) (h2 : p ≠ r₂) (h3 : p ≠ r₃) : False := by
  have := mem_nbrs_symm hp h
  rw [hn] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl <;> contradiction

/-- **E4: a pentagon with adjacent ports** (`proof.md` E4, first case). For a 5-cycle `a … e` with
ports `pa … pe` and `pa ∼ pc`, Lemma D2 at `ab` and a triangle contraction in each reduced graph
give `h(G) ≤ 2B`, where `B` bounds `h` of every simple cubic graph on `n − 4` vertices (in the
same ambient type). -/
theorem pent_adjacent (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hg : GirthGe 5 w T)
    {a b c d e pa pb pc pd pe : V} (P : Pent w T a b c d e pa pb pc pd pe) (hac : GAdj w T pa pc)
    {B : ℕ} (hB : ∀ (w' : Sym2 V → ℕ) (S' : Finset V), IsCubicMG w' S' → IsSimpleMG w' S' →
      S'.card + 4 = T.card → hcTot w' S' ≤ B) :
    hcTot w T ≤ 2 * B := by
  have hnd := P.nd
  nodup_split hnd
  obtain ⟨⟨nab, nac, nad, nae, napa, napb, napc, napd, nape⟩,
    ⟨nbc, nbd, nbe, nbpa, nbpb, nbpc, nbpd, nbpe⟩, ⟨ncd, nce, ncpa, ncpb, ncpc, ncpd, ncpe⟩,
    ⟨nde, ndpa, ndpb, ndpc, ndpd, ndpe⟩, ⟨nepa, nepb, nepc, nepd, nepe⟩, ⟨papb, papc, papd, pape⟩,
    ⟨pbpc, pbpd, pbpe⟩, ⟨pcpd, pcpe⟩, pdpe⟩ := hnd
  have mpa := P.pa_mem
  have mpb := P.pb_mem
  have mpc := P.pc_mem
  have mpd := P.pd_mem
  have mpe := P.pe_mem
  have h3 : ∀ x ∈ T, (nbrs w T x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  have nb_a : ∀ {x}, x ∈ ({b, e, pa} : Finset V) → x ∈ nbrs w T a := fun h => by rw [P.na]; exact h
  have nb_b : ∀ {x}, x ∈ ({a, c, pb} : Finset V) → x ∈ nbrs w T b := fun h => by rw [P.nb]; exact h
  have nb_c : ∀ {x}, x ∈ ({b, d, pc} : Finset V) → x ∈ nbrs w T c := fun h => by rw [P.nc]; exact h
  have nb_d : ∀ {x}, x ∈ ({c, e, pd} : Finset V) → x ∈ nbrs w T d := fun h => by rw [P.nd']; exact h
  have nb_e : ∀ {x}, x ∈ ({a, d, pe} : Finset V) → x ∈ nbrs w T e := fun h => by rw [P.ne']; exact h
  -- Lemma D2 at the edge `ab`
  have hD : D2Hyp w T a b e pa c pb := by
    refine ⟨P.ha, P.hb, P.na, P.nb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine nodup_of_getD a fun i j hij hj => ?_
      simp only [List.length_cons, List.length_nil] at hj
      interval_cases j <;> interval_cases i <;>
        simp only [List.getD_cons_succ, List.getD_cons_zero] <;>
        first | assumption | exact Ne.symm ‹_›
    · rw [Sym2.eq_swap]
      exact w_eq_zero_of_not_nbr P.hc nce (by rw [P.ne']; simp [Ne.symm nac, ncd, ncpe])
    · rw [Sym2.eq_swap]
      exact w_eq_zero_of_not_nbr mpb (Ne.symm nepb) (by rw [P.ne']; simp [Ne.symm napb, Ne.symm ndpb, pbpe])
    · exact w_eq_zero_of_not_nbr mpa (Ne.symm ncpa) (by rw [P.nc]; simp [Ne.symm nbpa, Ne.symm ndpa, papc])
    · exact w_eq_zero_of_not_gadj mpa mpb papb P.q₁
    · exact w_eq_one_of_nbrs hs P.ha (nb_a (by simp))
    · exact w_eq_one_of_nbrs hs P.ha (nb_a (by simp))
    · exact w_eq_one_of_nbrs hs P.ha (nb_a (by simp))
    · exact w_eq_one_of_nbrs hs P.hb (nb_b (by simp))
    · exact w_eq_one_of_nbrs hs P.hb (nb_b (by simp))
  have hle := hD.hcTot_le
  have hG₁ := hD.w1_cubic hG hs
  have hs₁ := hD.w1_simple hs
  have hG₂ := hD.w2_cubic hG hs
  have hs₂ := hD.w2_simple hs
  have hcS := hD.card_S'
  have mS : ∀ {x}, x ∈ T → x ≠ a → x ≠ b → x ∈ (T.erase a).erase b :=
    fun hx h1 h2 => mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hx⟩⟩
  have Sc := mS P.hc (Ne.symm nac) (Ne.symm nbc)
  have Sd := mS P.hd (Ne.symm nad) (Ne.symm nbd)
  have Se := mS P.he (Ne.symm nae) (Ne.symm nbe)
  have Spa := mS mpa (Ne.symm napa) (Ne.symm nbpa)
  have Spc := mS mpc (Ne.symm napc) (Ne.symm nbpc)
  have Spd := mS mpd (Ne.symm napd) (Ne.symm nbpd)
  have Spe := mS mpe (Ne.symm nape) (Ne.symm nbpe)
  have wcd : w s(c, d) ≠ 0 := w_ne_zero_of_nbrs (nb_c (by simp))
  have wcpc : w s(c, pc) ≠ 0 := w_ne_zero_of_nbrs (nb_c (by simp))
  have wde : w s(d, e) ≠ 0 := w_ne_zero_of_nbrs (nb_d (by simp))
  have wdpd : w s(d, pd) ≠ 0 := w_ne_zero_of_nbrs (nb_d (by simp))
  have wepe : w s(e, pe) ≠ 0 := w_ne_zero_of_nbrs (nb_e (by simp))
  -- `G₁`: the triangle `c d e`
  have T₁ : TriHyp (d2W₁ w e pa c pb) ((T.erase a).erase b) c d e pc pd pe := by
    have k₁ : ∀ {p : Sym2 V}, w p ≠ 0 → d2W₁ w e pa c pb p ≠ 0 :=
      fun h => addEdge_ne_zero_of (addEdge_ne_zero_of h)
    have kce : d2W₁ w e pa c pb s(c, e) ≠ 0 := by
      rw [Sym2.eq_swap]; exact addEdge_ne_zero_of (addEdge_self_ne_zero e c)
    have N : ∀ {x y : V}, x ∈ (T.erase a).erase b → y ∈ (T.erase a).erase b → x ≠ y →
        d2W₁ w e pa c pb s(x, y) ≠ 0 → y ∈ nbrs (d2W₁ w e pa c pb) ((T.erase a).erase b) x :=
      fun _ hy hxy hw => mem_nbrs_of_w hy (Ne.symm hxy) hw
    have h3' : ∀ x ∈ (T.erase a).erase b, (nbrs (d2W₁ w e pa c pb) ((T.erase a).erase b) x).card = 3 :=
      fun x hx => card_nbrs_of_simple hG₁ hs₁ hx
    have na := nbrs_eq_of_three (h3' c Sc) (N Sc Sd ncd (k₁ wcd)) (N Sc Se nce kce)
      (N Sc Spc ncpc (k₁ wcpc)) nde ndpc nepc
    have nb := nbrs_eq_of_three (h3' d Sd) (N Sd Sc (Ne.symm ncd) (by rw [Sym2.eq_swap]; exact k₁ wcd))
      (N Sd Se nde (k₁ wde)) (N Sd Spd ndpd (k₁ wdpd)) nce ncpd nepd
    have nc := nbrs_eq_of_three (h3' e Se) (N Se Sc (Ne.symm nce) (by rw [Sym2.eq_swap]; exact kce))
      (N Se Sd (Ne.symm nde) (by rw [Sym2.eq_swap]; exact k₁ wde)) (N Se Spe nepe (k₁ wepe)) ncd ncpe
      ndpe
    have u : ∀ {x y : V}, x ∈ (T.erase a).erase b → y ∈ nbrs (d2W₁ w e pa c pb) ((T.erase a).erase b) x →
        d2W₁ w e pa c pb s(x, y) = 1 := fun hx hy => w_eq_one_of_nbrs hs₁ hx hy
    refine ⟨Sc, Sd, Se, Spc, Spd, Spe, ?_, na, nb, nc, u Sc (by rw [na]; simp),
      u Sd (by rw [nb]; simp), u Sc (by rw [na]; simp), u Sc (by rw [na]; simp),
      u Sd (by rw [nb]; simp), u Se (by rw [nc]; simp)⟩
    refine nodup_of_getD c fun i j hij hj => ?_
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> interval_cases i <;>
      simp only [List.getD_cons_succ, List.getD_cons_zero] <;>
      first | assumption | exact Ne.symm ‹_›
  -- `G₂`: the triangle `c pa pc`
  obtain ⟨xa, hxa, hxaa, hxapc, npa⟩ := exists_third (h3 pa mpa)
    (mem_nbrs_symm P.ha (nb_a (by simp))) (mem_nbrs_of_gadj hac) napc
  obtain ⟨y, hy, hyc, hypa, npc⟩ := exists_third (h3 pc mpc)
    (mem_nbrs_symm P.hc (nb_c (by simp))) (mem_nbrs_of_gadj hac.symm) ncpa
  have mxa := mem_S_of_nbrs hxa
  have my := mem_S_of_nbrs hy
  have xapa : xa ≠ pa := ne_of_nbrs hxa
  have ypc : y ≠ pc := ne_of_nbrs hy
  have xab : xa ≠ b := by
    rintro rfl; exact not_adj_of_nbrs3 mpa P.nb hxa (Ne.symm napa) (Ne.symm ncpa) papb
  have xac : xa ≠ c := by
    rintro rfl; exact not_adj_of_nbrs3 mpa P.nc hxa (Ne.symm nbpa) (Ne.symm ndpa) papc
  have xad : xa ≠ d := by
    rintro rfl; exact not_adj_of_nbrs3 mpa P.nd' hxa (Ne.symm ncpa) (Ne.symm nepa) papd
  have ya : y ≠ a := by
    rintro rfl; exact not_adj_of_nbrs3 mpc P.na hy (Ne.symm nbpc) (Ne.symm nepc) (Ne.symm papc)
  have yb : y ≠ b := by
    rintro rfl; exact not_adj_of_nbrs3 mpc P.nb hy (Ne.symm napc) (Ne.symm ncpc) (Ne.symm pbpc)
  have yd : y ≠ d := by
    rintro rfl; exact not_adj_of_nbrs3 mpc P.nd' hy (Ne.symm ncpc) (Ne.symm nepc) pcpd
  have xay : xa ≠ y := by
    rintro rfl
    exact hg.no3 (by norm_num) hac (gadj_of_mem_nbrs mpc hy) (gadj_of_mem_nbrs mpa hxa).symm
  have Sxa := mS mxa hxaa xab
  have Sy := mS my ya yb
  have T₂ : TriHyp (d2W₂ w e pa c pb) ((T.erase a).erase b) c pa pc d xa y := by
    have k₂ : ∀ {p : Sym2 V}, w p ≠ 0 → d2W₂ w e pa c pb p ≠ 0 :=
      fun h => addEdge_ne_zero_of (addEdge_ne_zero_of h)
    have kcpa : d2W₂ w e pa c pb s(c, pa) ≠ 0 := by
      rw [Sym2.eq_swap]; exact addEdge_self_ne_zero pa c
    have N : ∀ {x y : V}, x ∈ (T.erase a).erase b → y ∈ (T.erase a).erase b → x ≠ y →
        d2W₂ w e pa c pb s(x, y) ≠ 0 → y ∈ nbrs (d2W₂ w e pa c pb) ((T.erase a).erase b) x :=
      fun _ hy hxy hw => mem_nbrs_of_w hy (Ne.symm hxy) hw
    have h3' : ∀ x ∈ (T.erase a).erase b, (nbrs (d2W₂ w e pa c pb) ((T.erase a).erase b) x).card = 3 :=
      fun x hx => card_nbrs_of_simple hG₂ hs₂ hx
    have wpapc : w s(pa, pc) ≠ 0 := hac.2.2.2
    have wpaxa : w s(pa, xa) ≠ 0 := w_ne_zero_of_nbrs hxa
    have wpcy : w s(pc, y) ≠ 0 := w_ne_zero_of_nbrs hy
    have na := nbrs_eq_of_three (h3' c Sc) (N Sc Spa ncpa kcpa) (N Sc Spc ncpc (k₂ wcpc))
      (N Sc Sd ncd (k₂ wcd)) papc (Ne.symm ndpa) (Ne.symm ndpc)
    have nb := nbrs_eq_of_three (h3' pa Spa) (N Spa Sc (Ne.symm ncpa) (by rw [Sym2.eq_swap]; exact kcpa))
      (N Spa Spc papc (k₂ wpapc)) (N Spa Sxa (Ne.symm xapa) (k₂ wpaxa)) ncpc (Ne.symm xac)
      (Ne.symm hxapc)
    have nc := nbrs_eq_of_three (h3' pc Spc) (N Spc Sc (Ne.symm ncpc) (by rw [Sym2.eq_swap]; exact k₂ wcpc))
      (N Spc Spa (Ne.symm papc) (by rw [Sym2.eq_swap]; exact k₂ wpapc)) (N Spc Sy (Ne.symm ypc) (k₂ wpcy))
      ncpa (Ne.symm hyc) (Ne.symm hypa)
    have u : ∀ {x z : V}, x ∈ (T.erase a).erase b → z ∈ nbrs (d2W₂ w e pa c pb) ((T.erase a).erase b) x →
        d2W₂ w e pa c pb s(x, z) = 1 := fun hx hz => w_eq_one_of_nbrs hs₂ hx hz
    refine ⟨Sc, Spa, Spc, Sd, Sxa, Sy, ?_, na, nb, nc, u Sc (by rw [na]; simp),
      u Spa (by rw [nb]; simp), u Sc (by rw [na]; simp), u Sc (by rw [na]; simp),
      u Spa (by rw [nb]; simp), u Spc (by rw [nc]; simp)⟩
    refine nodup_of_getD c fun i j hij hj => ?_
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> interval_cases i <;>
      simp only [List.getD_cons_succ, List.getD_cons_zero] <;>
      first | assumption | exact Ne.symm ‹_›
  -- contract both triangles
  obtain ⟨hC₁, hS₁, hn₁⟩ := T₁.contract_simple hG₁ hs₁
  obtain ⟨hC₂, hS₂, hn₂⟩ := T₂.contract_simple hG₂ hs₂
  have b₁ := hB _ _ hC₁ hS₁ (by omega)
  have b₂ := hB _ _ hC₂ hS₂ (by omega)
  rw [T₁.hcTot_eq] at hle
  rw [T₂.hcTot_eq] at hle
  omega

/-- **E4 with the bound of Theorem E**: if every simple cubic graph on `n − 4` vertices has
`h ≤ 2^⌊(n−4)/3⌋` and `n ≡ 2 (mod 3)`, then `h(G) ≤ 2^⌊n/3⌋`. -/
theorem pent_adjacent_F (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hg : GirthGe 5 w T)
    {a b c d e pa pb pc pd pe : V} (P : Pent w T a b c d e pa pb pc pd pe) (hac : GAdj w T pa pc)
    (hn : T.card % 3 = 2) (hn5 : 5 ≤ T.card)
    (hB : ∀ (w' : Sym2 V → ℕ) (S' : Finset V), IsCubicMG w' S' → IsSimpleMG w' S' →
      S'.card + 4 = T.card → hcTot w' S' ≤ 2 ^ ((T.card - 4) / 3)) :
    hcTot w T ≤ 2 ^ (T.card / 3) := by
  refine (pent_adjacent hG hs hg P hac hB).trans (le_of_eq ?_)
  have : T.card / 3 = (T.card - 4) / 3 + 1 := by omega
  rw [this, pow_succ]
  ring

end Eppstein
