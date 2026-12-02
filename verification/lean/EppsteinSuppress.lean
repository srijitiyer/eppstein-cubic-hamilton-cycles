import EppsteinGraph

/-!
# Suppressing a vertex with two neighbours (first exact reduction)

Let `u` be a vertex of `(w, S)` with exactly two neighbours `a ≠ b`, and suppose `a ≁ b`. Every
Hamilton cycle passes `a u b` (`IsHC.forced`). Replacing that path by a new edge `ab` is a bijection
between the Hamilton cycles of `(w, S)` and the Hamilton cycles of `(addEdge w a b, S.erase u)`
through `ab` (`IsHC.supp`, `IsHC.unsupp`, `supp_unsupp`, `unsupp_supp`). Counting with
multiplicities (`hcTot_suppress`, `hcW_suppress`):

* `h(G) = w(ua) · w(ub) · h(G', ab)`;
* `h(G, e) = w(ua) · w(ub) · #{C' ∋ ab, e}` for an edge `e` away from `u`, hence
  `h(G, e) ≤ w(ua) · w(ub) · h(G', e)`.

The digon reduction of Step 1 (`proof.md` Part B) is two suppressions: if `uv` is a digon with
outer neighbours `x` of `u` and `y` of `v`, suppressing `u` gives the edge `xv`, and then
suppressing `v` gives `xy`; the factor is `w(uv) = 2`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Neighbours and forced edges -/

/-- The neighbours of `u` in `(w, S)`. -/
def nbrs (w : Sym2 V → ℕ) (S : Finset V) (u : V) : Finset V :=
  (S.erase u).filter fun t => w s(u, t) ≠ 0

theorem mem_nbrs {w : Sym2 V → ℕ} {S : Finset V} {u t : V} :
    t ∈ nbrs w S u ↔ t ≠ u ∧ t ∈ S ∧ w s(u, t) ≠ 0 := by
  simp [nbrs, and_assoc]

/-- The `C`-neighbours of `v` in `S`. -/
abbrev cnbr (C : Finset (Sym2 V)) (S : Finset V) (v : V) : Finset V :=
  S.filter fun t => s(v, t) ∈ C

variable {w : Sym2 V → ℕ} {S : Finset V} {C : Finset (Sym2 V)}

/-- A `C`-neighbour is a neighbour. -/
theorem IsHC.mem_nbrs_of_mem {u t : V} (h : IsHC w S C) (ht : s(u, t) ∈ C) :
    t ∈ nbrs w S u := by
  obtain ⟨_, htS, hw, hne⟩ := mk_mem_edges.1 (h.1 ht)
  exact mem_nbrs.2 ⟨Ne.symm hne, htS, hw⟩

/-- **Forced edges.** A vertex with exactly two neighbours uses both of its edges. -/
theorem IsHC.forced {u a b : V} (h : IsHC w S C) (hu : u ∈ S) (hnb : nbrs w S u = {a, b}) :
    s(u, a) ∈ C ∧ s(u, b) ∈ C := by
  have hsub : cnbr C S u ⊆ {a, b} := by
    intro t ht
    rw [mem_filter] at ht
    rw [← hnb]
    exact h.mem_nbrs_of_mem ht.2
  have hle : ({a, b} : Finset V).card ≤ (cnbr C S u).card := by
    rw [h.2.2.1 u hu]
    exact card_le_two
  have heq := eq_of_subset_of_card_le hsub hle
  have ha : a ∈ cnbr C S u := by rw [heq]; exact mem_insert_self a {b}
  have hb : b ∈ cnbr C S u := by rw [heq]; exact mem_insert_of_mem (mem_singleton_self b)
  exact ⟨(mem_filter.1 ha).2, (mem_filter.1 hb).2⟩

/-! ### Two facts about unordered pairs -/

theorem sym2_ne {v t x y : V} (h1 : v ≠ x) (h2 : v ≠ y) : s(v, t) ≠ s(x, y) := by
  intro e
  have hv : v ∈ s(x, y) := e ▸ Sym2.mem_mk_left v t
  rcases Sym2.mem_iff.1 hv with h | h
  · exact h1 h
  · exact h2 h

theorem sym2_eq_swap_iff {v t x : V} : s(v, t) = s(x, v) ↔ t = x := by
  rw [show s(x, v) = s(v, x) from Sym2.eq_swap]
  exact Sym2.congr_right

/-! ### The hypotheses and the two maps -/

/-- `u ∈ S` has exactly the two neighbours `a ≠ b`, and `ab` is not an edge. -/
structure SuppHyp (w : Sym2 V → ℕ) (S : Finset V) (u a b : V) : Prop where
  hu : u ∈ S
  hnb : nbrs w S u = {a, b}
  hab : a ≠ b
  hw0 : w s(a, b) = 0

/-- Replace the path `a u b` by the edge `ab`. -/
def supp (C : Finset (Sym2 V)) (u a b : V) : Finset (Sym2 V) :=
  insert s(a, b) ((C.erase s(u, a)).erase s(u, b))

/-- Replace the edge `ab` by the path `a u b`. -/
def unsupp (C : Finset (Sym2 V)) (u a b : V) : Finset (Sym2 V) :=
  insert s(u, a) (insert s(u, b) (C.erase s(a, b)))

theorem mem_supp {C : Finset (Sym2 V)} {u a b : V} {p : Sym2 V} :
    p ∈ supp C u a b ↔ p = s(a, b) ∨ (p ≠ s(u, b) ∧ p ≠ s(u, a) ∧ p ∈ C) := by
  simp [supp]

theorem mem_unsupp {C : Finset (Sym2 V)} {u a b : V} {p : Sym2 V} :
    p ∈ unsupp C u a b ↔ p = s(u, a) ∨ p = s(u, b) ∨ (p ≠ s(a, b) ∧ p ∈ C) := by
  simp [unsupp]

namespace SuppHyp

variable {u a b : V} (H : SuppHyp w S u a b)
include H

theorem mem_a : a ≠ u ∧ a ∈ S ∧ w s(u, a) ≠ 0 :=
  mem_nbrs.1 (by rw [H.hnb]; exact mem_insert_self a {b})

theorem mem_b : b ≠ u ∧ b ∈ S ∧ w s(u, b) ≠ 0 :=
  mem_nbrs.1 (by rw [H.hnb]; exact mem_insert_of_mem (mem_singleton_self b))

/-- A `C`-neighbour of `u` is `a` or `b`. -/
theorem cnbr_u (h : IsHC w S C) {t : V} (ht : s(u, t) ∈ C) : t = a ∨ t = b := by
  have := h.mem_nbrs_of_mem ht
  rw [H.hnb, mem_insert, mem_singleton] at this
  exact this

theorem ab_not_mem (h : IsHC w S C) : s(a, b) ∉ C := fun hab =>
  (mk_mem_edges.1 (h.1 hab)).2.2.1 H.hw0

theorem addEdge_ab : addEdge w a b s(a, b) = 1 := by
  simp [addEdge, H.hw0]

theorem addEdge_of_ne {p : Sym2 V} (hp : p ≠ s(a, b)) : addEdge w a b p = w p := by
  simp [addEdge, hp]

/-! #### Forward: a Hamilton cycle of `(w, S)` gives one of `(w + ab, S - u)` through `ab` -/

theorem cnbr_supp_a (_h : IsHC w S C) :
    cnbr (supp C u a b) (S.erase u) a = insert b ((cnbr C S a).erase u) := by
  obtain ⟨hau, haS, _⟩ := H.mem_a
  obtain ⟨hbu, hbS, _⟩ := H.mem_b
  ext t
  simp only [mem_filter, mem_erase, mem_insert, mem_supp]
  constructor
  · rintro ⟨⟨htu, htS⟩, e | ⟨-, -, hC⟩⟩
    · exact Or.inl (Sym2.congr_right.1 e)
    · exact Or.inr ⟨htu, htS, hC⟩
  · rintro (rfl | ⟨htu, htS, hC⟩)
    · exact ⟨⟨hbu, hbS⟩, Or.inl rfl⟩
    · exact ⟨⟨htu, htS⟩, Or.inr ⟨sym2_ne hau H.hab, fun e => htu (sym2_eq_swap_iff.1 e), hC⟩⟩

theorem cnbr_supp_b (_h : IsHC w S C) :
    cnbr (supp C u a b) (S.erase u) b = insert a ((cnbr C S b).erase u) := by
  obtain ⟨hau, haS, _⟩ := H.mem_a
  obtain ⟨hbu, hbS, _⟩ := H.mem_b
  ext t
  simp only [mem_filter, mem_erase, mem_insert, mem_supp]
  constructor
  · rintro ⟨⟨htu, htS⟩, e | ⟨-, -, hC⟩⟩
    · exact Or.inl (sym2_eq_swap_iff.1 e)
    · exact Or.inr ⟨htu, htS, hC⟩
  · rintro (rfl | ⟨htu, htS, hC⟩)
    · exact ⟨⟨hau, haS⟩, Or.inl Sym2.eq_swap⟩
    · exact ⟨⟨htu, htS⟩, Or.inr ⟨fun e => htu (sym2_eq_swap_iff.1 e),
        sym2_ne hbu (Ne.symm H.hab), hC⟩⟩

theorem cnbr_supp_other (h : IsHC w S C) {v : V} (hvu : v ≠ u) (hva : v ≠ a) (hvb : v ≠ b) :
    cnbr (supp C u a b) (S.erase u) v = cnbr C S v := by
  ext t
  simp only [mem_filter, mem_erase, mem_supp]
  constructor
  · rintro ⟨⟨-, htS⟩, e | ⟨-, -, hC⟩⟩
    · exact absurd e (sym2_ne hva hvb)
    · exact ⟨htS, hC⟩
  · rintro ⟨htS, hC⟩
    have htu : t ≠ u := by
      rintro rfl
      rcases H.cnbr_u h (by rw [Sym2.eq_swap]; exact hC) with rfl | rfl
      · exact hva rfl
      · exact hvb rfl
    exact ⟨⟨htu, htS⟩, Or.inr ⟨sym2_ne hvu hvb, sym2_ne hvu hva, hC⟩⟩

/-- **Forward map.** -/
theorem isHC_supp (h : IsHC w S C) : IsHC (addEdge w a b) (S.erase u) (supp C u a b) := by
  obtain ⟨hau, haS, _⟩ := H.mem_a
  obtain ⟨hbu, hbS, _⟩ := H.mem_b
  obtain ⟨hua, hub⟩ := h.forced H.hu H.hnb
  refine ⟨?_, ⟨a, mem_erase.2 ⟨hau, haS⟩⟩, ?_, ?_⟩
  · -- edges
    intro p hp
    rcases mem_supp.1 hp with rfl | ⟨hpb, hpa, hpC⟩
    · rw [mk_mem_edges]
      exact ⟨mem_erase.2 ⟨hau, haS⟩, mem_erase.2 ⟨hbu, hbS⟩, by rw [H.addEdge_ab]; norm_num,
        H.hab⟩
    · induction p using Sym2.ind with
      | h c d =>
        obtain ⟨hc, hd, hwcd, hcd⟩ := mk_mem_edges.1 (h.1 hpC)
        have hcu : c ≠ u := by
          rintro rfl
          rcases H.cnbr_u h hpC with rfl | rfl
          · exact hpa rfl
          · exact hpb rfl
        have hdu : d ≠ u := by
          rintro rfl
          rcases H.cnbr_u h (by rw [Sym2.eq_swap]; exact hpC) with rfl | rfl
          · exact hpa Sym2.eq_swap
          · exact hpb Sym2.eq_swap
        rw [mk_mem_edges]
        refine ⟨mem_erase.2 ⟨hcu, hc⟩, mem_erase.2 ⟨hdu, hd⟩, ?_, hcd⟩
        simp only [addEdge]
        split_ifs <;> omega
  · -- degrees
    intro v hv
    show (cnbr (supp C u a b) (S.erase u) v).card = 2
    obtain ⟨hvu, hvS⟩ := mem_erase.1 hv
    have hdeg : ∀ x ∈ S, (cnbr C S x).card = 2 := h.2.2.1
    have hua' : u ∈ cnbr C S a := mem_filter.2 ⟨H.hu, by rw [Sym2.eq_swap]; exact hua⟩
    have hub' : u ∈ cnbr C S b := mem_filter.2 ⟨H.hu, by rw [Sym2.eq_swap]; exact hub⟩
    by_cases hva : v = a
    · rw [hva, H.cnbr_supp_a h, card_insert_of_not_mem, card_erase_of_mem hua', hdeg a haS]
      intro hb
      exact H.ab_not_mem h (mem_filter.1 (mem_of_mem_erase hb)).2
    by_cases hvb : v = b
    · rw [hvb, H.cnbr_supp_b h, card_insert_of_not_mem, card_erase_of_mem hub', hdeg b hbS]
      intro ha
      exact H.ab_not_mem h (by rw [Sym2.eq_swap]; exact (mem_filter.1 (mem_of_mem_erase ha)).2)
    · rw [H.cnbr_supp_other h hvu hva hvb]
      exact hdeg v hvS
  · -- connectivity
    intro x hx y hy
    obtain ⟨hxu, hxS⟩ := mem_erase.1 hx
    obtain ⟨hyu, hyS⟩ := mem_erase.1 hy
    have hr := rtg_contract (r := fun c d => s(c, d) ∈ C) (R := (· = u)) (x := a) (y := b)
      (fun c d hcd hc hd => by
        subst hd
        exact H.cnbr_u h (by rw [Sym2.eq_swap]; exact hcd))
      (fun c d hcd hc hd => by
        subst hc
        exact H.cnbr_u h hcd)
      hxu hyu (h.2.2.2 x hxS y hyS)
    refine hr.mono fun c d hcd => ?_
    rcases hcd with ⟨hC, hcu, hdu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine mem_supp.2 (Or.inr ⟨?_, ?_, hC⟩)
      · intro e
        rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact hcu rfl
        · exact hdu rfl
      · intro e
        rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact hcu rfl
        · exact hdu rfl
    · exact mem_supp.2 (Or.inl rfl)
    · exact mem_supp.2 (Or.inl Sym2.eq_swap)

/-! #### Backward: a Hamilton cycle of `(w + ab, S - u)` through `ab` gives one of `(w, S)` -/

variable {C' : Finset (Sym2 V)}

theorem u_not_mem' (h : IsHC (addEdge w a b) (S.erase u) C') {t : V} : s(u, t) ∉ C' := by
  intro ht
  exact (mem_erase.1 (mk_mem_edges.1 (h.1 ht)).1).1 rfl

theorem cnbr_unsupp_u (h : IsHC (addEdge w a b) (S.erase u) C') :
    cnbr (unsupp C' u a b) S u = {a, b} := by
  obtain ⟨_, haS, _⟩ := H.mem_a
  obtain ⟨_, hbS, _⟩ := H.mem_b
  ext t
  simp only [mem_filter, mem_unsupp, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, e | e | ⟨-, hC⟩⟩
    · exact Or.inl (Sym2.congr_right.1 e)
    · exact Or.inr (Sym2.congr_right.1 e)
    · exact absurd hC (H.u_not_mem' h)
  · rintro (rfl | rfl)
    · exact ⟨haS, Or.inl rfl⟩
    · exact ⟨hbS, Or.inr (Or.inl rfl)⟩

theorem cnbr_unsupp_a (h : IsHC (addEdge w a b) (S.erase u) C') :
    cnbr (unsupp C' u a b) S a = insert u ((cnbr C' (S.erase u) a).erase b) := by
  obtain ⟨hau, haS, _⟩ := H.mem_a
  ext t
  simp only [mem_filter, mem_unsupp, mem_insert, mem_erase]
  constructor
  · rintro ⟨htS, e | e | ⟨hne, hC⟩⟩
    · exact Or.inl (sym2_eq_swap_iff.1 e)
    · exact absurd e (sym2_ne hau H.hab)
    · by_cases htu : t = u
      · exact Or.inl htu
      · refine Or.inr ⟨fun htb => hne (by rw [htb]), ⟨htu, htS⟩, hC⟩
  · rintro (rfl | ⟨htb, ⟨htu, htS⟩, hC⟩)
    · exact ⟨H.hu, Or.inl Sym2.eq_swap⟩
    · exact ⟨htS, Or.inr (Or.inr ⟨fun e => htb (Sym2.congr_right.1 e), hC⟩)⟩

theorem cnbr_unsupp_b (h : IsHC (addEdge w a b) (S.erase u) C') :
    cnbr (unsupp C' u a b) S b = insert u ((cnbr C' (S.erase u) b).erase a) := by
  obtain ⟨hbu, hbS, _⟩ := H.mem_b
  ext t
  simp only [mem_filter, mem_unsupp, mem_insert, mem_erase]
  constructor
  · rintro ⟨htS, e | e | ⟨hne, hC⟩⟩
    · exact absurd e (sym2_ne hbu (Ne.symm H.hab))
    · exact Or.inl (sym2_eq_swap_iff.1 e)
    · by_cases htu : t = u
      · exact Or.inl htu
      · refine Or.inr ⟨fun hta => hne (by rw [hta]; exact Sym2.eq_swap), ⟨htu, htS⟩, hC⟩
  · rintro (rfl | ⟨hta, ⟨htu, htS⟩, hC⟩)
    · exact ⟨H.hu, Or.inr (Or.inl Sym2.eq_swap)⟩
    · exact ⟨htS, Or.inr (Or.inr ⟨fun e => hta (sym2_eq_swap_iff.1 e), hC⟩)⟩

theorem cnbr_unsupp_other (h : IsHC (addEdge w a b) (S.erase u) C') {v : V} (hvu : v ≠ u)
    (hva : v ≠ a) (hvb : v ≠ b) :
    cnbr (unsupp C' u a b) S v = cnbr C' (S.erase u) v := by
  ext t
  simp only [mem_filter, mem_unsupp, mem_erase]
  constructor
  · rintro ⟨htS, e | e | ⟨-, hC⟩⟩
    · exact absurd e (sym2_ne hvu hva)
    · exact absurd e (sym2_ne hvu hvb)
    · refine ⟨⟨?_, htS⟩, hC⟩
      rintro rfl
      exact H.u_not_mem' h (by rw [Sym2.eq_swap]; exact hC)
  · rintro ⟨⟨-, htS⟩, hC⟩
    exact ⟨htS, Or.inr (Or.inr ⟨sym2_ne hva hvb, hC⟩)⟩

/-- **Backward map.** -/
theorem isHC_unsupp (h : IsHC (addEdge w a b) (S.erase u) C') (hab : s(a, b) ∈ C') :
    IsHC w S (unsupp C' u a b) := by
  obtain ⟨hau, haS, hwa⟩ := H.mem_a
  obtain ⟨hbu, hbS, hwb⟩ := H.mem_b
  refine ⟨?_, ⟨u, H.hu⟩, ?_, ?_⟩
  · -- edges
    intro p hp
    rcases mem_unsupp.1 hp with rfl | rfl | ⟨hpab, hpC⟩
    · exact mk_mem_edges.2 ⟨H.hu, haS, hwa, Ne.symm hau⟩
    · exact mk_mem_edges.2 ⟨H.hu, hbS, hwb, Ne.symm hbu⟩
    · have := mem_edges.1 (h.1 hpC)
      refine mem_edges.2 ⟨?_, ?_, this.2.2⟩
      · rw [Finset.mem_sym2_iff] at this ⊢
        exact fun x hx => mem_of_mem_erase (this.1 x hx)
      · rw [← H.addEdge_of_ne hpab]
        exact this.2.1
  · -- degrees
    intro v hv
    show (cnbr (unsupp C' u a b) S v).card = 2
    have hdeg : ∀ x ∈ S.erase u, (cnbr C' (S.erase u) x).card = 2 := h.2.2.1
    have hba' : b ∈ cnbr C' (S.erase u) a := mem_filter.2 ⟨mem_erase.2 ⟨hbu, hbS⟩, hab⟩
    have hab' : a ∈ cnbr C' (S.erase u) b :=
      mem_filter.2 ⟨mem_erase.2 ⟨hau, haS⟩, by rw [Sym2.eq_swap]; exact hab⟩
    by_cases hvu : v = u
    · rw [hvu, H.cnbr_unsupp_u h, card_pair H.hab]
    by_cases hva : v = a
    · rw [hva, H.cnbr_unsupp_a h, card_insert_of_not_mem, card_erase_of_mem hba',
        hdeg a (mem_erase.2 ⟨hau, haS⟩)]
      intro hu'
      exact (mem_erase.1 (mem_filter.1 (mem_of_mem_erase hu')).1).1 rfl
    by_cases hvb : v = b
    · rw [hvb, H.cnbr_unsupp_b h, card_insert_of_not_mem, card_erase_of_mem hab',
        hdeg b (mem_erase.2 ⟨hbu, hbS⟩)]
      intro hu'
      exact (mem_erase.1 (mem_filter.1 (mem_of_mem_erase hu')).1).1 rfl
    · rw [H.cnbr_unsupp_other h hvu hva hvb]
      exact hdeg v (mem_erase.2 ⟨hvu, hv⟩)
  · -- connectivity
    have hua : s(u, a) ∈ unsupp C' u a b := mem_unsupp.2 (Or.inl rfl)
    have hub : s(u, b) ∈ unsupp C' u a b := mem_unsupp.2 (Or.inr (Or.inl rfl))
    have hsymm : ∀ c d, s(c, d) ∈ unsupp C' u a b → s(d, c) ∈ unsupp C' u a b :=
      fun c d hcd => by rw [Sym2.eq_swap]; exact hcd
    have hpath : Relation.ReflTransGen (fun c d => s(c, d) ∈ unsupp C' u a b) a b :=
      (Relation.ReflTransGen.single (hsymm u a hua)).tail hub
    have hreach : ∀ x ∈ S, x ≠ u → ∀ y ∈ S, y ≠ u →
        Relation.ReflTransGen (fun c d => s(c, d) ∈ unsupp C' u a b) x y := by
      intro x hx hxu y hy hyu
      have hr := h.2.2.2 x (mem_erase.2 ⟨hxu, hx⟩) y (mem_erase.2 ⟨hyu, hy⟩)
      refine rtg_lift hpath hsymm (hr.mono fun c d hcd => ?_)
      by_cases e : s(c, d) = s(a, b)
      · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (mem_unsupp.2 (Or.inr (Or.inr ⟨e, hcd⟩)))
    have hua_r : Relation.ReflTransGen (fun c d => s(c, d) ∈ unsupp C' u a b) u a :=
      Relation.ReflTransGen.single hua
    have hau_r : Relation.ReflTransGen (fun c d => s(c, d) ∈ unsupp C' u a b) a u :=
      Relation.ReflTransGen.single (hsymm u a hua)
    intro x hx y hy
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · subst hxu; subst hyu; exact Relation.ReflTransGen.refl
    · subst hxu; exact hua_r.trans (hreach a haS hau y hy hyu)
    · subst hyu; exact (hreach x hx hxu a haS hau).trans hau_r
    · exact hreach x hx hxu y hy hyu

/-! #### The two maps are inverse -/

theorem unsupp_supp (h : IsHC w S C) : unsupp (supp C u a b) u a b = C := by
  obtain ⟨hua, hub⟩ := h.forced H.hu H.hnb
  have hab := H.ab_not_mem h
  ext p
  simp only [mem_unsupp, mem_supp]
  constructor
  · rintro (rfl | rfl | ⟨hp, h1 | ⟨-, -, h2⟩⟩)
    · exact hua
    · exact hub
    · exact absurd h1 hp
    · exact h2
  · intro hp
    by_cases e1 : p = s(u, a)
    · exact Or.inl e1
    by_cases e2 : p = s(u, b)
    · exact Or.inr (Or.inl e2)
    refine Or.inr (Or.inr ⟨fun e => hab (e ▸ hp), Or.inr ⟨e2, e1, hp⟩⟩)

theorem supp_unsupp (h : IsHC (addEdge w a b) (S.erase u) C') (hab : s(a, b) ∈ C') :
    supp (unsupp C' u a b) u a b = C' := by
  obtain ⟨hau, -, -⟩ := H.mem_a
  obtain ⟨hbu, -, -⟩ := H.mem_b
  ext p
  simp only [mem_unsupp, mem_supp]
  constructor
  · rintro (rfl | ⟨h1, h2, h3 | h3 | ⟨-, h4⟩⟩)
    · exact hab
    · exact absurd h3 h2
    · exact absurd h3 h1
    · exact h4
  · intro hp
    by_cases e : p = s(a, b)
    · exact Or.inl e
    refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨e, hp⟩)⟩
    · rintro rfl; exact H.u_not_mem' h hp
    · rintro rfl; exact H.u_not_mem' h hp

/-! #### Weights -/

/-- The weight of a Hamilton cycle is `w(ua) · w(ub)` times the weight of its image without `ab`. -/
theorem prod_supp (h : IsHC w S C) :
    ∏ p ∈ C, w p = w s(u, a) * w s(u, b) * ∏ p ∈ (supp C u a b).erase s(a, b), addEdge w a b p := by
  obtain ⟨hua, hub⟩ := h.forced H.hu H.hnb
  have hab := H.ab_not_mem h
  obtain ⟨hau, -, -⟩ := H.mem_a
  have hne : s(u, a) ≠ s(u, b) := fun e => H.hab (Sym2.congr_right.1 e)
  have herase : (supp C u a b).erase s(a, b) = (C.erase s(u, a)).erase s(u, b) := by
    rw [supp, erase_insert]
    intro hmem
    exact hab (mem_of_mem_erase (mem_of_mem_erase hmem))
  rw [herase, ← mul_prod_erase C w hua,
    ← mul_prod_erase (C.erase s(u, a)) w (mem_erase.2 ⟨Ne.symm hne, hub⟩), ← mul_assoc]
  congr 1
  refine prod_congr rfl fun p hp => (H.addEdge_of_ne ?_).symm
  rintro rfl
  exact hab (mem_of_mem_erase (mem_of_mem_erase hp))

/-! #### The counting identities -/

/-- **Suppression, total count**: `h(G) = w(ua) · w(ub) · h(G', ab)`. -/
theorem hcTot_suppress :
    hcTot w S = w s(u, a) * w s(u, b) * hcW (addEdge w a b) (S.erase u) s(a, b) := by
  rw [hcTot, hcW, mul_sum]
  refine sum_nbij' (fun C => supp C u a b) (fun C' => unsupp C' u a b) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    have h := mem_hcSet.1 hC
    exact mem_filter.2 ⟨mem_hcSet.2 (H.isHC_supp h), mem_supp.2 (Or.inl rfl)⟩
  · intro C' hC'
    obtain ⟨h1, h2⟩ := mem_filter.1 hC'
    exact mem_hcSet.2 (H.isHC_unsupp (mem_hcSet.1 h1) h2)
  · intro C hC
    exact H.unsupp_supp (mem_hcSet.1 hC)
  · intro C' hC'
    obtain ⟨h1, h2⟩ := mem_filter.1 hC'
    exact H.supp_unsupp (mem_hcSet.1 h1) h2
  · intro C hC
    exact H.prod_supp (mem_hcSet.1 hC)

/-- **Suppression, pinned at an edge away from `u`**: `h(G, e) = w(ua) · w(ub) · #{C' ∋ ab, e}`
(weighted), for `e ≠ ab` not containing `u`. -/
theorem hcW_suppress {e : Sym2 V} (heu : u ∉ e) (heab : e ≠ s(a, b)) :
    hcW w S e = w s(u, a) * w s(u, b) *
      ∑ C' ∈ (hcSet (addEdge w a b) (S.erase u)).filter (fun C' => s(a, b) ∈ C' ∧ e ∈ C'),
        ∏ p ∈ C'.erase e, addEdge w a b p := by
  rw [hcW, mul_sum]
  have hua_e : s(u, a) ≠ e := fun h => heu (h ▸ Sym2.mem_mk_left u a)
  have hub_e : s(u, b) ≠ e := fun h => heu (h ▸ Sym2.mem_mk_left u b)
  refine sum_nbij' (fun C => supp C u a b) (fun C' => unsupp C' u a b) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.1 hC
    have h := mem_hcSet.1 h1
    refine mem_filter.2 ⟨mem_hcSet.2 (H.isHC_supp h), mem_supp.2 (Or.inl rfl),
      mem_supp.2 (Or.inr ⟨hub_e.symm, hua_e.symm, h2⟩)⟩
  · intro C' hC'
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hC'
    exact mem_filter.2 ⟨mem_hcSet.2 (H.isHC_unsupp (mem_hcSet.1 h1) h2),
      mem_unsupp.2 (Or.inr (Or.inr ⟨heab, h3⟩))⟩
  · intro C hC
    exact H.unsupp_supp (mem_hcSet.1 (mem_filter.1 hC).1)
  · intro C' hC'
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hC'
    exact H.supp_unsupp (mem_hcSet.1 h1) h2
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.1 hC
    have h := mem_hcSet.1 h1
    obtain ⟨hua, hub⟩ := h.forced H.hu H.hnb
    have hab := H.ab_not_mem h
    have hne : s(u, a) ≠ s(u, b) := fun e => H.hab (Sym2.congr_right.1 e)
    -- weight of `C - e`
    have hE : ∏ p ∈ C.erase e, w p =
        w s(u, a) * w s(u, b) * ∏ p ∈ ((C.erase e).erase s(u, a)).erase s(u, b), w p := by
      rw [← mul_prod_erase (C.erase e) w (mem_erase.2 ⟨hua_e, hua⟩),
        ← mul_prod_erase ((C.erase e).erase s(u, a)) w
          (mem_erase.2 ⟨Ne.symm hne, mem_erase.2 ⟨hub_e, hub⟩⟩), ← mul_assoc]
    -- weight of `C' - e`
    have hE' : ∏ p ∈ (supp C u a b).erase e, addEdge w a b p =
        ∏ p ∈ ((C.erase e).erase s(u, a)).erase s(u, b), w p := by
      have hs : (supp C u a b).erase e =
          insert s(a, b) (((C.erase e).erase s(u, a)).erase s(u, b)) := by
        ext p
        simp only [mem_erase, mem_insert, mem_supp]
        constructor
        · rintro ⟨hpe, rfl | ⟨h1, h2, h3⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2, hpe, h3⟩
        · rintro (rfl | ⟨h1, h2, hpe, h3⟩)
          · exact ⟨Ne.symm heab, Or.inl rfl⟩
          · exact ⟨hpe, Or.inr ⟨h1, h2, h3⟩⟩
      rw [hs, prod_insert, H.addEdge_ab, one_mul]
      · refine prod_congr rfl fun p hp => H.addEdge_of_ne ?_
        rintro rfl
        exact hab (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hp)))
      · intro hmem
        exact hab (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hmem)))
    rw [hE, hE']

/-- **Suppression bound**: `h(G, e) ≤ w(ua) · w(ub) · h(G', e)` for `e ≠ ab` away from `u`. -/
theorem hcW_suppress_le {e : Sym2 V} (heu : u ∉ e) (heab : e ≠ s(a, b)) :
    hcW w S e ≤ w s(u, a) * w s(u, b) * hcW (addEdge w a b) (S.erase u) e := by
  rw [H.hcW_suppress heu heab, hcW]
  refine Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _)
  intro C' hC'
  obtain ⟨h1, -, h3⟩ := mem_filter.1 hC'
  exact mem_filter.2 ⟨h1, h3⟩

end SuppHyp

end Eppstein
