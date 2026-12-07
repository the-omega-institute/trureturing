/- GID: D5/S3/Combinatorics/PerfectMatchings/IntervalPfaffianPolynomial
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/IntervalPfaffianPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixed differences and coefficient positivity for the one-based interval Pfaffian. -/

/-
SPDX-License-Identifier: Apache-2.0
Original proofs and definitions by William Johnson.
Source: https://github.com/wlpjohnson-math/convex-pfaffian-positivity-lean/tree/e09d0d825c7609530eeb36f32965f35e2c7d8687
See docs/reports/licenses/johnson-pfaffian-apache-2.0.md for the upstream license.

Modified for Lean and Mathlib v4.35.0. The combined module uses scoped imports and
retains the signed finite-set sum, support induction, and interval telescoping.
The mixed differences and telescope are generalized to commutative rings.
-/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Order
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Interval Pfaffian polynomial

The vertices are the natural numbers in `Finset.Icc 1 n`. Each variable corresponds to an
interval with endpoints `1 ≤ p < q ≤ n`. The coefficient and telescoping theorems hold for
all `n`, including the empty board.
-/

namespace D5.S3.Combinatorics.PerfectMatchings.IntervalPfaffianPolynomial

open Finset MvPolynomial

section SignedSum

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- The possible edges of a matching of `S`: pairs `(a, b)` with `a, b ∈ S` and `a < b`. -/
def edges (S : Finset ι) : Finset (ι × ι) :=
  {e ∈ S ×ˢ S | e.1 < e.2}

/-- The perfect matchings of `S`: sets `M` of pairs `(a, b)` with `a, b ∈ S` and `a < b`, such
that every `s ∈ S` lies in exactly one pair of `M`. -/
def perfectMatchings (S : Finset ι) : Finset (Finset (ι × ι)) :=
  {M ∈ (edges S).powerset | ∀ s ∈ S, #{e ∈ M | e.1 = s ∨ e.2 = s} = 1}

/-- The crossing number of `M`: the number of pairs of pairs `(a, b), (c, d)` of `M` with
`a < c < b < d`. -/
def crossings (M : Finset (ι × ι)) : ℕ :=
  #{p ∈ M ×ˢ M | p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2}

/-- The Pfaffian of the principal submatrix of `A` on `S` (in increasing order):
`Pf_S A = ∑_M (-1)^cr(M) ∏_{(a,b) ∈ M} A a b`, over the perfect matchings `M` of `S`. -/
def pfaffian (S : Finset ι) (A : Matrix ι ι R) : R :=
  ∑ M ∈ perfectMatchings S, (-1) ^ crossings M * ∏ e ∈ M, A e.1 e.2

section API

variable {S : Finset ι} {M : Finset (ι × ι)}

private theorem mem_edges {e : ι × ι} : e ∈ edges S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 := by
  simp [edges, and_assoc]

theorem mem_perfectMatchings :
    M ∈ perfectMatchings S ↔ M ⊆ edges S ∧ ∀ s ∈ S, #{e ∈ M | e.1 = s ∨ e.2 = s} = 1 := by
  simp [perfectMatchings]

/-- An edge of a perfect matching of `S` has both endpoints in `S`, in increasing order. -/
theorem PerfectMatching.edge (hM : M ∈ perfectMatchings S) {e : ι × ι} (he : e ∈ M) :
    e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 :=
  mem_edges.1 ((mem_perfectMatchings.1 hM).1 he)

/-- Two edges of a perfect matching of `S` through the same point of `S` are equal. -/
theorem PerfectMatching.eq_of_mem (hM : M ∈ perfectMatchings S) {t : ι} (ht : t ∈ S)
    {e f : ι × ι} (he : e ∈ M) (hf : f ∈ M) (het : e.1 = t ∨ e.2 = t)
    (hft : f.1 = t ∨ f.2 = t) : e = f :=
  card_le_one.1 ((mem_perfectMatchings.1 hM).2 t ht).le e (mem_filter.2 ⟨he, het⟩) f
    (mem_filter.2 ⟨hf, hft⟩)

/-- Summing over the points of `S` is summing over both endpoints of the edges of a perfect
matching of `S`. -/
private theorem PerfectMatching.sum_eq {β : Type*} [AddCommMonoid β] (hM : M ∈ perfectMatchings S)
    (g : ι → β) : ∑ t ∈ S, g t = ∑ e ∈ M, (g e.1 + g e.2) := by
  have key : ∀ t ∈ S, g t = ∑ e ∈ M, if e.1 = t ∨ e.2 = t then g t else 0 := by
    intro t ht
    rw [← sum_filter, sum_const, (mem_perfectMatchings.1 hM).2 t ht, one_smul]
  rw [sum_congr rfl key, sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h12⟩ := PerfectMatching.edge hM he
  have hpair : ({t ∈ S | e.1 = t ∨ e.2 = t} : Finset ι) = {e.1, e.2} := by
    ext t
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, h | h⟩ <;> simp [h]
    · rintro (h | h) <;> subst h <;> simp [h1, h2]
  rw [← sum_filter, hpair, sum_pair h12.ne]

end API

/-- The Pfaffian of the empty matrix is `1`. -/
theorem pfaffian_empty (A : Matrix ι ι R) : pfaffian ∅ A = 1 := by
  simp [pfaffian, perfectMatchings, edges, crossings]

/-- The Pfaffian only reads the entries `A a b` with `a < b` in `S`. -/
theorem pfaffian_congr {S : Finset ι} {A B : Matrix ι ι R}
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → A a b = B a b) : pfaffian S A = pfaffian S B := by
  refine sum_congr rfl fun M hM => ?_
  congr 1
  refine prod_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h12⟩ := PerfectMatching.edge hM he
  exact h _ h1 _ h2 h12

/-- **Evaluation lemma.** The Pfaffian commutes with ring homomorphisms applied entrywise. -/
private theorem map_pfaffian {R' : Type*} [CommRing R'] (f : R →+* R') (S : Finset ι)
    (A : Matrix ι ι R) : f (pfaffian S A) = pfaffian S (A.map f) := by
  simp [pfaffian, map_sum, map_prod]

/-- The perfect matchings of `S` containing the edge `(y, y')` are `(y, y')` together with a
perfect matching of `S ∖ {y, y'}`. -/
theorem sum_perfectMatchings_filter_mem {β : Type*} [AddCommMonoid β] {S : Finset ι} {y y' : ι}
    (hy : y ∈ S) (hy' : y' ∈ S) (hyy' : y < y') (g : Finset (ι × ι) → β) :
    ∑ M ∈ perfectMatchings S with (y, y') ∈ M, g M =
      ∑ M ∈ perfectMatchings (S \ {y, y'}), g (insert (y, y') M) := by
  have hnot : ∀ M ∈ perfectMatchings (S \ {y, y'}), (y, y') ∉ M := fun M hM h =>
    (mem_sdiff.1 (PerfectMatching.edge hM h).1).2 (mem_insert_self _ _)
  refine sum_nbij' (fun M => M.erase (y, y')) (fun M => insert (y, y') M) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hM, he₀⟩ := mem_filter.1 hM
    refine mem_perfectMatchings.2 ⟨fun e he => ?_, fun t ht => ?_⟩
    · obtain ⟨hne, he⟩ := mem_erase.1 he
      obtain ⟨h1, h2, h12⟩ := PerfectMatching.edge hM he
      have hthrough : ∀ t ∈ S, (e.1 = t ∨ e.2 = t) → (y = t ∨ y' = t) → False :=
        fun t ht het h0t => hne (PerfectMatching.eq_of_mem hM ht he he₀ het h0t)
      refine mem_edges.2 ⟨mem_sdiff.2 ⟨h1, ?_⟩, mem_sdiff.2 ⟨h2, ?_⟩, h12⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hthrough y hy (Or.inl h) (Or.inl rfl),
          fun h => hthrough y' hy' (Or.inl h) (Or.inr rfl)⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hthrough y hy (Or.inr h) (Or.inl rfl),
          fun h => hthrough y' hy' (Or.inr h) (Or.inr rfl)⟩
    · obtain ⟨htS, ht0⟩ := mem_sdiff.1 ht
      simp only [mem_insert, mem_singleton, not_or] at ht0
      rw [filter_erase, erase_eq_of_notMem]
      · exact (mem_perfectMatchings.1 hM).2 t htS
      · simp only [mem_filter, not_and, not_or]
        exact fun _ => ⟨fun h => ht0.1 h.symm, fun h => ht0.2 h.symm⟩
  · intro M hM
    refine mem_filter.2 ⟨mem_perfectMatchings.2 ⟨fun e he => ?_, fun t ht => ?_⟩,
      mem_insert_self _ _⟩
    · rcases mem_insert.1 he with rfl | he
      · exact mem_edges.2 ⟨hy, hy', hyy'⟩
      · obtain ⟨h1, h2, h12⟩ := PerfectMatching.edge hM he
        exact mem_edges.2 ⟨(mem_sdiff.1 h1).1, (mem_sdiff.1 h2).1, h12⟩
    · -- No edge of `M` passes through `y` or `y'`.
      have hfree : ∀ u, (u = y ∨ u = y') → #{e ∈ M | e.1 = u ∨ e.2 = u} = 0 := by
        intro u hu
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun e he heu => ?_)
        obtain ⟨h1, h2, -⟩ := PerfectMatching.edge hM he
        have hu' : u ∉ S \ {y, y'} := fun h =>
          (mem_sdiff.1 h).2 (by rcases hu with rfl | rfl <;> simp)
        rcases heu with h' | h' <;> exact hu' (h' ▸ ‹_›)
      rw [filter_insert]
      by_cases h0t : y = t ∨ y' = t
      · rw [ite_eq_left h0t, card_insert_of_notMem, hfree t (h0t.imp Eq.symm Eq.symm)]
        exact fun h' => hnot M hM (mem_filter.1 h').1
      · rw [ite_eq_right h0t]
        push Not at h0t
        refine (mem_perfectMatchings.1 hM).2 t (mem_sdiff.2 ⟨ht, ?_⟩)
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => h0t.1 h.symm, fun h => h0t.2 h.symm⟩
  · intro M hM
    exact insert_erase (mem_filter.1 hM).2
  · intro M hM
    exact erase_insert (hnot M hM)
  · intro M hM
    rw [insert_erase (mem_filter.1 hM).2]

/-- `crossings` as a double sum of indicators over the edges of `M`. -/
theorem crossings_eq_sum_sum (M : Finset (ι × ι)) :
    crossings M = ∑ e ∈ M, ∑ f ∈ M, if e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2 then 1 else 0 := by
  rw [crossings, card_filter, sum_product]

/-- An edge `(y, y')` with no endpoint of `M` in `[y, y']` crosses no edge of `M`. -/
private theorem crossings_insert_of_forall_not_mem_Icc {y y' : ι} {M : Finset (ι × ι)}
    (hM : ∀ e ∈ M, (e.1 < y ∨ y' < e.1) ∧ (e.2 < y ∨ y' < e.2)) (hyy' : y < y') :
    crossings (insert (y, y') M) = crossings M := by
  have hnot : (y, y') ∉ M := fun h => by
    rcases (hM _ h).1 with h' | h'
    · exact lt_irrefl _ h'
    · exact lt_asymm hyy' h'
  rw [crossings_eq_sum_sum, crossings_eq_sum_sum, sum_insert hnot]
  simp_rw [sum_insert hnot]
  have h1 : ∑ f ∈ M, (if y < f.1 ∧ f.1 < y' ∧ y' < f.2 then 1 else 0 : ℕ) = 0 :=
    sum_eq_zero fun f hf => ite_eq_right fun h => by rcases (hM f hf).1 with h' | h' <;> order
  have h2 : ∀ e ∈ M, (if e.1 < y ∧ y < e.2 ∧ e.2 < y' then 1 else 0 : ℕ) = 0 :=
    fun e he => ite_eq_right fun h => by rcases (hM e he).2 with h' | h' <;> order
  rw [ite_eq_right (fun h => lt_irrefl y h.1), h1, sum_congr rfl fun e he => by rw [h2 e he]]
  simp

section PartnerSwap

variable {S : Finset ι} {y y' : ι}

/-- The partner swap on edges: exchange `y` and `y'` in both endpoints. -/
private def partnerSwap (y y' : ι) : ι × ι ≃ ι × ι :=
  Equiv.prodCongr (Equiv.swap y y') (Equiv.swap y y')

@[simp] private theorem partnerSwap_apply (e : ι × ι) :
    partnerSwap y y' e = (Equiv.swap y y' e.1, Equiv.swap y y' e.2) :=
  rfl

/-- Since no point of `S` lies strictly between `y` and `y'`, exchanging `y` and `y'` preserves
the order of two points of `S`, unless the two points are `y` and `y'`. -/
private theorem swap_lt_swap_iff (hyy' : y < y') (hcons : ∀ z ∈ S, ¬(y < z ∧ z < y')) {u v : ι}
    (hu : u ∈ S) (hv : v ∈ S) (h1 : ¬(u = y ∧ v = y')) (h2 : ¬(u = y' ∧ v = y)) :
    Equiv.swap y y' u < Equiv.swap y y' v ↔ u < v := by
  have hu' := hcons u hu
  have hv' := hcons v hv
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  grind

variable (hy : y ∈ S) (hy' : y' ∈ S) (hyy' : y < y') (hcons : ∀ z ∈ S, ¬(y < z ∧ z < y'))
include hy hy' hyy' hcons

/-- The partner swap of a perfect matching of `S` not containing `(y, y')` is again one. -/
private theorem map_partnerSwap_mem {M : Finset (ι × ι)} (hM : M ∈ perfectMatchings S)
    (he₀ : (y, y') ∉ M) :
    M.map (partnerSwap y y').toEmbedding ∈ {M ∈ perfectMatchings S | (y, y') ∉ M} := by
  have hτS : ∀ z ∈ S, Equiv.swap y y' z ∈ S := fun z hz => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine mem_filter.2 ⟨mem_perfectMatchings.2 ⟨fun e he => ?_, fun t ht => ?_⟩, fun h => ?_⟩
  · obtain ⟨e, he', rfl⟩ := mem_map.1 he
    obtain ⟨h1, h2, h12⟩ := PerfectMatching.edge hM he'
    refine mem_edges.2 ⟨hτS _ h1, hτS _ h2, ?_⟩
    rw [Equiv.coe_toEmbedding, partnerSwap_apply,
      swap_lt_swap_iff hyy' hcons h1 h2 (fun h => he₀ (h.1 ▸ h.2 ▸ he')) (fun h => by order)]
    exact h12
  · rw [filter_map, card_map]
    convert (mem_perfectMatchings.1 hM).2 _ (hτS t ht) using 3 with e
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, partnerSwap_apply]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff]
  · obtain ⟨e, he, hee⟩ := mem_map.1 h
    obtain ⟨-, -, h12⟩ := PerfectMatching.edge hM he
    simp only [Equiv.coe_toEmbedding, partnerSwap_apply, Prod.mk.injEq,
      Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right] at hee
    rw [hee.1, hee.2] at h12
    exact lt_asymm hyy' h12

omit [CommRing R] hy hy' in
/-- The weight of an edge `{y, u}` equals the weight of the edge `{y', u}`: the partner swap
preserves the weight of every edge of a perfect matching of `S` not containing `(y, y')`. -/
private theorem weight_partnerSwap (A : Matrix ι ι R) (htwin_right : ∀ z ∈ S, y' < z → A y z = A y' z)
    (htwin_left : ∀ z ∈ S, z < y → A z y = A z y') {M : Finset (ι × ι)}
    (hM : M ∈ perfectMatchings S) (he₀ : (y, y') ∉ M) {e : ι × ι} (he : e ∈ M) :
    A (partnerSwap y y' e).1 (partnerSwap y y' e).2 = A e.1 e.2 := by
  obtain ⟨h1, h2, h12⟩ := PerfectMatching.edge hM he
  have hne : ¬(e.1 = y ∧ e.2 = y') := fun h => he₀ (h.1 ▸ h.2 ▸ he)
  have hc1 := hcons e.1 h1
  have hc2 := hcons e.2 h2
  simp only [partnerSwap_apply]
  by_cases hy1 : e.1 = y
  · have : y' < e.2 := by grind
    rw [hy1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by order) (by order)]
    exact (htwin_right _ h2 this).symm
  by_cases hy'1 : e.1 = y'
  · have : y' < e.2 := hy'1 ▸ h12
    rw [hy'1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by order) (by order)]
    exact htwin_right _ h2 this
  rw [Equiv.swap_apply_of_ne_of_ne hy1 hy'1]
  by_cases hy2 : e.2 = y
  · have : e.1 < y := hy2 ▸ h12
    rw [hy2, Equiv.swap_apply_left]
    exact (htwin_left _ h1 this).symm
  by_cases hy'2 : e.2 = y'
  · have : e.1 < y := by grind
    rw [hy'2, Equiv.swap_apply_right]
    exact htwin_left _ h1 this
  rw [Equiv.swap_apply_of_ne_of_ne hy2 hy'2]

/-- The partner swap changes the crossing number by an odd amount: for a perfect matching `M` of
`S` not containing `(y, y')`, `cr(M) + cr(M')` is odd, where `M'` is the partner swap of `M`. -/
private theorem odd_crossings_add_crossings_partnerSwap {M : Finset (ι × ι)}
    (hM : M ∈ perfectMatchings S) (he₀ : (y, y') ∉ M) :
    Odd (crossings M + crossings (M.map (partnerSwap y y').toEmbedding)) := by
  set σ := partnerSwap y y'
  set c : ι × ι → ι × ι → ℕ := fun e f => if e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2 then 1 else 0
    with hc
  -- The edges `a` and `b` of `M` through `y` and `y'`.
  obtain ⟨a, ha⟩ := card_eq_one.1 ((mem_perfectMatchings.1 hM).2 y hy)
  obtain ⟨b, hb⟩ := card_eq_one.1 ((mem_perfectMatchings.1 hM).2 y' hy')
  have haM : a ∈ M ∧ (a.1 = y ∨ a.2 = y) := mem_filter.1 (ha ▸ mem_singleton_self a)
  have hbM : b ∈ M ∧ (b.1 = y' ∨ b.2 = y') := mem_filter.1 (hb ▸ mem_singleton_self b)
  have ha_uniq : ∀ e ∈ M, (e.1 = y ∨ e.2 = y) → e = a := fun e he h =>
    mem_singleton.1 (ha ▸ mem_filter.2 ⟨he, h⟩)
  have hb_uniq : ∀ e ∈ M, (e.1 = y' ∨ e.2 = y') → e = b := fun e he h =>
    mem_singleton.1 (hb ▸ mem_filter.2 ⟨he, h⟩)
  obtain ⟨ha1, ha2, ha12⟩ := PerfectMatching.edge hM haM.1
  obtain ⟨hb1, hb2, hb12⟩ := PerfectMatching.edge hM hbM.1
  have hab : a ≠ b := by
    intro h
    have hy'a : a.1 = y' ∨ a.2 = y' := h ▸ hbM.2
    have : a = (y, y') := by
      rcases haM.2 with h1 | h1 <;> rcases hy'a with h2 | h2 <;>
        first | exact Prod.ext h1 h2 | (exfalso; order)
    exact he₀ (this ▸ haM.1)
  -- Edges other than `a`, `b`, and their crossings, are unchanged by the swap.
  have hsep : ∀ e ∈ M, ∀ f ∈ M, (e, f) ≠ (a, b) → (e, f) ≠ (b, a) →
      ∀ u v, (u = e.1 ∨ u = e.2) → (v = f.1 ∨ v = f.2) → ¬(u = y ∧ v = y') ∧ ¬(u = y' ∧ v = y) := by
    intro e he f hf hab' hba' u v hu hv
    refine ⟨fun h => hab' ?_, fun h => hba' ?_⟩
    · rw [ha_uniq e he (by rcases hu with rfl | rfl <;> simp [h.1]),
        hb_uniq f hf (by rcases hv with rfl | rfl <;> simp [h.2])]
    · rw [hb_uniq e he (by rcases hu with rfl | rfl <;> simp [h.1]),
        ha_uniq f hf (by rcases hv with rfl | rfl <;> simp [h.2])]
  have hsame : ∀ e ∈ M, ∀ f ∈ M, (e, f) ≠ (a, b) → (e, f) ≠ (b, a) → c (σ e) (σ f) = c e f := by
    intro e he f hf hab' hba'
    obtain ⟨he1, he2, -⟩ := PerfectMatching.edge hM he
    obtain ⟨hf1, hf2, -⟩ := PerfectMatching.edge hM hf
    have hfe := hsep f hf e he (fun h => hba' (by simp_all)) (fun h => hab' (by simp_all))
    have hef := hsep e he f hf hab' hba'
    have i1 := swap_lt_swap_iff hyy' hcons he1 hf1 (hef _ _ (Or.inl rfl) (Or.inl rfl)).1
      (hef _ _ (Or.inl rfl) (Or.inl rfl)).2
    have i2 := swap_lt_swap_iff hyy' hcons hf1 he2 (hfe _ _ (Or.inl rfl) (Or.inr rfl)).1
      (hfe _ _ (Or.inl rfl) (Or.inr rfl)).2
    have i3 := swap_lt_swap_iff hyy' hcons he2 hf2 (hef _ _ (Or.inr rfl) (Or.inr rfl)).1
      (hef _ _ (Or.inr rfl) (Or.inr rfl)).2
    simp only [hc, σ, partnerSwap_apply, i1, i2, i3]
  -- Between the two edges themselves, exactly one of `M`, `M'` has a crossing.
  have hpair : c a b + c (σ a) (σ b) + (c b a + c (σ b) (σ a)) = 1 := by
    have hay' : a.1 ≠ y' ∧ a.2 ≠ y' := ⟨fun h => hab (hb_uniq a haM.1 (Or.inl h)),
      fun h => hab (hb_uniq a haM.1 (Or.inr h))⟩
    have hby : b.1 ≠ y ∧ b.2 ≠ y := ⟨fun h => hab (ha_uniq b hbM.1 (Or.inl h)).symm,
      fun h => hab (ha_uniq b hbM.1 (Or.inr h)).symm⟩
    have hdisj : ∀ u v, (u = a.1 ∨ u = a.2) → (v = b.1 ∨ v = b.2) → u ≠ v := by
      intro u v hu hv huv
      have hu' : u ∈ S := by rcases hu with rfl | rfl <;> assumption
      exact hab (PerfectMatching.eq_of_mem hM hu' haM.1 hbM.1 (by rcases hu with rfl | rfl <;> simp)
        (by rcases hv with rfl | rfl <;> simp [huv]))
    have h11 := hdisj _ _ (Or.inl rfl) (Or.inl rfl)
    have h12 := hdisj _ _ (Or.inl rfl) (Or.inr rfl)
    have h21 := hdisj _ _ (Or.inr rfl) (Or.inl rfl)
    have h22 := hdisj _ _ (Or.inr rfl) (Or.inr rfl)
    have hca1 := hcons a.1 ha1
    have hca2 := hcons a.2 ha2
    have hcb1 := hcons b.1 hb1
    have hcb2 := hcons b.2 hb2
    have hya := haM.2
    have hy'b := hbM.2
    simp only [hc, σ, partnerSwap_apply, Equiv.swap_apply_def]
    grind
  -- Sum over all pairs of edges: all pairs other than `(a, b)`, `(b, a)` contribute evenly.
  have hsum : crossings M + crossings (M.map σ.toEmbedding) =
      ∑ p ∈ M ×ˢ M, (c p.1 p.2 + c (σ p.1) (σ p.2)) := by
    rw [crossings_eq_sum_sum, crossings_eq_sum_sum, sum_product]
    simp only [sum_map, Equiv.coe_toEmbedding, ← sum_add_distrib]
    rfl
  have hab_mem : (a, b) ∈ M ×ˢ M := mem_product.2 ⟨haM.1, hbM.1⟩
  have hba_mem : (b, a) ∈ (M ×ˢ M).erase (a, b) :=
    mem_erase.2 ⟨fun h => hab (Prod.mk.inj h).1.symm, mem_product.2 ⟨hbM.1, haM.1⟩⟩
  rw [hsum, ← add_sum_erase _ _ hab_mem, ← add_sum_erase _ _ hba_mem, ← add_assoc]
  simp only
  rw [show c a b + c (σ a) (σ b) + (c b a + c (σ b) (σ a)) = 1 from hpair]
  refine Even.one_add (even_sum _ fun p hp => ?_)
  obtain ⟨hpba, hp⟩ := mem_erase.1 hp
  obtain ⟨hpab, hp⟩ := mem_erase.1 hp
  obtain ⟨hp1, hp2⟩ := mem_product.1 hp
  rw [hsame p.1 hp1 p.2 hp2 hpab hpba]
  exact ⟨_, rfl⟩

end PartnerSwap

/-- **Twin rows**, for two consecutive elements `y < y'` of an arbitrary finite index set `S`. -/
private theorem pf_twin_rows_consecutive {S : Finset ι} (A : Matrix ι ι R) {y y' : ι} (hy : y ∈ S)
    (hy' : y' ∈ S) (hyy' : y < y') (hcons : ∀ z ∈ S, ¬(y < z ∧ z < y'))
    (htwin_right : ∀ z ∈ S, y' < z → A y z = A y' z)
    (htwin_left : ∀ z ∈ S, z < y → A z y = A z y') :
    pfaffian S A = A y y' * pfaffian (S \ {y, y'}) A := by
  set σ := partnerSwap y y'
  -- Split the matchings according to whether they contain the edge `(y, y')`.
  rw [pfaffian, ← sum_filter_add_sum_filter_not _ (fun M => (y, y') ∈ M)]
  -- Matchings not containing `(y, y')`: the partner swap `M ↦ M'` is an involution without
  -- fixed points on them; it preserves the weight and changes the crossing number by an odd
  -- amount, so the terms of `M` and `M'` cancel.
  have hcancel : ∑ M ∈ perfectMatchings S with (y, y') ∉ M,
      (-1) ^ crossings M * ∏ e ∈ M, A e.1 e.2 = 0 := by
    refine sum_involution (fun M _ => M.map σ.toEmbedding) (fun M hM => ?_) (fun M hM _ => ?_)
      (fun M hM => ?_) (fun M hM => ?_)
    · obtain ⟨hM, he₀⟩ := mem_filter.1 hM
      have hodd := odd_crossings_add_crossings_partnerSwap hy hy' hyy' hcons hM he₀
      have hsign : ((-1 : R) ^ crossings (M.map σ.toEmbedding)) = -(-1) ^ crossings M := by
        have h : (-1 : R) ^ (crossings M + crossings (M.map σ.toEmbedding)) = -1 :=
          hodd.neg_one_pow
        rw [pow_add] at h
        calc (-1 : R) ^ crossings (M.map σ.toEmbedding)
            = ((-1) ^ crossings M * (-1) ^ crossings M) *
                (-1) ^ crossings (M.map σ.toEmbedding) := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
          _ = -(-1) ^ crossings M := by rw [mul_assoc, h, mul_neg_one]
      have hweight : ∏ e ∈ M.map σ.toEmbedding, A e.1 e.2 = ∏ e ∈ M, A e.1 e.2 := by
        rw [prod_map]
        exact prod_congr rfl fun e he =>
          weight_partnerSwap hyy' hcons A htwin_right htwin_left hM he₀ he
      rw [hsign, hweight]
      ring
    · obtain ⟨hM, he₀⟩ := mem_filter.1 hM
      intro h
      have hodd := odd_crossings_add_crossings_partnerSwap hy hy' hyy' hcons hM he₀
      rw [h, ← two_mul] at hodd
      exact Nat.not_even_iff_odd.2 hodd (even_two_mul _)
    · obtain ⟨hM, he₀⟩ := mem_filter.1 hM
      exact map_partnerSwap_mem hy hy' hyy' hcons hM he₀
    · rw [map_map]
      convert map_refl (s := M)
      ext e : 1
      simp [σ]
  -- Matchings containing `(y, y')`: this edge crosses no other edge, so these terms sum to
  -- `A_{y y'} · Pf_{S ∖ {y, y'}} A`.
  have hcontain : ∑ M ∈ perfectMatchings S with (y, y') ∈ M,
      (-1) ^ crossings M * ∏ e ∈ M, A e.1 e.2 = A y y' * pfaffian (S \ {y, y'}) A := by
    rw [sum_perfectMatchings_filter_mem hy hy' hyy', pfaffian, mul_sum]
    refine sum_congr rfl fun M hM => ?_
    have hout : ∀ e ∈ M, (e.1 < y ∨ y' < e.1) ∧ (e.2 < y ∨ y' < e.2) := by
      intro e he
      obtain ⟨h1, h2, -⟩ := PerfectMatching.edge hM he
      have hS : ∀ z ∈ S \ {y, y'}, z < y ∨ y' < z := by
        intro z hz
        obtain ⟨hz, hz'⟩ := mem_sdiff.1 hz
        simp only [mem_insert, mem_singleton, not_or] at hz'
        have := hcons z hz
        grind
      exact ⟨hS _ h1, hS _ h2⟩
    have hnot : (y, y') ∉ M := fun h => by
      rcases (hout _ h).1 with h' | h'
      · exact lt_irrefl _ h'
      · exact lt_asymm hyy' h'
    rw [crossings_insert_of_forall_not_mem_Icc hout hyy', prod_insert hnot]
    ring
  rw [hcancel, hcontain, add_zero]

/-- **Twin rows** for the rows `y` and `y + 1` of `[n]`. -/
private theorem pf_twin_rows (n : ℕ) (A : Matrix ℕ ℕ R) {y : ℕ} (hy : 1 ≤ y) (hyn : y + 1 ≤ n)
    (htwin_right : ∀ z ∈ Icc 1 n, y + 1 < z → A y z = A (y + 1) z)
    (htwin_left : ∀ z ∈ Icc 1 n, z < y → A z y = A z (y + 1)) :
    pfaffian (Icc 1 n) A = A y (y + 1) * pfaffian (Icc 1 n \ {y, y + 1}) A :=
  pf_twin_rows_consecutive A (mem_Icc.2 ⟨hy, by omega⟩) (mem_Icc.2 ⟨by omega, hyn⟩)
    (Nat.lt_succ_self y) (fun z _ h => by omega) htwin_right htwin_left

/-- A perfect matching of `S` has `#S / 2` edges: `2 * #M = #S`. -/
private theorem PerfectMatching.two_mul_card {S : Finset ι} {M : Finset (ι × ι)}
    (hM : M ∈ perfectMatchings S) : 2 * #M = #S := by
  have h := PerfectMatching.sum_eq hM (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  omega

/-- **Reindexing.** The Pfaffian is unchanged under a strictly monotone change of index: the
Pfaffian of `A` on `ψ(S)` is the Pfaffian on `S` of `A` read through `ψ`. -/
theorem pfaffian_image_strictMono {κ : Type*} [LinearOrder κ] {ψ : ι → κ} (hψ : StrictMono ψ)
    (S : Finset ι) (A : Matrix κ κ R) :
    pfaffian (S.image ψ) A = pfaffian S (A.submatrix ψ ψ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.eq_empty_of_isEmpty S, pfaffian_empty]
  -- `ψ` on edges, and a left inverse `G` of it.
  set Ψ : ι × ι → κ × κ := Prod.map ψ ψ with hΨ_def
  set g := Function.invFun ψ
  have hg : ∀ i, g (ψ i) = i := Function.leftInverse_invFun hψ.injective
  set G : κ × κ → ι × ι := Prod.map g g with hG_def
  have hΨinj : Function.Injective Ψ := hψ.injective.prodMap hψ.injective
  have hGΨ : ∀ e, G (Ψ e) = e := fun e => Prod.ext (hg e.1) (hg e.2)
  -- `ψ` preserves edges, matchings and crossings.
  have hedge : ∀ e : ι × ι, Ψ e ∈ edges (S.image ψ) ↔ e ∈ edges S := by
    intro e
    simp only [mem_edges, hΨ_def, Prod.map_fst, Prod.map_snd, mem_image,
      hψ.injective.eq_iff, exists_eq_right, hψ.lt_iff_lt]
  have hcount : ∀ (M : Finset (ι × ι)) (t : ι),
      #{e ∈ M.image Ψ | e.1 = ψ t ∨ e.2 = ψ t} = #{e ∈ M | e.1 = t ∨ e.2 = t} := by
    intro M t
    rw [filter_image, card_image_of_injective _ hΨinj]
    simp only [hΨ_def, Prod.map_fst, Prod.map_snd, hψ.injective.eq_iff]
  have hcross : ∀ M : Finset (ι × ι), crossings (M.image Ψ) = crossings M := by
    intro M
    rw [crossings_eq_sum_sum, crossings_eq_sum_sum, sum_image fun _ _ _ _ h => hΨinj h]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_image fun _ _ _ _ h => hΨinj h]
    simp only [hΨ_def, Prod.map_fst, Prod.map_snd, hψ.lt_iff_lt]
  have hmatch : ∀ M ∈ perfectMatchings S, M.image Ψ ∈ perfectMatchings (S.image ψ) := by
    intro M hM
    refine mem_perfectMatchings.2 ⟨fun e' he' => ?_, fun t' ht' => ?_⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.1 he'
      exact (hedge e).2 ((mem_perfectMatchings.1 hM).1 he)
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
      rw [hcount]
      exact (mem_perfectMatchings.1 hM).2 t ht
  -- Every edge of a matching of `ψ(S)` comes from an edge of `S`.
  have hrange : ∀ M' ∈ perfectMatchings (S.image ψ), ∀ e' ∈ M', Ψ (G e') = e' := by
    intro M' hM' e' he'
    obtain ⟨h1, h2, -⟩ := PerfectMatching.edge hM' he'
    obtain ⟨a, -, ha⟩ := mem_image.1 h1
    obtain ⟨b, -, hb⟩ := mem_image.1 h2
    refine Prod.ext ?_ ?_
    · change ψ (g e'.1) = e'.1
      rw [← ha, hg]
    · change ψ (g e'.2) = e'.2
      rw [← hb, hg]
  have himage : ∀ M' ∈ perfectMatchings (S.image ψ), (M'.image G).image Ψ = M' := by
    intro M' hM'
    rw [image_image]
    conv_rhs => rw [← image_id (s := M')]
    exact image_congr fun e' he' => hrange M' hM' e' he'
  symm
  refine sum_nbij' (fun M => M.image Ψ) (fun M' => M'.image G) (fun M hM => hmatch M hM)
    (fun M' hM' => ?_) (fun M _ => ?_) (fun M' hM' => himage M' hM') (fun M hM => ?_)
  · -- the preimage of a matching of `ψ(S)` is a matching of `S`
    have hM'' := hM'
    rw [← himage M' hM'] at hM''
    refine mem_perfectMatchings.2 ⟨fun e he => ?_, fun t ht => ?_⟩
    · obtain ⟨e', he', rfl⟩ := mem_image.1 he
      rw [← hedge, hrange M' hM' e' he']
      exact (mem_perfectMatchings.1 hM').1 he'
    · rw [← hcount, himage M' hM']
      exact (mem_perfectMatchings.1 hM').2 _ (mem_image_of_mem ψ ht)
  · rw [image_image]
    conv_rhs => rw [← image_id (s := M)]
    exact image_congr fun e _ => hGΨ e
  · rw [hcross, prod_image fun _ _ _ _ h => hΨinj h]
    rfl

/-- A zero row: if every entry of row and column `y ∈ S` that the Pfaffian reads is `0`, then
`Pf_S A = 0`. -/
private theorem pfaffian_eq_zero_of_row {S : Finset ι} {A : Matrix ι ι R} {y : ι} (hy : y ∈ S)
    (hrow : ∀ z ∈ S, y < z → A y z = 0) (hcol : ∀ z ∈ S, z < y → A z y = 0) :
    pfaffian S A = 0 := by
  refine sum_eq_zero fun M hM => ?_
  -- Every perfect matching uses an entry of row (or column) `y`.
  obtain ⟨e, he⟩ := card_eq_one.1 ((mem_perfectMatchings.1 hM).2 y hy)
  have heM : e ∈ M ∧ (e.1 = y ∨ e.2 = y) := mem_filter.1 (he ▸ mem_singleton_self e)
  obtain ⟨h1, h2, h12⟩ := PerfectMatching.edge hM heM.1
  have h0 : A e.1 e.2 = 0 := by
    rcases heM.2 with h | h
    · rw [h] at h12 ⊢
      exact hrow _ h2 h12
    · rw [h] at h12 ⊢
      exact hcol _ h1 h12
  rw [prod_eq_zero heM.1 h0, mul_zero]

end SignedSum

/-- `I_n`: the intervals `[p, q]` with `1 ≤ p < q ≤ n`, written as pairs `(p, q)`. -/
def intervals (n : ℕ) : Finset (ℕ × ℕ) :=
  {J ∈ Icc 1 n ×ˢ Icc 1 n | J.1 < J.2}

/-- The family `K` with the padding convention `K(0, j) = 0` and `K(i, n + 1) = 0`;
all other entries are those of `K`. -/
def pad {A : Type*} [Zero A] (n : ℕ) (K : Matrix ℕ ℕ A) (i j : ℕ) : A :=
  if i = 0 ∨ j = n + 1 then 0 else K i j

/-- The mixed difference `α_[p,q](K) = K(p,q) - K(p-1,q) - K(p,q+1) + K(p-1,q+1)`, read in the
padded family `pad n K`. For `(p, q) ∈ I_n` we have `p ≥ 1`, so `p - 1` is the true predecessor. -/
def alpha {A : Type*} [CommRing A] (n : ℕ) (K : Matrix ℕ ℕ A) (J : ℕ × ℕ) : A :=
  pad n K J.1 J.2 - pad n K (J.1 - 1) J.2 - pad n K J.1 (J.2 + 1) + pad n K (J.1 - 1) (J.2 + 1)

/-- The matrix of `F_n`: its `(i, j)` entry is the sum of the variables `a_J` over the intervals
`J ∈ I_n` containing `i` and `j`. -/
noncomputable def intervalMatrix (n : ℕ) : Matrix ℕ ℕ (MvPolynomial (intervals n) ℤ) :=
  Matrix.of fun i j => ∑ J : intervals n with i ∈ Icc J.1.1 J.1.2 ∧ j ∈ Icc J.1.1 J.1.2, X J

/-- `F_n(a)`: the Pfaffian on `[n]` of `intervalMatrix n`, a polynomial over `ℤ` in the variables
`a_J`, `J ∈ I_n`. For `n = 0` it is the empty Pfaffian `1`. -/
noncomputable def intervalPfaffian (n : ℕ) : MvPolynomial (intervals n) ℤ :=
  pfaffian (Icc 1 n) (intervalMatrix n)

@[simp] private theorem pad_zero_left {A : Type*} [Zero A] (n : ℕ) (K : Matrix ℕ ℕ A) (j : ℕ) : pad n K 0 j = 0 := by
  simp [pad]

@[simp] private theorem pad_succ_right {A : Type*} [Zero A] (n : ℕ) (K : Matrix ℕ ℕ A) (i : ℕ) : pad n K i (n + 1) = 0 := by
  simp [pad]

private theorem pad_of_ne {A : Type*} [Zero A] (n : ℕ) (K : Matrix ℕ ℕ A) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ n + 1) :
    pad n K i j = K i j := by
  simp [pad, hi, hj]

/-- **Interval decomposition.** `K(i, j)` is the sum of `α_J(K)` over the intervals `J ∈ I_n`
containing `i` and `j`. -/
private theorem interval_decomposition {A : Type*} [CommRing A] (n : ℕ) (K : Matrix ℕ ℕ A) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n) :
    K i j = ∑ J ∈ intervals n with i ∈ Icc J.1 J.2 ∧ j ∈ Icc J.1 J.2, alpha n K J := by
  -- For fixed `q`, the sum over `p = 1, …, i` telescopes:
  -- `∑_{p=1}^{i} α_[p,q] = K(i, q) − K(i, q + 1)` (in the padded family, `K(0, ·) = 0`).
  have htel_p : ∀ m q, ∑ p ∈ Icc 1 m, alpha n K (p, q) = pad n K m q - pad n K m (q + 1) := by
    intro m q
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      simp only [alpha, Nat.add_sub_cancel]
      ring
  -- Summing over `q = j, …, n` telescopes again, to `K(i, j) − K(i, n + 1) = K(i, j)`.
  have htel_q : ∑ q ∈ Icc j n, (pad n K i q - pad n K i (q + 1)) = K i j := by
    have hneg : ∑ q ∈ Icc j n, (pad n K i q - pad n K i (q + 1)) =
        -∑ q ∈ Icc j n, (pad n K i (q + 1) - pad n K i q) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun q _ => (neg_sub _ _).symm
    rw [hneg, sum_Icc_sub hj (fun q => pad n K i q), pad_succ_right,
      pad_of_ne n K (by omega) (by omega), zero_sub, neg_neg]
  -- The pairs `(p, q)` involved satisfy `p ≤ i < j ≤ q`, so every `[p, q]` is in `I_n`, and
  -- `[p, q]` contains `i` and `j` iff `p ≤ i` and `q ≥ j`.
  have hpairs : ({J ∈ intervals n | i ∈ Icc J.1 J.2 ∧ j ∈ Icc J.1 J.2} : Finset (ℕ × ℕ)) =
      Icc 1 i ×ˢ Icc j n := by
    ext ⟨p, q⟩
    simp only [intervals, mem_filter, mem_product, mem_Icc]
    omega
  rw [hpairs, sum_product_right, sum_congr rfl fun q _ => htel_p i q, htel_q]

/-- **Interval decomposition**, Pfaffian form: `Pf(K) = F_n(α(K))`. -/
theorem interval_decomposition_pfaffian {A : Type*} [CommRing A] (n : ℕ) (K : Matrix ℕ ℕ A) :
    pfaffian (Icc 1 n) K = aeval (fun J : intervals n => alpha n K J) (intervalPfaffian n) := by
  -- `K` is the matrix of `F_n` evaluated at `a = α(K)`: the two agree on the entries `i < j`
  -- of `[n]`, which are the only entries the Pfaffian reads.
  have hentry : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i < j →
      K i j = (intervalMatrix n).map (aeval fun J : intervals n => alpha n K J) i j := by
    intro i hi j hj hij
    rw [mem_Icc] at hi hj
    rw [interval_decomposition n K hi.1 hij hj.2, Matrix.map_apply, intervalMatrix,
      Matrix.of_apply, map_sum]
    simp only [aeval_X]
    rw [sum_filter, sum_filter]
    exact (sum_coe_sort (intervals n) fun J =>
      if i ∈ Icc J.1 J.2 ∧ j ∈ Icc J.1 J.2 then alpha n K J else 0).symm
  -- Hence `Pf(K) = F_n(α(K))`, by the evaluation lemma for the ring hom `aeval α(K)`.
  have heval := map_pfaffian (aeval fun J : intervals n => alpha n K J).toRingHom
    (Icc 1 n) (intervalMatrix n)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at heval
  rw [pfaffian_congr hentry, intervalPfaffian, heval]

/-- **Coefficient positivity**, homogeneity: `F_n` is homogeneous of degree `n / 2`. -/
private theorem intervalPfaffian_isHomogeneous (n : ℕ) : (intervalPfaffian n).IsHomogeneous (n / 2) := by
  -- Every entry of the matrix is a `ℤ`-linear form in the `a_J`,
  have hentry : ∀ i j, (intervalMatrix n i j).IsHomogeneous 1 := fun i j =>
    IsHomogeneous.sum _ _ _ fun J _ => isHomogeneous_X ℤ J
  -- and every term of the matching expansion is a product of `n/2` entries.
  refine IsHomogeneous.sum _ _ _ fun M hM => ?_
  have hcard : #M = n / 2 := by
    have := PerfectMatching.two_mul_card hM
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    omega
  have hsign : ((-1 : MvPolynomial (intervals n) ℤ) ^ crossings M).IsHomogeneous 0 := by
    simpa using ((isHomogeneous_C (intervals n) (1 : ℤ)).neg).pow (crossings M)
  have hprod := IsHomogeneous.prod M (fun e => intervalMatrix n e.1 e.2) (fun _ => 1)
    fun e _ => hentry e.1 e.2
  simpa [hcard] using hsign.mul hprod

/-! ### Bookkeeping: polynomials with nonnegative coefficients -/

/-- The integer polynomials with nonnegative coefficients form a subsemiring. -/
private def nonnegCoeffs (σ : Type*) : Subsemiring (MvPolynomial σ ℤ) where
  carrier := {p | ∀ m, 0 ≤ p.coeff m}
  mul_mem' := by
    intro p q hp hq m
    classical
    rw [coeff_mul]
    exact sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)
  one_mem' := by
    intro m
    classical
    rw [coeff_one]
    split_ifs <;> norm_num
  add_mem' := by
    intro p q hp hq m
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    exact add_nonneg (hp m) (hq m)
  zero_mem' := by
    intro m
    simp

private theorem X_mem_nonnegCoeffs {σ : Type*} (i : σ) : (X i : MvPolynomial σ ℤ) ∈ nonnegCoeffs σ := by
  intro m
  classical
  rw [coeff_X]
  split_ifs <;> norm_num

/-- A sum of variables has nonnegative coefficients. -/
private theorem sum_X_mem_nonnegCoeffs {σ : Type*} (s : Finset σ) :
    ∑ i ∈ s, (X i : MvPolynomial σ ℤ) ∈ nonnegCoeffs σ :=
  sum_mem fun i _ => X_mem_nonnegCoeffs i

/-- Substituting polynomials with nonnegative coefficients into one with nonnegative
coefficients gives a polynomial with nonnegative coefficients. -/
private theorem aeval_mem_nonnegCoeffs {σ τ : Type*} {b : τ → MvPolynomial σ ℤ}
    (hb : ∀ i, b i ∈ nonnegCoeffs σ) {p : MvPolynomial τ ℤ} (hp : p ∈ nonnegCoeffs τ) :
    aeval b p ∈ nonnegCoeffs σ := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun d _ => mul_mem ?_ (prod_mem fun i _ => pow_mem (hb i) _)
  intro m
  classical
  rw [algebraMap_eq, coeff_C]
  split_ifs
  · exact hp d
  · exact le_rfl

/-- `A^T`: the matrix of `F_n` with `a_J := 0` for `J ∉ T`. Its Pfaffian is `F^T`. -/
private noncomputable def restrictedMatrix (n : ℕ) (T : Finset (intervals n)) :
    Matrix ℕ ℕ (MvPolynomial (intervals n) ℤ) :=
  Matrix.of fun i j => ∑ J ∈ T with i ∈ Icc J.1.1 J.1.2 ∧ j ∈ Icc J.1.1 J.1.2, X J

/-- Setting the variables outside `T` to `0` does not change the coefficients of monomials
supported in `T`. -/
private theorem coeff_aeval_restrict {σ : Type*} [DecidableEq σ] (T : Finset σ) (p : MvPolynomial σ ℤ)
    (μ : σ →₀ ℕ) (hμ : μ.support ⊆ T) :
    (aeval (fun i => if i ∈ T then X i else 0) p).coeff μ = p.coeff μ := by
  induction p using MvPolynomial.induction_on generalizing μ with
  | C a => simp
  | add p q hp hq =>
    rw [map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    rw [hp μ hμ, hq μ hμ]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, coeff_mul_X']
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi, coeff_mul_X']
      split_ifs with hiμ
      · exact hp _ (fun j hj => hμ (Finsupp.support_tsub hj))
      · rfl
    · rw [ite_eq_right hi, mul_zero, ite_eq_right fun h => hi (hμ h)]
      simp

/-- The coefficient of `a^μ` in `F_n` equals its coefficient in `F^S` when the support of `μ`
is contained in `S`. -/
private theorem coeff_intervalPfaffian_eq_restricted (n : ℕ) (T : Finset (intervals n))
    (μ : intervals n →₀ ℕ) (hμ : μ.support ⊆ T) :
    (intervalPfaffian n).coeff μ = (pfaffian (Icc 1 n) (restrictedMatrix n T)).coeff μ := by
  set kill : intervals n → MvPolynomial (intervals n) ℤ := fun J => if J ∈ T then X J else 0
  -- `F^S` is `F_n` with `a_J := 0` for `J ∉ S` (evaluation lemma).
  have hFT : pfaffian (Icc 1 n) (restrictedMatrix n T) = aeval kill (intervalPfaffian n) := by
    have heval := map_pfaffian (aeval kill).toRingHom (Icc 1 n) (intervalMatrix n)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at heval
    rw [intervalPfaffian, heval]
    congr 1
    funext i j
    simp only [restrictedMatrix, intervalMatrix, Matrix.map_apply, Matrix.of_apply, map_sum,
      aeval_X, kill]
    rw [sum_filter, sum_filter, ← Fintype.sum_ite_mem T]
    refine sum_congr rfl fun J _ => ?_
    split_ifs <;> rfl
  rw [hFT, coeff_aeval_restrict T _ μ hμ]

/-- Case (i): if some point `y` of `[n]` lies in no `J ∈ S`, then row `y` of `A^S` is zero and
`F^S = 0`. -/
private theorem restricted_eq_zero_of_uncovered (n : ℕ) (T : Finset (intervals n)) {y : ℕ}
    (hy : y ∈ Icc 1 n) (hunc : ∀ J ∈ T, y ∉ Icc J.1.1 J.1.2) :
    pfaffian (Icc 1 n) (restrictedMatrix n T) = 0 := by
  -- Every perfect matching uses an entry of that row, so `F^S = 0`.
  refine pfaffian_eq_zero_of_row hy (fun z _ _ => ?_) (fun z _ _ => ?_)
  · exact sum_eq_zero fun J hJ => absurd (mem_filter.1 hJ).2.1 (hunc J (mem_filter.1 hJ).1)
  · exact sum_eq_zero fun J hJ => absurd (mem_filter.1 hJ).2.2 (hunc J (mem_filter.1 hJ).1)

/-! ### An uncut gap -/

/-- Case (ii), counting cut gaps: if `2 #S ≤ n`, `n ≥ 2`, and every point of `[n]` lies in some
`J ∈ S`, then some gap `y ∈ [1, n - 1]` is cut by no `J ∈ S` (`J = [p, q]` cuts `y` iff `q = y`
or `p = y + 1`). -/
private theorem exists_uncut_gap (n : ℕ) (hn : 2 ≤ n) (T : Finset (intervals n)) (hT : 2 * #T ≤ n)
    (hcov : ∀ i ∈ Icc 1 n, ∃ J ∈ T, i ∈ Icc J.1.1 J.1.2) :
    ∃ y ∈ Icc 1 (n - 1), ∀ J ∈ T, J.1.2 ≠ y ∧ J.1.1 ≠ y + 1 := by
  by_contra hall
  push Not at hall
  -- The gaps cut by `J = [p, q]`: the gap `q` (if `q ≤ n - 1`) and the gap `p - 1` (if `p ≥ 2`).
  set cuts : intervals n → Finset ℕ := fun J => {y ∈ Icc 1 (n - 1) | J.1.2 = y ∨ J.1.1 = y + 1}
  set w : intervals n → ℕ := fun J => (if J.1.1 = 1 then 0 else 1) + (if J.1.2 = n then 0 else 1)
  have hJ : ∀ J : intervals n, 1 ≤ J.1.1 ∧ J.1.1 < J.1.2 ∧ J.1.2 ≤ n := fun J => by
    have := J.2
    simp only [intervals, mem_filter, mem_product, mem_Icc] at this
    omega
  -- Each `J` cuts at most two gaps, at most one if `p = 1` or `q = n`, none if `J = [1, n]`.
  have hcuts : ∀ J, #(cuts J) ≤ w J := by
    intro J
    obtain ⟨h1, h12, h2⟩ := hJ J
    have hsub : cuts J ⊆ (if J.1.2 = n then ∅ else {J.1.2}) ∪
        (if J.1.1 = 1 then ∅ else {J.1.1 - 1}) := by
      intro y hy
      simp only [cuts, mem_filter, mem_Icc] at hy
      split_ifs <;> simp <;> omega
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    simp only [w]
    split_ifs <;> simp [add_comm]
  -- If every gap were cut, then `n - 1 ≤ ∑_J #cuts(J)`.
  have hcover : Icc 1 (n - 1) ⊆ T.biUnion cuts := by
    intro y hy
    obtain ⟨J, hJT, hJy⟩ := hall y hy
    exact mem_biUnion.2 ⟨J, hJT, mem_filter.2 ⟨hy, by omega⟩⟩
  have hle : n - 1 ≤ ∑ J ∈ T, w J := by
    have := (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun J _ => hcuts J))
    simpa using this
  -- The point `1` lies in some `J ∈ S`, which then has `p = 1`, and the point `n` lies in some
  -- `J' ∈ S`, which has `q = n`. Hence `∑_J w(J) ≤ 2 |S| - 2`.
  obtain ⟨J₁, hJ₁, h1J₁⟩ := hcov 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
  obtain ⟨Jn, hJn, hnJn⟩ := hcov n (mem_Icc.2 ⟨by omega, le_rfl⟩)
  have hp1 : J₁.1.1 = 1 := by
    have := hJ J₁
    rw [mem_Icc] at h1J₁
    omega
  have hqn : Jn.1.2 = n := by
    have := hJ Jn
    rw [mem_Icc] at hnJn
    omega
  have hw : ∑ J ∈ T, w J + #{J ∈ T | J.1.1 = 1} + #{J ∈ T | J.1.2 = n} = 2 * #T := by
    simp only [w, sum_add_distrib, sum_ite, sum_const_zero, sum_const, smul_eq_mul, mul_one,
      zero_add]
    have h1 := card_filter_add_card_filter_not (s := T) (fun J => J.1.1 = 1)
    have h2 := card_filter_add_card_filter_not (s := T) (fun J => J.1.2 = n)
    omega
  have hA : 1 ≤ #{J ∈ T | J.1.1 = 1} := card_pos.2 ⟨J₁, mem_filter.2 ⟨hJ₁, hp1⟩⟩
  have hB : 1 ≤ #{J ∈ T | J.1.2 = n} := card_pos.2 ⟨Jn, mem_filter.2 ⟨hJn, hqn⟩⟩
  -- Hence at most `2|S| - 2 ≤ n - 2` of the `n - 1` gaps are cut.
  omega

/-- The endpoints of `φ(J ∖ {y, y + 1})` for an interval `J = [p, q]` not cut at `y`, where
`φ : [n] ∖ {y, y + 1} → [n - 2]` is the increasing bijection (`k ↦ k` for `k < y`,
`k ↦ k - 2` for `k > y + 1`). When `φ(J ∖ {y, y + 1})` has at most one point, the result has
first coordinate `≥` second, so it is not in `I_{n-2}`. -/
private def collapse (y : ℕ) (J : ℕ × ℕ) : ℕ × ℕ :=
  (if J.1 ≤ y then J.1 else J.1 - 2, if J.2 < y then J.2 else J.2 - 2)

/-- The reduced Pfaffian: if the gap `y` is cut by no `J ∈ S`, then
`F^S = s · F_{n-2}(b)`, with `s = ∑_{J ∈ S, J ∋ y} a_J` and
`b_{J'} = ∑_{J ∈ S, φ(J ∖ {y, y+1}) = J'} a_J`. -/
private theorem restricted_eq_mul_aeval {n : ℕ} (hn : 2 ≤ n) (T : Finset (intervals n)) {y : ℕ}
    (hy : y ∈ Icc 1 (n - 1)) (huncut : ∀ J ∈ T, J.1.2 ≠ y ∧ J.1.1 ≠ y + 1) :
    pfaffian (Icc 1 n) (restrictedMatrix n T) =
      (∑ J ∈ T with y ∈ Icc J.1.1 J.1.2, X J) *
        aeval (fun J' : intervals (n - 2) => ∑ J ∈ T with collapse y J.1 = J'.1, X J)
          (intervalPfaffian (n - 2)) := by
  rw [mem_Icc] at hy
  set b : intervals (n - 2) → MvPolynomial (intervals n) ℤ :=
    fun J' => ∑ J ∈ T with collapse y J.1 = J'.1, X J
  have hJ : ∀ J : intervals n, 1 ≤ J.1.1 ∧ J.1.1 < J.1.2 ∧ J.1.2 ≤ n := fun J => by
    have := J.2
    simp only [intervals, mem_filter, mem_product, mem_Icc] at this
    omega
  -- For every `J ∈ S`, `y` lies in `J` iff `y + 1` lies in `J`, so for every `z ∉ {y, y+1}`
  -- the `(y, z)` and `(y+1, z)` entries of `A^S` are the same sum. By the Twin rows lemma,
  -- `F^S = s · Pf(A^S_{[n] ∖ {y, y+1}})`.
  have htwin := pf_twin_rows n (restrictedMatrix n T) hy.1 (by omega)
    (fun z _ hz => by
      simp only [restrictedMatrix, Matrix.of_apply]
      refine sum_congr (filter_congr fun J hJT => ?_) fun _ _ => rfl
      have := hJ J
      have := huncut J hJT
      simp only [mem_Icc]
      omega)
    (fun z _ hz => by
      simp only [restrictedMatrix, Matrix.of_apply]
      refine sum_congr (filter_congr fun J hJT => ?_) fun _ _ => rfl
      have := hJ J
      have := huncut J hJT
      simp only [mem_Icc]
      omega)
  -- `s := A^S_{y,y+1} = ∑_{J ∈ S, J ∋ y} a_J`.
  have hs : restrictedMatrix n T y (y + 1) = ∑ J ∈ T with y ∈ Icc J.1.1 J.1.2, X J := by
    simp only [restrictedMatrix, Matrix.of_apply]
    refine sum_congr (filter_congr fun J hJT => ?_) fun _ _ => rfl
    have := huncut J hJT
    simp only [mem_Icc]
    omega
  rw [htwin, hs]
  congr 1
  -- The reduced Pfaffian. Let `φ` be the increasing bijection of `[n] ∖ {y, y+1}` onto
  -- `[n - 2]`; we reindex along its inverse `ψ`.
  set ψ : ℕ → ℕ := fun k => if k < y then k else k + 2 with hψ_def
  have hψ : StrictMono ψ := by
    intro a b hab
    simp only [hψ_def]
    split_ifs <;> omega
  have himage : Icc 1 n \ {y, y + 1} = (Icc 1 (n - 2)).image ψ := by
    ext x
    simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, mem_image, hψ_def]
    constructor
    · rintro ⟨hx, hxy⟩
      refine ⟨if x < y then x else x - 2, ?_, ?_⟩ <;> split_ifs <;> omega
    · rintro ⟨a, ha, rfl⟩
      split_ifs <;> omega
  rw [himage, pfaffian_image_strictMono hψ]
  -- The `(φ(i), φ(j))` entry of the reduced matrix is then `∑_{J' ∋ φ(i), φ(j)} b_{J'}`.
  have hentry : ∀ i ∈ Icc 1 (n - 2), ∀ j ∈ Icc 1 (n - 2), i < j →
      (restrictedMatrix n T).submatrix ψ ψ i j = (intervalMatrix (n - 2)).map (aeval b) i j := by
    intro i hi j hj hij
    rw [mem_Icc] at hi hj
    simp only [Matrix.submatrix_apply, restrictedMatrix, intervalMatrix, Matrix.map_apply,
      Matrix.of_apply, map_sum, aeval_X, b]
    -- For `i < j` in `[n] ∖ {y, y+1}`, `J` contains `i` and `j` iff `φ(J ∖ {y, y+1})` contains
    -- `φ(i)` and `φ(j)`; here with `ψ = φ⁻¹`, and `φ(J ∖ {y, y+1})` given by `collapse`.
    have key : ∀ J ∈ T, (ψ i ∈ Icc J.1.1 J.1.2 ∧ ψ j ∈ Icc J.1.1 J.1.2) ↔
        ∃ J' : intervals (n - 2),
          (i ∈ Icc J'.1.1 J'.1.2 ∧ j ∈ Icc J'.1.1 J'.1.2) ∧ collapse y J.1 = J'.1 := by
      intro J hJT
      have hJJ := hJ J
      have hunc := huncut J hJT
      constructor
      · intro h
        have hmem : collapse y J.1 ∈ intervals (n - 2) := by
          simp only [intervals, collapse, mem_filter, mem_product, mem_Icc]
          simp only [hψ_def, mem_Icc] at h
          split_ifs at h ⊢ <;> omega
        refine ⟨⟨collapse y J.1, hmem⟩, ?_, rfl⟩
        simp only [collapse, mem_Icc]
        simp only [hψ_def, mem_Icc] at h
        split_ifs at h ⊢ <;> omega
      · rintro ⟨J', hJ', hc⟩
        have hJ'2 := J'.2
        rw [← hc] at hJ'
        rw [← hc] at hJ'2
        simp only [intervals, collapse, mem_filter, mem_product, mem_Icc] at hJ' hJ'2 ⊢
        simp only [hψ_def]
        split_ifs at hJ' hJ'2 ⊢ <;> omega
    -- Intervals whose image has at most one point enter no entry, and each `J ∈ S` enters
    -- through the single interval `φ(J ∖ {y, y+1})`, so we exchange the two sums.
    rw [sum_filter, sum_filter]
    have hinner : ∀ J' : intervals (n - 2),
        (if i ∈ Icc J'.1.1 J'.1.2 ∧ j ∈ Icc J'.1.1 J'.1.2 then
          ∑ J ∈ T with collapse y J.1 = J'.1, (X J : MvPolynomial (intervals n) ℤ) else 0) =
        ∑ J ∈ T, if (i ∈ Icc J'.1.1 J'.1.2 ∧ j ∈ Icc J'.1.1 J'.1.2) ∧ collapse y J.1 = J'.1 then
          X J
        else 0 := by
      intro J'
      rw [sum_filter]
      by_cases h : i ∈ Icc J'.1.1 J'.1.2 ∧ j ∈ Icc J'.1.1 J'.1.2
      · simp only [h, true_and, ite_true]
      · simp only [h, false_and, ite_false, sum_const_zero]
    rw [sum_congr rfl fun J' _ => hinner J', sum_comm]
    refine sum_congr rfl fun J hJT => ?_
    rw [Fintype.sum_ite_eq_ite_exists _ (fun J' J'' h' h'' => Subtype.ext (h'.2.symm.trans h''.2))]
    exact if_congr (key J hJT) rfl rfl
  rw [pfaffian_congr hentry]
  -- So `Pf(A^S_{[n] ∖ {y, y+1}}) = F_{n−2}(b)`, by the evaluation lemma.
  have heval := map_pfaffian (aeval b).toRingHom (Icc 1 (n - 2)) (intervalMatrix (n - 2))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at heval
  rw [intervalPfaffian, heval]

/-- **Coefficient positivity**, nonnegativity: every coefficient of `F_n` is `≥ 0`. -/
theorem coeff_nonneg (n : ℕ) (m : intervals n →₀ ℕ) : 0 ≤ (intervalPfaffian n).coeff m := by
  -- Induction on `n`.
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hm : (intervalPfaffian n).coeff m = 0
  · rw [hm]
  -- Fix a monomial `a^μ` of degree `n/2` with support `S`, so `|S| ≤ n/2`.
  have hdeg : Finsupp.weight 1 m = n / 2 := intervalPfaffian_isHomogeneous n hm
  set T := m.support
  have hT : 2 * #T ≤ n := by
    have hle : #T ≤ Finsupp.weight 1 m := by
      rw [Finsupp.weight_apply, Finsupp.sum, card_eq_sum_ones]
      exact sum_le_sum fun J hJ => by
        simpa using Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hJ)
    omega
  -- The coefficient of `a^μ` in `F_n` equals its coefficient in `F^S`.
  rw [coeff_intervalPfaffian_eq_restricted n T m subset_rfl]
  -- Case (i): some point `y` of `[n]` lies in no `J ∈ S`, so `F^S = 0`.
  by_cases hcov : ∀ i ∈ Icc 1 n, ∃ J ∈ T, i ∈ Icc J.1.1 J.1.2
  swap
  · push Not at hcov
    obtain ⟨y, hy, hunc⟩ := hcov
    rw [restricted_eq_zero_of_uncovered n T hy hunc]
    simp
  -- `F_0 = 1`.
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [show (Icc 1 0 : Finset ℕ) = ∅ by decide, pfaffian_empty, coeff_one]
    split_ifs <;> norm_num
  -- Case (ii): otherwise some gap `y` is cut by no `J ∈ S` (`n = 1` is excluded by `|S| ≤ n/2`).
  have hn : 2 ≤ n := by
    by_contra h
    obtain ⟨J, hJT, -⟩ := hcov 1 (mem_Icc.2 ⟨le_rfl, hpos⟩)
    have : 1 ≤ #T := card_pos.2 ⟨J, hJT⟩
    omega
  obtain ⟨y, hy, huncut⟩ := exists_uncut_gap n hn T hT hcov
  -- `F^S = s F_{n−2}(b)` by the reduced Pfaffian.
  rw [restricted_eq_mul_aeval hn T hy huncut]
  -- By the induction hypothesis `F_{n−2}` has nonnegative integer coefficients. Each `b_{J'}` is
  -- a sum of indeterminates `a_J` (or `0`), and `s` is a sum of indeterminates, so `F^S` is a
  -- polynomial in the `a_J` with nonnegative integer coefficients.
  refine mul_mem (sum_X_mem_nonnegCoeffs _) (aeval_mem_nonnegCoeffs
    (fun J' => sum_X_mem_nonnegCoeffs _) fun m' => ih (n - 2) (by omega) m') m

end D5.S3.Combinatorics.PerfectMatchings.IntervalPfaffianPolynomial
