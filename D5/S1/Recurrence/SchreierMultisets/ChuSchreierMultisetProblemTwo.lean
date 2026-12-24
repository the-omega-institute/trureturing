/- GID: D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo
   generality: G
   mirror-B: D5/B/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff]
   utility: none
   digest: A determinant recurrence and four printed equations for Schreier multiset counts. -/

import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Linear recurrences for fixed-multiplicity Schreier multisets

Section 5 of Chu, Geng, King, Miller, Tresch and Vasseur,
[Linear Recurrences from Counting Schreier-Type Multisets](https://math.colgate.edu/~integers/aa53/aa53.pdf#page=20).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix
open Matrix Polynomial

namespace D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo

/-! ## Multisets and ordered compositions -/

def ground (s n : ℕ) : Multiset ℕ :=
  ((Finset.Icc 1 (n - 1)).val.bind fun i => Multiset.replicate s i) + {n}

/-- The distinct source submultisets containing n and satisfying the weighted Schreier bound. -/
def family (s p q n : ℕ) : Finset (Multiset ℕ) :=
  (ground s n).powerset.toFinset.filter fun F =>
    ∃ h : n ∈ F, p * F.card ≤ q * F.toFinset.min' ⟨n, Multiset.mem_toFinset.2 h⟩

/-- The source count at positive indices, extended by zero at index zero. -/
def a (s p q n : ℕ) : ℕ := if n = 0 then 0 else (family s p q n).card

private theorem mem_family {s p q n : ℕ} {F : Multiset ℕ} :
    F ∈ family s p q n ↔ F ≤ ground s n ∧ n ∈ F ∧ ∀ x ∈ F, p * F.card ≤ q * x := by
  simp only [family, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
  constructor
  · rintro ⟨hF, hn, hmin⟩
    exact ⟨hF, hn, fun x hx => hmin.trans (Nat.mul_le_mul_left q
      (F.toFinset.min'_le x (Multiset.mem_toFinset.2 hx)))⟩
  · rintro ⟨hF, hn, hall⟩
    exact ⟨hF, hn, hall _ (Multiset.mem_toFinset.1
      (F.toFinset.min'_mem ⟨n, Multiset.mem_toFinset.2 hn⟩))⟩

private theorem count_ground (s n x : ℕ) :
    (ground s n).count x = (if 1 ≤ x ∧ x < n then s else 0) + if x = n then 1 else 0 := by
  simp only [ground, Multiset.count_add, Multiset.count_bind, Multiset.count_replicate]
  change (∑ b ∈ Finset.Icc 1 (n - 1), if b = x then s else 0) + Multiset.count x {n} = _
  simp [Finset.mem_Icc, Multiset.count_singleton]
  split_ifs <;> omega

/-- The composition part associated to a multiplicity j. -/
def weight (p q : ℕ) {s : ℕ} (j : Fin (s + 1)) : ℕ := q + p * j.val

private def total (p q : ℕ) {s : ℕ} (l : List (Fin (s + 1))) : ℕ :=
  (l.map (weight p q)).sum

private theorem weight_pos {s p q : ℕ} (hq : 0 < q) (j : Fin (s + 1)) : 0 < weight p q j := by
  simp only [weight]
  omega

private theorem total_eq (p q : ℕ) {s : ℕ} (l : List (Fin (s + 1))) :
    total p q l = q * l.length + p * (l.map Fin.val).sum := by
  induction l with
  | nil => simp [total]
  | cons j l ih =>
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp only [weight, List.length_cons, Nat.mul_add, mul_one]
      ac_rfl

private def comps (s p q : ℕ) (hq : 0 < q) : ℕ → Finset (List (Fin (s + 1)))
  | 0 => {[]}
  | m + 1 => Finset.univ.biUnion fun j : Fin (s + 1) =>
      if weight p q j ≤ m + 1 then
        (comps s p q hq (m + 1 - weight p q j)).image (List.cons j)
      else ∅
termination_by m => m
decreasing_by exact Nat.sub_lt (Nat.succ_pos _) (weight_pos hq _)

private theorem mem_comps {s p q : ℕ} (hq : 0 < q) (m : ℕ) (l : List (Fin (s + 1))) :
    l ∈ comps s p q hq m ↔ total p q l = m := by
  induction m using Nat.strong_induction_on generalizing l with
  | h m ih =>
    cases m with
    | zero =>
      cases l with
      | nil => simp [comps, total]
      | cons j l =>
        have hj := weight_pos (p := p) hq j
        simp only [comps, Finset.mem_singleton, List.cons_ne_nil, false_iff]
        simp only [total, List.map_cons, List.sum_cons]
        omega
    | succ m =>
      rw [comps]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      cases l with
      | nil =>
        simp only [total, List.map_nil, List.sum_nil, Nat.zero_ne_add_one, iff_false]
        rintro ⟨i, hi⟩
        split_ifs at hi with h
        · obtain ⟨l, _, he⟩ := Finset.mem_image.mp hi
          cases he
        · exact Finset.notMem_empty _ hi
      | cons j l =>
        simp only [total, List.map_cons, List.sum_cons]
        constructor
        · rintro ⟨i, hi⟩
          split_ifs at hi with h
          · obtain ⟨l', hl', he⟩ := Finset.mem_image.mp hi
            obtain ⟨he₁, he₂⟩ := List.cons.inj he
            subst i
            subst l'
            have ht := (ih _ (Nat.sub_lt (Nat.succ_pos m) (weight_pos hq j)) l).mp hl'
            unfold total at ht
            omega
          · exact (Finset.notMem_empty _ hi).elim
        · intro he
          have hj : weight p q j ≤ m + 1 := by omega
          refine ⟨j, ?_⟩
          rw [ite_eq_left hj]
          refine Finset.mem_image.mpr ⟨l, (ih _ (Nat.sub_lt (Nat.succ_pos m)
            (weight_pos hq j)) l).mpr ?_, rfl⟩
          unfold total
          omega

/-- The number of ordered compositions of m by the weights, represented by their digits.
Positive p makes the digit-to-weight map injective. Negative indices have count zero. -/
def c (s p q : ℕ) (hq : 0 < q) (m : ℤ) : ℕ :=
  if 0 ≤ m then (comps s p q hq m.toNat).card else 0

@[simp] private theorem c_zero (s p q : ℕ) (hq : 0 < q) : c s p q hq 0 = 1 := by
  simp [c, comps]

private theorem c_recurrence (s p q : ℕ) (hq : 0 < q) {m : ℕ} (hm : 0 < m) :
    c s p q hq (m : ℤ) = ∑ j : Fin (s + 1), c s p q hq ((m : ℤ) - weight p q j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [c, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  rw [comps, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : weight p q j ≤ m + 1
    · have hz : 0 ≤ (↑(m + 1) : ℤ) - ↑(weight p q j) := by omega
      rw [ite_eq_left h, ite_eq_left hz, Finset.card_image_of_injective _ List.cons_injective]
      congr 2
      omega
    · have hz : ¬ 0 ≤ (↑(m + 1) : ℤ) - ↑(weight p q j) := by omega
      rw [ite_eq_right h, ite_eq_right hz, Finset.card_empty]
  · intro i _ j _ hij
    unfold Function.onFun
    rw [Finset.disjoint_left]
    intro l hil hjl
    dsimp only at hil hjl
    split_ifs at hil with hi
    · split_ifs at hjl with hj
      · obtain ⟨li, _, rfl⟩ := Finset.mem_image.mp hil
        obtain ⟨lj, _, h⟩ := Finset.mem_image.mp hjl
        exact hij (List.cons.inj h).1.symm
      · exact Finset.notMem_empty _ hjl
    · exact Finset.notMem_empty _ hil

private def threshold (p q k : ℕ) : ℕ := (p * k - 1) / q + 1

private theorem threshold_le_iff {p q k x : ℕ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    threshold p q k ≤ x ↔ p * k ≤ q * x := by
  have hpk := Nat.mul_pos hp hk
  unfold threshold
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hq, Nat.mul_comm x q]
  omega

private theorem threshold_slack {p q k : ℕ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    p * k ≤ q * threshold p q k ∧ q * threshold p q k < p * k + q := by
  refine ⟨(threshold_le_iff hp hq hk).mp le_rfl, ?_⟩
  have hmod := Nat.mod_lt (p * k - 1) hq
  have heq := Nat.div_add_mod (p * k - 1) q
  have hpk := Nat.mul_pos hp hk
  unfold threshold
  rw [Nat.mul_add, mul_one]
  omega

private def digit (s : ℕ) (F : Multiset ℕ) (i : ℕ) : Fin (s + 1) :=
  ⟨min s (F.count i), Nat.lt_succ_of_le (min_le_left _ _)⟩

private def encodeFrom (s : ℕ) (F : Multiset ℕ) (i L : ℕ) : List (Fin (s + 1)) :=
  (List.range' i L).map (digit s F)

private def decodeFrom {s : ℕ} (i : ℕ) : List (Fin (s + 1)) → Multiset ℕ
  | [] => 0
  | j :: l => Multiset.replicate j.val i + decodeFrom (i + 1) l

@[simp] private theorem encodeFrom_length (s : ℕ) (F : Multiset ℕ) (i L : ℕ) :
    (encodeFrom s F i L).length = L := by simp [encodeFrom]

@[simp] private theorem card_decodeFrom {s : ℕ} (i : ℕ) (l : List (Fin (s + 1))) :
    (decodeFrom i l).card = (l.map Fin.val).sum := by
  induction l generalizing i with
  | nil => simp [decodeFrom]
  | cons j l ih => simp [decodeFrom, ih]

private theorem count_decodeFrom_of_outside {s : ℕ} (i x : ℕ) (l : List (Fin (s + 1)))
    (hx : x < i ∨ i + l.length ≤ x) : (decodeFrom i l).count x = 0 := by
  induction l generalizing i with
  | nil => simp [decodeFrom]
  | cons j l ih =>
    have hxi : i ≠ x := by simp only [List.length_cons] at hx; omega
    simp only [decodeFrom, Multiset.count_add, Multiset.count_replicate, ite_eq_right hxi, zero_add]
    apply ih
    simp only [List.length_cons] at hx
    omega

private theorem count_decodeFrom_le {s : ℕ} (i x : ℕ) (l : List (Fin (s + 1))) :
    (decodeFrom i l).count x ≤ s := by
  induction l generalizing i with
  | nil => simp [decodeFrom]
  | cons j l ih =>
    simp only [decodeFrom, Multiset.count_add, Multiset.count_replicate]
    by_cases h : i = x
    · subst x
      rw [ite_eq_left rfl, count_decodeFrom_of_outside _ _ _ (Or.inl (by omega)), add_zero]
      exact Nat.le_of_lt_succ j.isLt
    · simpa [h] using ih (i + 1)

private theorem count_decode_encode {s : ℕ} (F : Multiset ℕ) (i L x : ℕ)
    (hlo : i ≤ x) (hhi : x < i + L) :
    (decodeFrom i (encodeFrom s F i L)).count x = min s (F.count x) := by
  induction L generalizing i with
  | zero => omega
  | succ L ih =>
    simp only [encodeFrom, List.range'_succ, List.map_cons, decodeFrom,
      Multiset.count_add, Multiset.count_replicate]
    by_cases h : i = x
    · subst x
      rw [ite_eq_left rfl, count_decodeFrom_of_outside _ _ _ (Or.inl (by omega)), add_zero]
      rfl
    · simpa only [ite_eq_right h, zero_add, encodeFrom] using ih (i + 1) (by omega) (by omega)

@[simp] private theorem encode_decodeFrom {s : ℕ} (i : ℕ) (l : List (Fin (s + 1))) :
    encodeFrom s (decodeFrom i l) i l.length = l := by
  induction l generalizing i with
  | nil => simp [encodeFrom]
  | cons j l ih =>
    have he (x : ℕ) (hx : x ∈ List.range' (i + 1) l.length) :
        digit s (decodeFrom i (j :: l)) x = digit s (decodeFrom (i + 1) l) x := by
      have hxi : i ≠ x := by have := List.mem_range'_1.mp hx; omega
      apply Fin.ext
      simp [digit, decodeFrom, Multiset.count_replicate, hxi]
    have hj : digit s (decodeFrom i (j :: l)) i = j := by
      apply Fin.ext
      simp [digit, decodeFrom,
        count_decodeFrom_of_outside (i + 1) i l (Or.inl (by omega)),
        min_eq_right (Nat.le_of_lt_succ j.isLt)]
    simp only [encodeFrom, List.length_cons, List.range'_succ, List.map_cons, hj]
    rw [List.map_congr_left he]
    exact congrArg (List.cons j) (ih (i + 1))

private theorem encode_add_top {s : ℕ} (F : Multiset ℕ) {i L n : ℕ} (hi : i + L ≤ n) :
    encodeFrom s (F + {n}) i L = encodeFrom s F i L := by
  unfold encodeFrom
  apply List.map_congr_left
  intro x hx
  have := List.mem_range'_1.mp hx
  have hnx : n ≠ x := by omega
  apply Fin.ext
  simp [digit, Ne.symm hnx]

private def target (s p q n : ℕ) (hq : 0 < q) : Finset ((_ : Fin q) × List (Fin (s + 1))) :=
  Finset.univ.sigma fun r => if p + r.val ≤ q * n then comps s p q hq (q * n - (p + r.val)) else ∅

private theorem mem_target {s p q n : ℕ} (hq : 0 < q) (r : Fin q) (l : List (Fin (s + 1))) :
    ⟨r, l⟩ ∈ target s p q n hq ↔ q * n = total p q l + p + r.val := by
  simp only [target, Finset.mem_sigma, Finset.mem_univ, true_and]
  split_ifs with h
  · rw [mem_comps]
    omega
  · simp only [Finset.notMem_empty, false_iff]
    omega

private theorem card_target (s p q n : ℕ) (hq : 0 < q) :
    (target s p q n hq).card = ∑ r : Fin q, c s p q hq ((q : ℤ) * n - p - r.val) := by
  rw [target, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro r _
  unfold c
  by_cases h : p + r.val ≤ q * n
  · have hz : 0 ≤ (q : ℤ) * n - p - r.val := by exact_mod_cast (show (0 : ℤ) ≤
        ((q * n : ℕ) : ℤ) - p - r.val by omega)
    rw [ite_eq_left h, ite_eq_left hz]
    congr 2
    rw [← Int.natCast_mul]
    omega
  · have hz : ¬ 0 ≤ (q : ℤ) * n - p - r.val := by rw [← Int.natCast_mul]; omega
    rw [ite_eq_right h, ite_eq_right hz, Finset.card_empty]

/-! ## The bijection with tagged compositions -/

private theorem family_count_le {s p q n x : ℕ} {F : Multiset ℕ}
    (hF : F ∈ family s p q n) :
    F.count x ≤ (if 1 ≤ x ∧ x < n then s else 0) + if x = n then 1 else 0 := by
  rw [← count_ground]
  exact Multiset.le_iff_count.mp (mem_family.mp hF).1 x

private theorem family_count_top {s p q n : ℕ} {F : Multiset ℕ}
    (hF : F ∈ family s p q n) : F.count n = 1 := by
  have h := family_count_le (x := n) hF
  have hpos := Multiset.count_pos.mpr (mem_family.mp hF).2.1
  simp at h
  omega

private theorem family_card_pos {s p q n : ℕ} {F : Multiset ℕ}
    (hF : F ∈ family s p q n) : 0 < F.card :=
  Multiset.card_pos_iff_exists_mem.mpr ⟨n, (mem_family.mp hF).2.1⟩

private theorem family_threshold_le {s p q n x : ℕ} {F : Multiset ℕ}
    (hp : 0 < p) (hq : 0 < q) (hF : F ∈ family s p q n) (hx : x ∈ F) :
    threshold p q F.card ≤ x :=
  (threshold_le_iff hp hq (family_card_pos hF)).mpr ((mem_family.mp hF).2.2 x hx)

private def encode (s p q n : ℕ) (F : Multiset ℕ) : List (Fin (s + 1)) :=
  let t := threshold p q F.card
  encodeFrom s F t (n - t)

private def decode {s : ℕ} (n : ℕ) (l : List (Fin (s + 1))) : Multiset ℕ :=
  decodeFrom (n - l.length) l + {n}

private theorem decode_encode {s p q n : ℕ} {F : Multiset ℕ}
    (hp : 0 < p) (hq : 0 < q) (hF : F ∈ family s p q n) :
    decode n (encode s p q n F) = F := by
  let t := threshold p q F.card
  have ht : t ≤ n := family_threshold_le hp hq hF (mem_family.mp hF).2.1
  have ht0 : 1 ≤ t := Nat.succ_pos _
  have hlen : (encode s p q n F).length = n - t := encodeFrom_length ..
  unfold decode
  rw [hlen, show n - (n - t) = t by omega]
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_add, Multiset.count_singleton]
  by_cases hx : x = n
  · subst x
    rw [ite_eq_left rfl, family_count_top hF,
      count_decodeFrom_of_outside _ _ _ (Or.inr (by rw [hlen]; omega))]
  · rw [ite_eq_right hx, add_zero]
    by_cases hin : t ≤ x ∧ x < n
    · change (decodeFrom t (encodeFrom s F t (n - t))).count x = F.count x
      rw [count_decode_encode F t (n - t) x hin.1 (by omega)]
      have hh := family_count_le (x := x) hF
      rw [ite_eq_left ⟨by omega, hin.2⟩, ite_eq_right hx, add_zero] at hh
      exact min_eq_right hh
    · rw [count_decodeFrom_of_outside]
      · symm
        apply Multiset.count_eq_zero.mpr
        intro hxF
        have hlo : t ≤ x := family_threshold_le hp hq hF hxF
        have hpos := Multiset.count_pos.mpr hxF
        have hle := family_count_le (x := x) hF
        have hxn : ¬ x < n := by omega
        simp only [hxn, and_false, ite_false, hx, add_zero] at hle
        exact (Nat.not_lt_of_ge hle) hpos
      · rw [hlen]
        rw [Nat.add_sub_of_le ht]
        omega

private theorem card_decode {s : ℕ} (n : ℕ) (l : List (Fin (s + 1))) :
    (decode n l).card = 1 + (l.map Fin.val).sum := by
  simp [decode, Nat.add_comm]

private def tag (p q : ℕ) (hq : 0 < q) (F : Multiset ℕ) : Fin q :=
  ⟨(q * threshold p q F.card - p * F.card) % q, Nat.mod_lt _ hq⟩

private theorem tag_val {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (F : Multiset ℕ)
    (hF : 0 < F.card) :
    (tag p q hq F).val = q * threshold p q F.card - p * F.card := by
  have h := threshold_slack hp hq hF
  exact Nat.mod_eq_of_lt (by omega)

private theorem encode_mem_target {s p q n : ℕ} {F : Multiset ℕ}
    (hp : 0 < p) (hq : 0 < q) (hF : F ∈ family s p q n) :
    ⟨tag p q hq F, encode s p q n F⟩ ∈ target s p q n hq := by
  rw [mem_target, total_eq, tag_val hp hq F (family_card_pos hF)]
  have hc := card_decode n (encode s p q n F)
  rw [decode_encode hp hq hF] at hc
  have hc' : p * F.card = p + p * ((encode s p q n F).map Fin.val).sum := by
    rw [hc, Nat.mul_add, mul_one]
  have ht := family_threshold_le hp hq hF (mem_family.mp hF).2.1
  have hs := (threshold_slack hp hq (family_card_pos hF)).1
  have hlen : (encode s p q n F).length = n - threshold p q F.card := encodeFrom_length ..
  rw [hlen, Nat.mul_sub_left_distrib]
  have hm := Nat.mul_le_mul_left q ht
  omega

private theorem target_decode_bounds {s p q n : ℕ} {r : Fin q} {l : List (Fin (s + 1))}
    (hp : 0 < p) (hq : 0 < q) (hl : ⟨r, l⟩ ∈ target s p q n hq) :
    l.length < n ∧ q * (n - l.length) = p * (decode n l).card + r.val := by
  have he := (mem_target hq r l).mp hl
  rw [total_eq] at he
  have hlt : q * l.length < q * n := by omega
  refine ⟨Nat.lt_of_mul_lt_mul_left hlt, ?_⟩
  rw [Nat.mul_sub_left_distrib, card_decode, Nat.mul_add, mul_one]
  omega

private theorem decode_mem_family {s p q n : ℕ} {r : Fin q} {l : List (Fin (s + 1))}
    (hp : 0 < p) (hq : 0 < q) (hl : ⟨r, l⟩ ∈ target s p q n hq) :
    decode n l ∈ family s p q n := by
  obtain ⟨hlen, he⟩ := target_decode_bounds hp hq hl
  rw [mem_family]
  refine ⟨Multiset.le_iff_count.mpr ?_, by simp [decode], ?_⟩
  · intro x
    rw [count_ground]
    simp only [decode, Multiset.count_add, Multiset.count_singleton]
    apply Nat.add_le_add_right
    split_ifs with hx
    · exact count_decodeFrom_le _ _ _
    · rw [count_decodeFrom_of_outside _ _ _ (by omega)]
  · intro x hx
    have hlo : n - l.length ≤ x := by
      by_contra! h
      have hxn : x ≠ n := by omega
      have hpos := Multiset.count_pos.mpr hx
      simp [decode, hxn,
        count_decodeFrom_of_outside _ _ _ (Or.inl h)] at hpos
    have hm := Nat.mul_le_mul_left q hlo
    omega

private theorem threshold_decode {s p q n : ℕ} {r : Fin q} {l : List (Fin (s + 1))}
    (hp : 0 < p) (hq : 0 < q) (hl : ⟨r, l⟩ ∈ target s p q n hq) :
    threshold p q (decode n l).card = n - l.length := by
  obtain ⟨hlen, he⟩ := target_decode_bounds hp hq hl
  have hk : 0 < (decode n l).card := by rw [card_decode]; omega
  have hlo := (threshold_le_iff hp hq hk).mpr (show
    p * (decode n l).card ≤ q * (n - l.length) by omega)
  have hhi := (threshold_slack hp hq hk).1
  have hr := r.isLt
  by_contra! h
  have hmul := Nat.mul_le_mul_left q
    (show threshold p q (decode n l).card + 1 ≤ n - l.length by omega)
  rw [Nat.mul_add, mul_one] at hmul
  omega

private theorem encode_decode {s p q n : ℕ} {r : Fin q} {l : List (Fin (s + 1))}
    (hp : 0 < p) (hq : 0 < q) (hl : ⟨r, l⟩ ∈ target s p q n hq) :
    encode s p q n (decode n l) = l := by
  have hlen := (target_decode_bounds hp hq hl).1
  simp only [encode]
  rw [threshold_decode hp hq hl, show n - (n - l.length) = l.length by omega]
  unfold decode
  rw [encode_add_top _ (by omega), encode_decodeFrom]

private theorem tag_decode {s p q n : ℕ} {r : Fin q} {l : List (Fin (s + 1))}
    (hp : 0 < p) (hq : 0 < q) (hl : ⟨r, l⟩ ∈ target s p q n hq) :
    tag p q hq (decode n l) = r := by
  apply Fin.ext
  rw [tag_val hp hq _ (family_card_pos (decode_mem_family hp hq hl)), threshold_decode hp hq hl]
  have he := (target_decode_bounds hp hq hl).2
  omega

/-- A submultiset corresponds to its ordered multiplicities and the slack in its ceiling bound. -/
private def familyEquiv (s p q n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ↥(family s p q n) ≃ ↥(target s p q n hq) where
  toFun F := ⟨⟨tag p q hq F.val, encode s p q n F.val⟩, encode_mem_target hp hq F.prop⟩
  invFun z := ⟨decode n z.val.2, decode_mem_family hp hq (Sigma.eta z.val ▸ z.prop)⟩
  left_inv F := Subtype.ext (decode_encode hp hq F.prop)
  right_inv := by
    rintro ⟨⟨r, l⟩, hl⟩
    apply Subtype.ext
    change ⟨tag p q hq (decode n l), encode s p q n (decode n l)⟩ =
      (⟨r, l⟩ : (_ : Fin q) × List (Fin (s + 1)))
    rw [tag_decode hp hq hl, encode_decode hp hq hl]

private theorem a_eq_comps (s p q n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    a s p q n = ∑ r : Fin q, c s p q hq ((q : ℤ) * n - p - r.val) := by
  rw [← card_target]
  by_cases hn : n = 0
  · subst n
    simp only [a, ite_true, target, Finset.card_sigma, Nat.mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    rw [ite_eq_right (by omega), Finset.card_empty]
  · rw [a, ite_eq_right hn]
    simpa only [Fintype.card_coe] using Fintype.card_congr (familyEquiv s p q n hp hq)

/-! ## Coefficient extraction -/

private theorem coe_ps_sub (P Q : ℤ[X]) :
    ((P - Q : ℤ[X]) : PowerSeries ℤ) = (P : PowerSeries ℤ) - (Q : PowerSeries ℤ) :=
  map_sub Polynomial.coeToPowerSeries.ringHom P Q

private theorem coe_ps_sum {ι : Type*} (t : Finset ι) (f : ι → ℤ[X]) :
    ((∑ i ∈ t, f i : ℤ[X]) : PowerSeries ℤ) = ∑ i ∈ t, (f i : PowerSeries ℤ) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f t

private noncomputable def B (s p q : ℕ) : ℤ[X] :=
  1 - ∑ j : Fin (s + 1), X ^ weight p q j

private noncomputable def V (q : ℕ) : ℤ[X] :=
  ∑ r : Fin q, X ^ r.val

private noncomputable def Cseries (s p q : ℕ) (hq : 0 < q) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (c s p q hq (m : ℤ) : ℤ)

private noncomputable def icoeff (F : PowerSeries ℤ) (m : ℤ) : ℤ :=
  if 0 ≤ m then PowerSeries.coeff m.toNat F else 0

private theorem icoeff_nat (F : PowerSeries ℤ) (m : ℕ) :
    icoeff F (m : ℤ) = PowerSeries.coeff m F := by
  simp [icoeff]

private theorem icoeff_X_pow_mul (F : PowerSeries ℤ) (m : ℤ) (w : ℕ) :
    icoeff (PowerSeries.X ^ w * F) m = icoeff F (m - w) := by
  by_cases hm : 0 ≤ m
  · rw [icoeff, ite_eq_left hm, PowerSeries.coeff_X_pow_mul']
    by_cases hw : w ≤ m.toNat
    · have hsub : 0 ≤ m - ↑w := by omega
      rw [ite_eq_left hw, icoeff, ite_eq_left hsub]
      rw [Int.toNat_sub']
    · have hsub : ¬ 0 ≤ m - ↑w := by omega
      rw [ite_eq_right hw, icoeff, ite_eq_right hsub]
  · rw [icoeff, ite_eq_right hm, icoeff, ite_eq_right (by omega)]

private theorem icoeff_sum {ι : Type*} (t : Finset ι) (f : ι → PowerSeries ℤ) (m : ℤ) :
    icoeff (∑ i ∈ t, f i) m = ∑ i ∈ t, icoeff (f i) m := by
  by_cases h : 0 ≤ m <;> simp [icoeff, h]

private theorem icoeff_C_mul (F : PowerSeries ℤ) (m z : ℤ) :
    icoeff (PowerSeries.C z * F) m = z * icoeff F m := by
  by_cases h : 0 ≤ m <;> simp [icoeff, h]

private theorem icoeff_Cseries (s p q : ℕ) (hq : 0 < q) (m : ℤ) :
    icoeff (Cseries s p q hq) m = (c s p q hq m : ℤ) := by
  by_cases h : 0 ≤ m
  · have hm : (m.toNat : ℤ) = m := Int.toNat_of_nonneg h
    rw [icoeff, ite_eq_left h, Cseries, PowerSeries.coeff_mk, hm]
  · simp [icoeff, h, c]

private theorem B_mul_Cseries (s p q : ℕ) (hq : 0 < q) :
    ((B s p q : ℤ[X]) : PowerSeries ℤ) * Cseries s p q hq = 1 := by
  ext m
  simp only [B, coe_ps_sub, coe_ps_sum,
    Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
    sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
  simp_rw [← icoeff_nat, icoeff_X_pow_mul, icoeff_Cseries]
  by_cases hm : m = 0
  · subst m
    simp only [c_zero, Nat.cast_one, Nat.cast_zero, zero_sub]
    have hz (j : Fin (s + 1)) : c s p q hq (-↑(weight p q j)) = 0 := by
      have hw := weight_pos (p := p) hq j
      unfold c
      rw [ite_eq_right (by omega)]
    simp [hz, icoeff]
  · rw [show icoeff (1 : PowerSeries ℤ) (m : ℤ) = 0 by simp [icoeff_nat, hm]]
    exact sub_eq_zero.mpr (by exact_mod_cast c_recurrence s p q hq (Nat.pos_of_ne_zero hm))

private theorem a_eq_icoeff (s p q n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (a s p q n : ℤ) = icoeff ((V q : PowerSeries ℤ) * Cseries s p q hq) ((q : ℤ) * n - p) := by
  simp only [a_eq_comps s p q n hp hq, Nat.cast_sum, V, coe_ps_sum,
    Polynomial.coe_pow, Polynomial.coe_X, Finset.sum_mul, icoeff_sum,
    icoeff_X_pow_mul, icoeff_Cseries]

private noncomputable def lagPolynomial (q k : ℕ) (g : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.C (g i) * X ^ (q * i)

private theorem recurrence_of_certificate {s p q k n : ℕ} {g : ℕ → ℤ} {E : ℤ[X]}
    (hp : 0 < p) (hq : 0 < q) (hkn : k ≤ n) (hpn : p ≤ q * n)
    (hcert : lagPolynomial q k g * V q = B s p q * E)
    (hdeg : E.natDegree < q * n - p) :
    ∑ i ∈ Finset.range (k + 1), g i * (a s p q (n - i) : ℤ) = 0 := by
  let F : PowerSeries ℤ := (V q : PowerSeries ℤ) * Cseries s p q hq
  have heq : (lagPolynomial q k g : PowerSeries ℤ) * F = (E : PowerSeries ℤ) := by
    have hh := congrArg (fun R : ℤ[X] => (R : PowerSeries ℤ)) hcert
    simp only [Polynomial.coe_mul] at hh
    dsimp only [F]
    rw [← mul_assoc, hh, mul_comm (B s p q : PowerSeries ℤ), mul_assoc, B_mul_Cseries, mul_one]
  have hcast : ((q * n - p : ℕ) : ℤ) = (q : ℤ) * n - p := by
    rw [Nat.cast_sub hpn, Nat.cast_mul]
  have hz : icoeff (E : PowerSeries ℤ) ((q : ℤ) * n - p) = 0 := by
    rw [← hcast, icoeff_nat, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  rw [← heq, lagPolynomial] at hz
  simp only [coe_ps_sum, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, Finset.sum_mul, mul_assoc,
    icoeff_sum, icoeff_C_mul, icoeff_X_pow_mul] at hz
  rw [← hz]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by
    have := Finset.mem_range.mp hi
    omega
  rw [a_eq_icoeff s p q (n - i) hp hq]
  congr 2
  rw [Nat.cast_sub hin, Nat.cast_mul]
  ring

/-! ## The determinant recurrence -/

/-- The dimension of the companion matrix and the upper bound on recurrence order. -/
def order (s p q : ℕ) : ℕ := q + p * s

private theorem weight_le_order {s p q : ℕ} (j : Fin (s + 1)) :
    weight p q j ≤ order s p q :=
  Nat.add_le_add_left (Nat.mul_le_mul_left p (Nat.le_of_lt_succ j.isLt)) q

private def column {s p q : ℕ} (hq : 0 < q) (j : Fin (s + 1)) : Fin (order s p q) :=
  ⟨weight p q j - 1, by have := weight_le_order (p := p) (q := q) j
                        have := weight_pos (p := p) hq j
                        omega⟩

private theorem column_succ {s p q : ℕ} (hq : 0 < q) (j : Fin (s + 1)) :
    (column (p := p) hq j).val + 1 = weight p q j := by
  have := weight_pos (p := p) hq j
  change weight p q j - 1 + 1 = weight p q j
  omega

private theorem weight_inj {s p q : ℕ} (hp : 0 < p) : Function.Injective (@weight p q s) := by
  intro i j h
  apply Fin.ext
  simp only [weight, Nat.add_left_cancel_iff] at h
  exact Nat.eq_of_mul_eq_mul_left hp h

/-- The integer companion matrix. Its first row selects the weights and its subdiagonal is one. -/
def companion (s p q : ℕ) : Matrix (Fin (order s p q)) (Fin (order s p q)) ℤ :=
  fun i j => if i.val = 0 then
    if ∃ k : Fin (s + 1), j.val + 1 = weight p q k then 1 else 0
  else if i.val = j.val + 1 then 1 else 0

private theorem top_entry (s p q : ℕ) (hp : 0 < p) (j : Fin (order s p q)) :
    (if ∃ k : Fin (s + 1), j.val + 1 = weight p q k then (1 : ℤ) else 0) =
      ∑ k : Fin (s + 1), if j.val + 1 = weight p q k then (1 : ℤ) else 0 := by
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k, ite_eq_left hk]
    · intro l _ hl
      apply ite_eq_right
      intro he
      exact hl (weight_inj hp (he.symm.trans hk))
    · simp
  · symm
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (fun hk => h ⟨k, hk⟩)

private theorem top_mul (s p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ j : Fin (order s p q),
      Polynomial.C (if ∃ k : Fin (s + 1), j.val + 1 = weight p q k then (1 : ℤ) else 0)
        * (X : ℤ[X]) ^ (j.val + 1)) = ∑ k : Fin (s + 1), X ^ weight p q k := by
  simp only [top_entry s p q hp, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (column hq k)]
  · rw [column_succ hq k, ite_eq_left rfl, map_one, one_mul]
  · intro j _ hj
    have hne : j.val + 1 ≠ weight p q k := by
      rw [← column_succ (p := p) hq k]
      exact fun h => hj (Fin.ext (Nat.add_right_cancel h))
    rw [ite_eq_right hne, map_zero, zero_mul]
  · simp

private theorem companion_identity (s p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    let T := (X : ℤ[X]) • (companion s p q).map Polynomial.C
    let u : Fin (order s p q) → ℤ[X] := fun i => X ^ i.val
    let e : Fin (order s p q) → ℤ[X] := fun i => if i.val = 0 then 1 else 0
    (1 - T) *ᵥ u = B s p q • e := by
  intro T u e
  funext i
  rw [sub_mulVec, one_mulVec]
  change u i - (T *ᵥ u) i = B s p q * e i
  have hs : (T *ᵥ u) i = ∑ j : Fin (order s p q),
      Polynomial.C (companion s p q i j) * X ^ (j.val + 1) := by
    simp only [T, u, mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, pow_succ]
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  rw [hs]
  dsimp only [u, e]
  by_cases hi : i.val = 0
  · simp only [companion, hi, ite_true, pow_zero, mul_one]
    rw [top_mul s p q hp hq, B]
  · simp only [companion, hi, ite_false, mul_zero]
    let j₀ : Fin (order s p q) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hj₀ : j₀.val + 1 = i.val := by dsimp [j₀]; omega
    rw [Finset.sum_eq_single j₀]
    · rw [hj₀, ite_eq_left rfl, map_one, one_mul, sub_self]
    · intro j _ hj
      have hne : i.val ≠ j.val + 1 := by
        rw [← hj₀]
        exact fun h => hj (Fin.ext (Nat.add_right_cancel h).symm)
      rw [ite_eq_right hne, map_zero, zero_mul]
    · simp

/-- The polynomial det(I - X M^q), where M is the companion matrix. -/
noncomputable def D (s p q : ℕ) : ℤ[X] :=
  ((companion s p q) ^ q).charpolyRev

private theorem D_eq_det (s p q : ℕ) :
    D s p q = Matrix.det (1 - (X : ℤ[X]) • ((companion s p q) ^ q).map Polynomial.C) :=
  rfl

private theorem D_coeff_zero (s p q : ℕ) : (D s p q).coeff 0 = 1 := by
  simpa only [D, ← Polynomial.coeff_zero_eq_eval_zero] using
    (Matrix.eval_charpolyRev (M := (companion s p q) ^ q))

private theorem D_degree (s p q : ℕ) : (D s p q).natDegree ≤ order s p q := by
  unfold D
  rw [← Matrix.reverse_charpoly]
  exact (Polynomial.reverse_natDegree_le _).trans
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])

private theorem D_substitution (s p q : ℕ) :
    (D s p q).comp (X ^ q) =
      det (1 - ((X : ℤ[X]) • (companion s p q).map Polynomial.C) ^ q) := by
  rw [D_eq_det, ← Polynomial.coe_compRingHom_apply, RingHom.map_det, smul_pow,
    ← Matrix.map_pow (f := Polynomial.C)]
  congr 1
  ext i j
  by_cases hij : i = j <;>
    simp [hij, smul_eq_mul]

private theorem B_dvd_D (s p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    B s p q ∣ (D s p q).comp (X ^ q) := by
  let T := (X : ℤ[X]) • (companion s p q).map Polynomial.C
  let u : Fin (order s p q) → ℤ[X] := fun i => X ^ i.val
  let e : Fin (order s p q) → ℤ[X] := fun i => if i.val = 0 then 1 else 0
  let S := ∑ i ∈ Finset.range q, T ^ i
  let A := 1 - T ^ q
  let z : Fin (order s p q) := ⟨0, by unfold order; omega⟩
  have hgeom : S * (1 - T) = A := geom_sum_mul_neg T q
  have hvec : (1 - T) *ᵥ u = B s p q • e := companion_identity s p q hp hq
  have hA : A *ᵥ u = B s p q • (S *ᵥ e) := by
    rw [← hgeom, ← mulVec_mulVec, hvec, mulVec_smul]
  have hdet : A.det • u = B s p q • (A.adjugate *ᵥ (S *ᵥ e)) := by
    rw [← one_mulVec u, ← smul_mulVec, ← adjugate_mul, ← mulVec_mulVec, hA, mulVec_smul]
  refine ⟨(A.adjugate *ᵥ (S *ᵥ e)) z, ?_⟩
  rw [D_substitution]
  change A.det = _
  simpa [u, z, smul_eq_mul] using congrFun hdet z

private theorem B_degree (s p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (B s p q).natDegree = order s p q := by
  have hd : 0 < order s p q := by unfold order; omega
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold B
    refine (natDegree_sub_le_of_le (m := order s p q) (n := order s p q) ?_ ?_).trans_eq
      (max_self _)
    · simp
    · apply natDegree_sum_le_of_forall_le
      intro j _
      simpa using weight_le_order (p := p) (q := q) j
  · unfold B
    rw [coeff_sub, coeff_one, ite_eq_right hd.ne']
    simp only [Polynomial.finsetSum_coeff, coeff_X_pow]
    rw [Finset.sum_eq_single (Fin.last s)]
    · simp [weight, order]
    · intro j _ hj
      have he : order s p q ≠ weight p q j := by
        intro he
        apply hj
        exact weight_inj hp (he.symm.trans (show order s p q = weight p q (Fin.last s) from rfl))
      exact ite_eq_right he
    · simp

private theorem lag_of_coeff (q k : ℕ) (P : ℤ[X]) (hP : P.natDegree ≤ k) :
    lagPolynomial q k P.coeff = P.comp (X ^ q) := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < k + 1 by omega)]
  rw [← Polynomial.coe_compRingHom_apply, map_sum]
  unfold lagPolynomial
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_pow, Polynomial.coe_compRingHom_apply, Polynomial.C_comp,
    Polynomial.X_comp, pow_mul]

private theorem determinant_recurrence (s p q : ℕ) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) :
    (D s p q).coeff 0 = 1 ∧
      (D s p q).natDegree ≤ order s p q ∧
      ∀ n : ℕ, order s p q ≤ n →
        (a s p q n : ℤ) =
          -∑ i ∈ Finset.Icc 1 (order s p q), (D s p q).coeff i * (a s p q (n - i) : ℤ) := by
  refine ⟨D_coeff_zero s p q, D_degree s p q, ?_⟩
  intro n hn
  obtain ⟨E, hE⟩ := B_dvd_D s p q hp hq
  have hEc : E ≠ 0 := by
    intro hz
    have hd := congrArg (fun P : ℤ[X] => P.eval 0) hE
    simp [hz, Polynomial.eval_comp, Nat.ne_of_gt hq, D] at hd
  have hB : B s p q ≠ 0 := by
    intro h
    have hb := B_degree s p q hp hq
    simp only [h, natDegree_zero, order] at hb
    omega
  have hdeg : E.natDegree + order s p q ≤ q * order s p q := by
    calc
      E.natDegree + order s p q = ((D s p q).comp (X ^ q)).natDegree := by
        rw [hE, natDegree_mul hB hEc, B_degree s p q hp hq, Nat.add_comm]
      _ ≤ q * order s p q := by
        have hh := Polynomial.natDegree_comp_le (p := D s p q) (q := (X : ℤ[X]) ^ q)
        rw [natDegree_X_pow] at hh
        exact hh.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left q (D_degree s p q))
  have hv : (V q).natDegree ≤ q - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro r _
    simpa using (show r.val ≤ q - 1 by have := r.isLt; omega)
  have hqdn := Nat.mul_le_mul_left q hn
  have hps : p ≤ p * s := by simpa using Nat.mul_le_mul_left p hs
  have hnq : n ≤ q * n := by simpa using Nat.mul_le_mul_right n hq
  have hpn : p ≤ q * n := by unfold order at hn; omega
  have hVE : (E * V q).natDegree < q * n - p := by
    have h := natDegree_mul_le (p := E) (q := V q)
    unfold order at hdeg hqdn
    omega
  have hc : lagPolynomial q (order s p q) (D s p q).coeff * V q =
      B s p q * (E * V q) := by
    rw [lag_of_coeff q _ _ (D_degree s p q), hE, mul_assoc]
  have hz := recurrence_of_certificate hp hq hn hpn hc hVE
  rw [Nat.range_succ_eq_Icc_zero,
    ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le (order s p q)),
    Finset.sum_insert (by simp), D_coeff_zero, one_mul, Nat.sub_zero] at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem a_eq_family_card {s p q n : ℕ} (hn : 0 < n) :
    a s p q n = (family s p q n).card := by
  simp [a, hn.ne']

/-- Problem 2, with the determinant denominator and the full initial-value law.
The source-cardinality recurrence uses only positive indices. The zero extension
also satisfies the recurrence at the determinant order. -/
theorem problem2_positive (s p q : ℕ) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) :
    let d := order s p q
    let P := D s p q
    P = Matrix.det (1 - (X : ℤ[X]) • ((companion s p q) ^ q).map Polynomial.C) ∧
    P.coeff 0 = 1 ∧ P.natDegree ≤ d ∧
    (∀ n : ℕ, d < n →
      ((family s p q n).card : ℤ) =
        -∑ i ∈ Finset.Icc 1 d, P.coeff i * ((family s p q (n - i)).card : ℤ)) ∧
    a s p q 0 = 0 ∧
    ((a s p q d : ℤ) = -∑ i ∈ Finset.Icc 1 d, P.coeff i * (a s p q (d - i) : ℤ)) ∧
    (∀ n : ℕ, a s p q n = ∑ r : Fin q, c s p q hq ((q : ℤ) * n - p - r.val)) ∧
    c s p q hq 0 = 1 ∧
    (∀ m : ℤ, m < 0 → c s p q hq m = 0) ∧
    (∀ m : ℕ, 0 < m →
      c s p q hq (m : ℤ) = ∑ j : Fin (s + 1), c s p q hq ((m : ℤ) - weight p q j)) := by
  dsimp only
  obtain ⟨h0, hdeg, hrec⟩ := determinant_recurrence s p q hs hp hq
  refine ⟨D_eq_det s p q, h0, hdeg, ?_, by simp [a], hrec _ le_rfl,
    fun n => a_eq_comps s p q n hp hq, c_zero s p q hq, ?_,
    fun _ hm => c_recurrence s p q hq hm⟩
  · intro n hn
    rw [← a_eq_family_card (by unfold order at hn; omega : 0 < n)]
    refine (hrec n (Nat.le_of_lt hn)).trans (congrArg Neg.neg ?_)
    apply Finset.sum_congr rfl
    intro i hi
    have hii := (Finset.mem_Icc.mp hi).2
    rw [a_eq_family_card (by omega : 0 < n - i)]
  · intro m hm
    simp [c, hm.not_ge]

/-! ## The four printed recurrences -/

private def item2Coeffs (i : ℕ) : ℤ := ([1, -3, 3, -4, 2, -1] : List ℤ)[i]?.getD 0

private noncomputable def item2Quotient : ℤ[X] :=
  1 + X + X ^ 2 - Polynomial.C (2 : ℤ) * X ^ 3 - X ^ 4 + Polynomial.C (3 : ℤ) * X ^ 6 + X ^ 7 -
    Polynomial.C (2 : ℤ) * X ^ 9 + X ^ 12

private theorem item2Certificate :
    lagPolynomial 3 5 item2Coeffs * V 3 = B 2 1 3 * item2Quotient := by
  norm_num [lagPolynomial, item2Coeffs, item2Quotient, B, V, weight,
    Finset.sum_range_succ, Fin.sum_univ_succ]
  ring

/-- The printed recurrence in Section 5, item 2, at positive source indices. -/
theorem item2_positive (n : ℕ) (hn : 6 ≤ n) :
    let A (m : ℕ) := ((family 2 1 3 m).card : ℤ)
    A n = 3 * A (n - 1) - 3 * A (n - 2) + 4 * A (n - 3) - 2 * A (n - 4) + A (n - 5) := by
  dsimp only
  have hd : item2Quotient.natDegree ≤ 12 := by
    unfold item2Quotient
    compute_degree!
  have hz := recurrence_of_certificate (n := n) (by decide : 0 < 1)
    (by decide : 0 < 3) (by omega) (by omega : 1 ≤ 3 * n) item2Certificate
    (by omega : item2Quotient.natDegree < 3 * n - 1)
  norm_num [Finset.sum_range_succ, item2Coeffs] at hz
  simp only [a_eq_family_card (by omega : 0 < n), a_eq_family_card (by omega : 0 < n - 1),
    a_eq_family_card (by omega : 0 < n - 2), a_eq_family_card (by omega : 0 < n - 3),
    a_eq_family_card (by omega : 0 < n - 4), a_eq_family_card (by omega : 0 < n - 5)] at hz
  linarith only [hz]

private def item3Coeffs (i : ℕ) : ℤ := ([1, -3, 3, -3, -2, -1] : List ℤ)[i]?.getD 0

private noncomputable def item3Quotient : ℤ[X] :=
  1 + X + X ^ 2 + X ^ 3 - Polynomial.C (2 : ℤ) * X ^ 4 - X ^ 5 + Polynomial.C (3 : ℤ) * X ^ 8 + X ^
    9 + Polynomial.C (2 : ℤ) * X ^ 11 + X ^ 13 + X ^ 14 + X ^ 17

private theorem item3Certificate :
    lagPolynomial 4 5 item3Coeffs * V 4 = B 2 1 4 * item3Quotient := by
  norm_num [lagPolynomial, item3Coeffs, item3Quotient, B, V, weight,
    Finset.sum_range_succ, Fin.sum_univ_succ]
  ring

/-- The printed recurrence in Section 5, item 3, at positive source indices. -/
theorem item3_positive (n : ℕ) (hn : 6 ≤ n) :
    let A (m : ℕ) := ((family 2 1 4 m).card : ℤ)
    A n = 3 * A (n - 1) - 3 * A (n - 2) + 3 * A (n - 3) + 2 * A (n - 4) + A (n - 5) := by
  dsimp only
  have hd : item3Quotient.natDegree ≤ 17 := by
    unfold item3Quotient
    compute_degree!
  have hz := recurrence_of_certificate (n := n) (by decide : 0 < 1)
    (by decide : 0 < 4) (by omega) (by omega : 1 ≤ 4 * n) item3Certificate
    (by omega : item3Quotient.natDegree < 4 * n - 1)
  norm_num [Finset.sum_range_succ, item3Coeffs] at hz
  simp only [a_eq_family_card (by omega : 0 < n), a_eq_family_card (by omega : 0 < n - 1),
    a_eq_family_card (by omega : 0 < n - 2), a_eq_family_card (by omega : 0 < n - 3),
    a_eq_family_card (by omega : 0 < n - 4), a_eq_family_card (by omega : 0 < n - 5)] at hz
  linarith only [hz]

private def item4Coeffs (i : ℕ) : ℤ := ([1, -5, 10, -10, 0, 4, -1, -1] : List ℤ)[i]?.getD 0

private noncomputable def item4Quotient : ℤ[X] :=
  1 + X + X ^ 2 + X ^ 3 + X ^ 4 - Polynomial.C (4 : ℤ) * X ^ 5 - Polynomial.C (3 : ℤ) * X ^ 6 -
    Polynomial.C (2 : ℤ) * X ^ 7 - Polynomial.C (2 : ℤ) * X ^ 8 - Polynomial.C (2 : ℤ) * X ^ 9 +
    Polynomial.C (8 : ℤ) * X ^ 10 + Polynomial.C (4 : ℤ) * X ^ 11 + X ^ 12 + Polynomial.C (3 : ℤ) *
    X ^ 13 + Polynomial.C (4 : ℤ) * X ^ 14 - Polynomial.C (6 : ℤ) * X ^ 15 + Polynomial.C (3 : ℤ) *
    X ^ 17 - Polynomial.C (2 : ℤ) * X ^ 18 - Polynomial.C (2 : ℤ) * X ^ 19 + X ^ 20 - Polynomial.C
    (2 : ℤ) * X ^ 21 - Polynomial.C (3 : ℤ) * X ^ 22 + X ^ 23 - X ^ 24 + X ^ 25 + X ^ 26 + X ^ 29 +
    X ^ 32

private theorem item4Certificate :
    lagPolynomial 5 7 item4Coeffs * V 5 = B 2 1 5 * item4Quotient := by
  norm_num [lagPolynomial, item4Coeffs, item4Quotient, B, V, weight,
    Finset.sum_range_succ, Fin.sum_univ_succ]
  ring

/-- The printed recurrence in Section 5, item 4, at positive source indices. -/
theorem item4_positive (n : ℕ) (hn : 8 ≤ n) :
    let A (m : ℕ) := ((family 2 1 5 m).card : ℤ)
    A n = 5 * A (n - 1) - 10 * A (n - 2) + 10 * A (n - 3) - 4 * A (n - 5) +
      A (n - 6) + A (n - 7) := by
  dsimp only
  have hd : item4Quotient.natDegree ≤ 32 := by
    unfold item4Quotient
    compute_degree!
  have hz := recurrence_of_certificate (n := n) (by decide : 0 < 1)
    (by decide : 0 < 5) (by omega) (by omega : 1 ≤ 5 * n) item4Certificate
    (by omega : item4Quotient.natDegree < 5 * n - 1)
  norm_num [Finset.sum_range_succ, item4Coeffs] at hz
  simp only [a_eq_family_card (by omega : 0 < n), a_eq_family_card (by omega : 0 < n - 1),
    a_eq_family_card (by omega : 0 < n - 2), a_eq_family_card (by omega : 0 < n - 3),
    a_eq_family_card (by omega : 0 < n - 5), a_eq_family_card (by omega : 0 < n - 6),
    a_eq_family_card (by omega : 0 < n - 7)] at hz
  linarith only [hz]

private def item5Coeffs (i : ℕ) : ℤ := ([1, -1, 0, 0, -2, -1, -1, -1] : List ℤ)[i]?.getD 0

private noncomputable def item5Quotient : ℤ[X] :=
  1 + X + X ^ 5 + X ^ 6 + X ^ 7

private theorem item5Certificate :
    lagPolynomial 2 7 item5Coeffs * V 2 = B 2 3 2 * item5Quotient := by
  norm_num [lagPolynomial, item5Coeffs, item5Quotient, B, V, weight,
    Finset.sum_range_succ, Fin.sum_univ_succ]
  ring

/-- The printed recurrence in Section 5, item 5, at positive source indices. -/
theorem item5_positive (n : ℕ) (hn : 8 ≤ n) :
    let A (m : ℕ) := ((family 2 3 2 m).card : ℤ)
    A n = A (n - 1) + 2 * A (n - 4) + A (n - 5) + A (n - 6) + A (n - 7) := by
  dsimp only
  have hd : item5Quotient.natDegree ≤ 7 := by
    unfold item5Quotient
    compute_degree!
  have hz := recurrence_of_certificate (n := n) (by decide : 0 < 3)
    (by decide : 0 < 2) (by omega) (by omega : 3 ≤ 2 * n) item5Certificate
    (by omega : item5Quotient.natDegree < 2 * n - 3)
  norm_num [Finset.sum_range_succ, item5Coeffs] at hz
  simp only [a_eq_family_card (by omega : 0 < n), a_eq_family_card (by omega : 0 < n - 1),
    a_eq_family_card (by omega : 0 < n - 4), a_eq_family_card (by omega : 0 < n - 5),
    a_eq_family_card (by omega : 0 < n - 6), a_eq_family_card (by omega : 0 < n - 7)] at hz
  linarith only [hz]

end D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo
