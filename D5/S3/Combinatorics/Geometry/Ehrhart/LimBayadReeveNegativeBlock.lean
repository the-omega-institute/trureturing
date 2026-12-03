/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/LimBayadReeveNegativeBlock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Derivative, mathlib/module/Mathlib.NumberTheory.Harmonic.Bounds]
   utility: none
   digest: The negative slope-coefficient count of Lim–Bayad Reeve simplices grows as half the logarithm of the dimension. -/

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Polynomial
open scoped BigOperators

noncomputable section

namespace D5.S3.Combinatorics.Geometry.Ehrhart.LimBayadReeveNegativeBlock

abbrev RPoly := Polynomial ℝ

/-- Polynomial binomial coefficient with upper argument `X + a`.
The falling factorial is written in ascending order. -/
def shiftedChoose (a : ℝ) (m : ℕ) : RPoly :=
  C ((m.factorial : ℝ)⁻¹) * ∏ i ∈ range m, (X + C (a - m + 1 + i))

/-- The slope polynomial of Lim–Bayad, arXiv:2612.01096v1, equation (1.5). -/
def slope (d : ℕ) : RPoly :=
  C ((d - 2 : ℝ)⁻¹) * (shiftedChoose (d - 1 : ℝ) (d + 1) - shiftedChoose 1 (d + 1))

/-- The number of strictly negative coefficients of the slope polynomial. -/
def negativeCount (d : ℕ) : ℕ :=
  ((range (d + 1)).filter fun s => (slope d).coeff s < 0).card

def weight (i : ℕ) : ℝ := ((i : ℝ) + 2)⁻¹

def generating (S : Finset ℕ) : RPoly :=
  ∏ i ∈ S, (1 + C (weight i) * X)

def e (n r : ℕ) : ℝ := (generating (range n)).coeff r

def L (n : ℕ) : ℝ := ∑ i ∈ range n, weight i

private theorem weight_pos (i : ℕ) : 0 < weight i := by unfold weight; positivity

private theorem weight_le_half (i : ℕ) : weight i ≤ 1 / 2 := by
  rw [weight, ← one_div]
  gcongr
  exact le_add_of_nonneg_left (Nat.cast_nonneg i)

private theorem generating_insert {S : Finset ℕ} {i : ℕ} (hi : i ∉ S) :
    generating (insert i S) = (1 + C (weight i) * X) * generating S := by
  simp [generating, hi]

private theorem linear_coeff_zero (a : ℝ) (p : RPoly) :
    ((1 + C a * X) * p).coeff 0 = p.coeff 0 := by
  simp [add_mul, mul_assoc]

private theorem linear_coeff_succ (a : ℝ) (p : RPoly) (r : ℕ) :
    ((1 + C a * X) * p).coeff (r + 1) = p.coeff (r + 1) + a * p.coeff r := by
  simp [add_mul, mul_assoc]

private theorem generating_coeff_zero (S : Finset ℕ) : (generating S).coeff 0 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [generating]
  | insert i S hi ih => rw [generating_insert hi, linear_coeff_zero, ih]

private theorem generating_coeff_nonneg (S : Finset ℕ) (r : ℕ) :
    0 ≤ (generating S).coeff r := by
  induction S using Finset.induction_on generalizing r with
  | empty => cases r <;> simp [generating, coeff_one]
  | insert i S hi ih =>
    rw [generating_insert hi]
    cases r with
    | zero => simpa [linear_coeff_zero] using ih 0
    | succ r =>
      rw [linear_coeff_succ]
      exact add_nonneg (ih _) (mul_nonneg (weight_pos i).le (ih _))

private theorem generating_coeff_pos (S : Finset ℕ) (r : ℕ) (hr : r ≤ S.card) :
    0 < (generating S).coeff r := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    have : r = 0 := by simpa using hr
    simp [this, generating]
  | insert i S hi ih =>
    cases r with
    | zero => simp [generating_coeff_zero]
    | succ r =>
      rw [card_insert_of_notMem hi] at hr
      rw [generating_insert hi, linear_coeff_succ]
      exact add_pos_of_nonneg_of_pos (generating_coeff_nonneg _ _)
        (mul_pos (weight_pos i) (ih r (by omega)))

private theorem generating_coeff_vanish (S : Finset ℕ) (r : ℕ) (hr : S.card < r) :
    (generating S).coeff r = 0 := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp at hr
    | succ r => simp [generating, coeff_one]
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hr
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [generating_insert hi, linear_coeff_succ, ih (r + 1) (by omega), ih r (by omega)]
    ring

private theorem erased_coeff_le {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) (r : ℕ) :
    (generating (S.erase i)).coeff r ≤ (generating S).coeff r := by
  have he := generating_insert (S := S.erase i) (i := i) (notMem_erase i S)
  rw [insert_erase hi] at he
  rw [he]
  cases r with
  | zero => rw [linear_coeff_zero]
  | succ r =>
    rw [linear_coeff_succ]
    exact le_add_of_nonneg_right (mul_nonneg (weight_pos i).le (generating_coeff_nonneg _ _))

/-- The unnormalized weighted sum of selected weights in a subset of size `r`.
The erased coefficient accounts for the other selected indices. -/
def loss (S : Finset ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => ∑ i ∈ S, weight i ^ 2 * (generating (S.erase i)).coeff r

def average (n r : ℕ) : ℝ := loss (range n) r / e n r

private theorem generating_derivative (S : Finset ℕ) :
    derivative (generating S) = ∑ i ∈ S, C (weight i) * generating (S.erase i) := by
  unfold generating
  rw [derivative_prod_finset]
  simp only [derivative_add, derivative_one, derivative_C_mul, derivative_X, mul_one, zero_add]
  exact sum_congr rfl fun i _ => mul_comm _ _

private theorem weighted_derivative (S : Finset ℕ) :
    C (∑ i ∈ S, weight i) * generating S - derivative (generating S) =
      ∑ i ∈ S, C (weight i ^ 2) * X * generating (S.erase i) := by
  rw [map_sum, sum_mul, generating_derivative, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have he := generating_insert (S := S.erase i) (i := i) (notMem_erase i S)
  rw [insert_erase hi] at he
  rw [he]
  simp [pow_two]
  ring

private theorem loss_identity (S : Finset ℕ) (r : ℕ) :
    (∑ i ∈ S, weight i) * (generating S).coeff r -
      ((r : ℝ) + 1) * (generating S).coeff (r + 1) = loss S r := by
  have h := congrArg (fun p : RPoly => p.coeff r) (weighted_derivative S)
  simp only [coeff_sub, coeff_C_mul, coeff_derivative,
    finsetSum_coeff, mul_assoc] at h
  cases r with
  | zero => simpa [loss, mul_comm] using h
  | succ r => simpa [loss, mul_comm] using h

/-- The exact weighted extension identity, including the last step to a zero coefficient. -/
theorem weighted_extension (n r : ℕ) (hr : r ≤ n) :
    ((r : ℝ) + 1) * e n (r + 1) = (L n - average n r) * e n r := by
  have hp : 0 < e n r := generating_coeff_pos _ _ (by simpa)
  have h := loss_identity (range n) r
  change L n * e n r - ((r : ℝ) + 1) * e n (r + 1) = _ at h
  rw [sub_mul, average, div_mul_cancel₀ _ hp.ne']
  linarith


/-- Coefficient extraction identifies the subset weights in the extension identity. -/
theorem generating_coeff_eq_subset_sum (S : Finset ℕ) (r : ℕ) :
    (generating S).coeff r = ∑ T ∈ S.powersetCard r, ∏ i ∈ T, weight i := by
  rw [generating, prod_one_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro T hT
  rw [prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂
  · simp
  · omega
  · omega
  · rfl

/-- The erased-factor expression is the weighted sum over subsets of the selected mass. -/
theorem loss_eq_subset_sum (S : Finset ℕ) (r : ℕ) :
    loss S r = ∑ T ∈ S.powersetCard r, (∏ i ∈ T, weight i) * ∑ i ∈ T, weight i := by
  cases r with
  | zero => simp [loss]
  | succ r =>
    symm
    calc
      _ = ∑ T ∈ S.powersetCard (r + 1), ∑ i ∈ S,
          if i ∈ T then (∏ j ∈ T, weight j) * weight i else 0 := by
        apply sum_congr rfl
        intro T hT
        rw [mul_sum]
        calc
          _ = ∑ i ∈ T, if i ∈ T then (∏ j ∈ T, weight j) * weight i else 0 := by
            exact sum_congr rfl fun i hi => (ite_eq_left hi).symm
          _ = _ := sum_subset (mem_powersetCard.mp hT).1
            (fun i _ hi => ite_eq_right hi)
      _ = _ := by
        rw [sum_comm, loss]
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter]
        have hf := filter_powersetCard_subset {i} S (r + 1)
          (singleton_subset_iff.mpr hi) (by simp)
        simp only [singleton_subset_iff, card_singleton, Nat.add_sub_cancel,
          sdiff_singleton_eq_erase] at hf
        rw [hf, sum_image]
        · rw [generating_coeff_eq_subset_sum, mul_sum]
          apply sum_congr rfl
          intro T hT
          have hnot : i ∉ T := fun hm => (mem_erase.mp ((mem_powersetCard.mp hT).1 hm)).1 rfl
          rw [union_singleton, prod_insert hnot]
          ring
        · intro A hA B hB heq
          have ha := disjoint_of_subset_left (mem_powersetCard.mp hA).1
            (show Disjoint (S.erase i) {i} by simp)
          have hb := disjoint_of_subset_left (mem_powersetCard.mp hB).1
            (show Disjoint (S.erase i) {i} by simp)
          exact (union_sdiff_cancel_right ha).symm.trans
            ((congrArg (· \ {i}) heq).trans (union_sdiff_cancel_right hb))

private theorem loss_nonneg (S : Finset ℕ) (r : ℕ) : 0 ≤ loss S r := by
  cases r with
  | zero => simp [loss]
  | succ r =>
    exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (generating_coeff_nonneg _ _)

private theorem loss_le_half (S : Finset ℕ) (r : ℕ) :
    loss S r ≤ (r : ℝ) / 2 * (generating S).coeff r := by
  cases r with
  | zero => simp [loss]
  | succ r =>
    have h := congrArg (fun p : RPoly => p.coeff r) (generating_derivative S)
    simp only [coeff_derivative, finsetSum_coeff, coeff_C_mul] at h
    simp only [loss, Nat.cast_succ]
    calc
      _ ≤ ∑ i ∈ S, (1 / 2 : ℝ) * (weight i * (generating (S.erase i)).coeff r) := by
        apply sum_le_sum
        intro i hi
        rw [pow_two, mul_assoc]
        exact mul_le_mul_of_nonneg_right (weight_le_half _)
          (mul_nonneg (weight_pos _).le (generating_coeff_nonneg _ _))
      _ = _ := by rw [← mul_sum, ← h]; ring

private theorem loss_le_square_sum (S : Finset ℕ) (r : ℕ) :
    loss S (r + 1) ≤ (∑ i ∈ S, weight i ^ 2) * (generating S).coeff r := by
  rw [loss, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (erased_coeff_le hi r) (sq_nonneg _)

private theorem square_sum_le (n : ℕ) :
    ∑ i ∈ range n, weight i ^ 2 ≤ 1 - ((n : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have ha : 0 < (n : ℝ) + 1 := by positivity
    have hb : 0 < (n : ℝ) + 2 := by positivity
    have step : weight n ^ 2 ≤ ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := by
      unfold weight
      field_simp
      linarith
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

private theorem L_le (n : ℕ) : L n ≤ (n : ℝ) / 2 := by
  unfold L
  calc
    _ ≤ ∑ _i ∈ range n, (1 / 2 : ℝ) := sum_le_sum fun i _ => weight_le_half i
    _ = _ := by simp [div_eq_mul_inv]

theorem L_eq_harmonic (n : ℕ) : L n = (harmonic (n + 1) : ℝ) - 1 := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    change (∑ i ∈ range (n + 1), weight i) = (harmonic (n + 1 + 1) : ℝ) - 1
    rw [sum_range_succ, ← show L n = ∑ i ∈ range n, weight i from rfl, ih, harmonic_succ (n + 1)]
    simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, weight]
    ring_nf

private theorem e_nonneg (n r : ℕ) : 0 ≤ e n r := generating_coeff_nonneg _ _

private theorem e_pos {n r : ℕ} (hr : r ≤ n) : 0 < e n r :=
  generating_coeff_pos _ _ (by simpa)

private theorem e_zero (n : ℕ) : e n 0 = 1 := generating_coeff_zero _

private theorem e_vanish {n r : ℕ} (hr : n < r) : e n r = 0 :=
  generating_coeff_vanish _ _ (by simpa)

private theorem average_lt_two (n r : ℕ) (hr : (r : ℝ) ≤ L n) : average n r < 2 := by
  have hrn : r ≤ n := by
    have h := L_le n
    exact_mod_cast (show (r : ℝ) ≤ n by linarith)
  cases r with
  | zero => simp [average, loss]
  | succ r =>
    have hp := e_pos (n := n) (r := r) (by omega)
    have hp' := e_pos hrn
    have hid := loss_identity (range n) r
    change L n * e n r - ((r : ℝ) + 1) * e n (r + 1) = _ at hid
    have hc := loss_le_half (range n) r
    change loss (range n) r ≤ (r : ℝ) / 2 * e n r at hc
    have hhalf : e n r ≤ 2 * e n (r + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hr hp.le
      push_cast at hmul
      by_contra! hh
      have hstrict := mul_lt_mul_of_pos_left hh (show 0 < (r : ℝ) + 1 by positivity)
      nlinarith
    rw [average, div_lt_iff₀ hp']
    have hs : ∑ i ∈ range n, weight i ^ 2 < 1 := by
      have := square_sum_le n
      have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith [square_sum_le n]
    exact (loss_le_square_sum (range n) r).trans_lt
      ((mul_lt_of_lt_one_left hp hs).trans_le hhalf)

private theorem e_succ_gt {n r : ℕ} (hr : (r : ℝ) + 3 ≤ L n) :
    e n r < e n (r + 1) := by
  have hrn : r ≤ n := by
    have h := L_le n
    exact_mod_cast (show (r : ℝ) ≤ n by linarith)
  have h := weighted_extension n r hrn
  have ha := average_lt_two n r (by linarith)
  have hmul := mul_lt_mul_of_pos_right (show (r : ℝ) + 1 < L n - average n r by linarith)
    (e_pos hrn)
  rw [← h] at hmul
  exact lt_of_mul_lt_mul_left hmul (by positivity)

private theorem e_succ_le {n r : ℕ} (hr : L n ≤ (r : ℝ) + 1) :
    e n (r + 1) ≤ e n r := by
  have h := loss_identity (range n) r
  change L n * e n r - ((r : ℝ) + 1) * e n (r + 1) = _ at h
  have hmul := mul_le_mul_of_nonneg_right hr (e_nonneg n r)
  exact le_of_mul_le_mul_left (by linarith [loss_nonneg (range n) r]) (by positivity : 0 < (r : ℝ) + 1)

private theorem e_succ_lt {n r : ℕ} (hr : L n < (r : ℝ) + 1) (hrn : r ≤ n) :
    e n (r + 1) < e n r := by
  have h := loss_identity (range n) r
  change L n * e n r - ((r : ℝ) + 1) * e n (r + 1) = _ at h
  have hmul := mul_lt_mul_of_pos_right hr (e_pos hrn)
  exact lt_of_mul_lt_mul_left (by linarith [loss_nonneg (range n) r]) (by positivity : 0 ≤ (r : ℝ) + 1)

private def denominatorProduct (n : ℕ) : ℝ := ∏ i ∈ range n, ((i : ℝ) + 2)

private def scale (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * (((n + 3).factorial : ℝ)⁻¹) * denominatorProduct n

private theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have hf : 0 < ((n + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hp : 0 < denominatorProduct n := prod_pos fun i _ => by positivity
  unfold scale
  positivity

private def difference (n : ℕ) : RPoly :=
  generating (range n) - C ((-1 : ℝ) ^ n) * (generating (range n)).comp (-X)

private theorem positive_product (n : ℕ) :
    (∏ i ∈ range n, (X + C ((i : ℝ) + 2) : RPoly)) =
      C (denominatorProduct n) * generating (range n) := by
  unfold denominatorProduct generating
  rw [map_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, weight, mul_inv_cancel₀ (by positivity :
    (i : ℝ) + 2 ≠ 0), map_one, one_mul, add_comm]

private theorem negative_product (n : ℕ) :
    (∏ i ∈ range n, (X + C (-((i : ℝ) + 2)) : RPoly)) =
      C (denominatorProduct n) *
        (C ((-1 : ℝ) ^ n) * (generating (range n)).comp (-X)) := by
  have h := congrArg (fun p : RPoly => p.comp (-X)) (positive_product n)
  simp only [Polynomial.prod_comp, add_comp, X_comp, C_comp, mul_comp] at h
  calc
    _ = ∏ i ∈ range n, C (-1 : ℝ) * (-X + C ((i : ℝ) + 2)) := by
      apply prod_congr rfl
      intro i hi
      simp [add_comm]
    _ = _ := by
      rw [prod_mul_distrib, h, prod_const, card_range, ← map_pow]
      ring

private theorem cubic_product :
    (∏ i ∈ range 3, (X + C ((i : ℝ) - 1) : RPoly)) = X ^ 3 - X := by
  norm_num [prod_range_succ]
  ring

/-- Factorization of equation (1.5), with the positive normalization retained. -/
private theorem slope_factor (n : ℕ) :
    slope (n + 2) = C (scale n) * ((X ^ 3 - X) * difference n) := by
  have hplus :
      (∏ i ∈ range (n + 3), (X + C ((i : ℝ) - 1) : RPoly)) =
        (X ^ 3 - X) * C (denominatorProduct n) * generating (range n) := by
    rw [show n + 3 = 3 + n by omega, prod_range_add, cubic_product, mul_assoc,
      ← positive_product]
    apply congrArg ((X ^ 3 - X) * ·)
    apply prod_congr rfl
    intro i hi
    push_cast
    ring_nf
  have hminus :
      (∏ i ∈ range (n + 3), (X + C ((i : ℝ) - (n : ℝ) - 1) : RPoly)) =
        (X ^ 3 - X) * C (denominatorProduct n) *
          (C ((-1 : ℝ) ^ n) * (generating (range n)).comp (-X)) := by
    rw [← prod_range_reflect (fun i : ℕ => (X + C ((i : ℝ) - (n : ℝ) - 1) : RPoly))]
    have hrev : (∏ i ∈ range (n + 3), (X + C (((n + 3 - 1 - i : ℕ) : ℝ) - n - 1) : RPoly)) =
        ∏ i ∈ range (n + 3), (X + C (1 - (i : ℝ)) : RPoly) := by
      apply prod_congr rfl
      intro i hi
      have hi' : i ≤ n + 2 := by simpa using (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [show n + 3 - 1 = n + 2 by omega, Nat.cast_sub hi']
      push_cast
      ring_nf
    rw [hrev, show n + 3 = 3 + n by omega, prod_range_add, mul_assoc, ← negative_product]
    congr 1
    · have h3 := prod_range_reflect (fun i : ℕ => (X + C ((i : ℝ) - 1) : RPoly)) 3
      rw [← cubic_product, ← h3]
      apply prod_congr rfl
      intro i hi
      have hi' : i ≤ 2 := by simpa using Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show 3 - 1 = 2 by decide, Nat.cast_sub hi']
      push_cast
      ring_nf
    · apply prod_congr rfl
      intro i hi
      push_cast
      ring_nf
  unfold slope shiftedChoose scale difference
  have h₁ : (n : ℝ) + 2 - 1 - ((n : ℝ) + 2 + 1) + 1 = -1 := by ring
  have h₂ : (1 : ℝ) - ((n : ℝ) + 2 + 1) + 1 = -(n : ℝ) - 1 := by ring
  push_cast
  rw [show (n : ℝ) + 2 - 2 = (n : ℝ) by ring, h₁, h₂]
  simp_rw [show ∀ x : ℝ, -1 + x = x - 1 by intro; ring,
    show ∀ x : ℝ, -(n : ℝ) - 1 + x = x - n - 1 by intro; ring]
  rw [hplus, hminus, map_mul, map_mul]
  ring

private theorem difference_coeff (n k : ℕ) :
    (difference n).coeff k = if (k + 1) % 2 = n % 2 then 2 * e n k else 0 := by
  have hcomp : ((generating (range n)).comp (-X)).coeff k = e n k * (-1 : ℝ) ^ k := by
    rw [show (-X : RPoly) = C (-1 : ℝ) * X by simp, comp_C_mul_X_coeff]
    rfl
  rw [difference, coeff_sub, coeff_C_mul, hcomp]
  change e n k - (-1 : ℝ) ^ n * (e n k * (-1 : ℝ) ^ k) = _
  rw [mul_left_comm, ← pow_add, neg_one_pow_eq_pow_mod_two]
  split_ifs with h
  · rw [show (n + k) % 2 = 1 by omega]
    ring
  · rw [show (n + k) % 2 = 0 by omega]
    ring

private def lowerCoeff (n k : ℕ) : ℝ := if 2 ≤ k then e n (k - 2) else 0

theorem slope_coeff_zero (n : ℕ) : (slope (n + 2)).coeff 0 = 0 := by
  simp [slope_factor, sub_mul]

/-- Exact coefficients in the allowed parity, and zeros in the opposite parity. -/
theorem slope_coeff_succ (n k : ℕ) :
    (slope (n + 2)).coeff (k + 1) =
      if (k + 1) % 2 = n % 2 then 2 * scale n * (lowerCoeff n k - e n k) else 0 := by
  rw [slope_factor, coeff_C_mul, sub_mul, coeff_sub, coeff_X_mul, difference_coeff]
  by_cases hk : 2 ≤ k
  · rw [coeff_X_pow_mul' _ 3 (k + 1), ite_eq_left (show 3 ≤ k + 1 by omega),
      show k + 1 - 3 = k - 2 by omega, difference_coeff]
    have hp : (k - 2 + 1) % 2 = (k + 1) % 2 := by omega
    rw [hp, lowerCoeff, ite_eq_left hk]
    split_ifs <;> ring
  · rw [coeff_X_pow_mul' _ 3 (k + 1), ite_eq_right (show ¬ 3 ≤ k + 1 by omega)]
    simp [hk, lowerCoeff]
    split_ifs <;> ring

private theorem slope_neg_of_le {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hpar : s % 2 = n % 2) (hsmall : (s : ℝ) ≤ L n - 1) :
    (slope (n + 2)).coeff s < 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [slope_coeff_succ, ite_eq_left hpar]
  apply mul_neg_of_pos_of_neg (by linarith [scale_pos hn])
  apply sub_neg.mpr
  rw [lowerCoeff]
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel]
    have h : (r : ℝ) + 4 ≤ L n := by push_cast at hsmall; linarith
    exact (e_succ_gt (by linarith : (r : ℝ) + 3 ≤ L n)).trans
      (e_succ_gt (r := r + 1) (by push_cast; linarith))
  · rw [ite_eq_right hk]
    exact e_pos (by omega)

private theorem slope_pos_of_ge {n s : ℕ} (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n + 2)
    (hpar : s % 2 = n % 2) (hlarge : L n + 2 ≤ (s : ℝ)) :
    0 < (slope (n + 2)).coeff s := by
  have hL : 0 < L n := by
    apply sum_pos (fun i _ => weight_pos i)
    exact ⟨0, mem_range.mpr hn⟩
  have hs3r : 2 < (s : ℝ) := by linarith
  have hs3 : 3 ≤ s := by exact_mod_cast (show (2 : ℝ) < s from hs3r)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs3
  have hpar' : (r + 2 + 1) % 2 = n % 2 := hpar
  change 0 < (slope (n + 2)).coeff (r + 2 + 1)
  rw [slope_coeff_succ, ite_eq_left hpar', lowerCoeff, ite_eq_left (by omega : 2 ≤ r + 2),
    Nat.add_sub_cancel]
  apply mul_pos (by linarith [scale_pos hn])
  apply sub_pos.mpr
  have h : L n ≤ (r : ℝ) + 1 := by push_cast at hlarge; linarith
  by_cases hr : r + 1 ≤ n
  · have hstrict := e_succ_lt (r := r + 1) (by push_cast; linarith : L n < ((r + 1 : ℕ) : ℝ) + 1) hr
    exact hstrict.trans_le (e_succ_le h)
  · rw [e_vanish (by omega : n < r + 2)]
    exact e_pos (by omega)

private theorem slope_coeff_above_dim {n s : ℕ} (hs : n + 2 < s) :
    (slope (n + 2)).coeff s = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  rw [slope_coeff_succ]
  split_ifs with hp
  · rw [lowerCoeff, ite_eq_left (by omega : 2 ≤ k),
      e_vanish (n := n) (by omega : n < k - 2), e_vanish (n := n) (by omega : n < k)]
    ring
  · rfl

private def negativeDegrees (n : ℕ) : Finset ℕ :=
  (range (n + 3)).filter fun s => (slope (n + 2)).coeff s < 0

/-- The finite range defining the count contains every strictly negative coefficient. -/
theorem negativeCount_eq_all_negative (d : ℕ) (hd : 3 ≤ d) :
    negativeCount d = ((slope d).support.filter fun s => (slope d).coeff s < 0).card := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
  unfold negativeCount
  congr 1
  ext s
  simp only [mem_filter, mem_range, mem_support_iff]
  constructor
  · exact fun h => ⟨h.2.ne, h.2⟩
  · intro h
    refine ⟨?_, h.2⟩
    by_contra! hb
    exact h.1 (slope_coeff_above_dim (by omega))

private theorem negative_degree_properties {n s : ℕ} (hn : 0 < n)
    (hs : s ∈ negativeDegrees n) :
    0 < s ∧ s % 2 = n % 2 ∧ (s : ℝ) < L n + 2 := by
  have hm := mem_filter.mp hs
  have hpos : 0 < s := by
    by_contra! h
    have : s = 0 := by omega
    rw [this, slope_coeff_zero] at hm
    exact (lt_irrefl _ hm.2)
  have hpar : s % 2 = n % 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    by_contra h
    have hzero := slope_coeff_succ n k
    rw [ite_eq_right h] at hzero
    exact (not_lt_of_ge hzero.ge hm.2)
  have hsmall : (s : ℝ) < L n + 2 := by
    by_contra! h
    have hbound : s ≤ n + 2 := by have := mem_range.mp hm.1; omega
    exact (not_lt_of_ge (slope_pos_of_ge hn hpos hbound hpar h).le hm.2)
  exact ⟨hpos, hpar, hsmall⟩

private theorem count_lower {n : ℕ} (hn : 0 < n) :
    L n / 2 - 3 / 2 ≤ ((negativeDegrees n).card : ℝ) := by
  let N := (negativeDegrees n).card
  change L n / 2 - 3 / 2 ≤ (N : ℝ)
  by_contra! h
  let first := 2 - n % 2
  have hf : 0 < first := by dsimp [first]; omega
  have hf' : first ≤ 2 := by dsimp [first]; omega
  have hfcast : (first : ℝ) ≤ 2 := by exact_mod_cast hf'
  have hc : (range (N + 1)).card ≤ (negativeDegrees n).card := by
    apply card_le_card_of_injOn (fun i => first + 2 * i)
    · intro i hi
      have hi' : i ≤ N := by have := mem_range.mp hi; omega
      have hicast : (i : ℝ) ≤ N := by exact_mod_cast hi'
      have hsmall : ((first + 2 * i : ℕ) : ℝ) ≤ L n - 1 := by push_cast; linarith
      have hdeg : first + 2 * i < n + 3 := by
        have hle := L_le n
        have hcast : ((first + 2 * i : ℕ) : ℝ) < ((n + 3 : ℕ) : ℝ) := by
          push_cast at hsmall ⊢
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact_mod_cast hcast
      have hdpos : 0 < first + 2 * i := by omega
      have hdpar : (first + 2 * i) % 2 = n % 2 := by dsimp [first]; omega
      exact mem_filter.mpr ⟨mem_range.mpr hdeg, slope_neg_of_le hn hdpos hdpar hsmall⟩
    · intro i hi j hj hij
      change first + 2 * i = first + 2 * j at hij
      omega
  simp only [card_range, ← show N = (negativeDegrees n).card from rfl] at hc
  omega

private theorem count_upper {n : ℕ} (hn : 0 < n) :
    ((negativeDegrees n).card : ℝ) ≤ L n / 2 + 3 / 2 := by
  let N := (negativeDegrees n).card
  change (N : ℝ) ≤ L n / 2 + 3 / 2
  by_contra! h
  have hL : 0 ≤ L n := sum_nonneg fun i _ => (weight_pos i).le
  have hN : 1 ≤ N := by
    by_contra! h'
    have : N = 0 := by omega
    rw [this] at h
    norm_num at h
    linarith
  have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  have hc : (negativeDegrees n).card ≤ (range (N - 1)).card := by
    apply card_le_card_of_injOn (fun s => (s - 1) / 2)
    · intro s hs
      obtain ⟨hp, _, hsmall⟩ := negative_degree_properties hn hs
      have hidx : 2 * ((s - 1) / 2) ≤ s - 1 := by omega
      have hidx' : (2 : ℝ) * (((s - 1) / 2 : ℕ) : ℝ) ≤ (s : ℝ) - 1 := by
        have hcast : ((2 * ((s - 1) / 2) : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hidx
        rwa [Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one, Nat.cast_mul,
          Nat.cast_ofNat] at hcast
      apply mem_range.mpr
      exact_mod_cast (show (((s - 1) / 2 : ℕ) : ℝ) < ((N - 1 : ℕ) : ℝ) by
        rw [hNcast]
        linarith)
    · intro s hs t ht heq
      obtain ⟨hsp, hspar, _⟩ := negative_degree_properties hn hs
      obtain ⟨htp, htpar, _⟩ := negative_degree_properties hn ht
      change (s - 1) / 2 = (t - 1) / 2 at heq
      omega
  simp only [card_range, ← show N = (negativeDegrees n).card from rfl] at hc
  omega

/-- The finite-dimensional estimate for the strictly negative coefficients of (1.5). -/
theorem count_harmonic_bound (d : ℕ) (hd : 3 ≤ d) :
    |(negativeCount d : ℝ) - ((harmonic (d - 1) : ℝ) - 1) / 2| ≤ 3 / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
  have hn : 0 < n := by omega
  rw [show n + 2 - 1 = n + 1 by omega, ← L_eq_harmonic]
  change |((negativeDegrees n).card : ℝ) - L n / 2| ≤ 3 / 2
  rw [abs_le]
  constructor
  · linarith [count_lower hn]
  · linarith [count_upper hn]

/-- An explicit bounded error for the half-logarithmic growth. -/
theorem count_log_bound (d : ℕ) (hd : 3 ≤ d) :
    |(negativeCount d : ℝ) - Real.log (d : ℝ) / 2| ≤ 2 := by
  have h₁ := log_add_one_le_harmonic (d - 1)
  rw [show d - 1 + 1 = d by omega] at h₁
  have h₂ := harmonic_le_one_add_log (d - 1)
  have h₃ : Real.log ((d - 1 : ℕ) : ℝ) ≤ Real.log (d : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < d - 1 by omega)) (by exact_mod_cast Nat.sub_le d 1)
  have h := abs_le.mp (count_harmonic_bound d hd)
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

open Filter Asymptotics in
theorem count_half_log_growth :
    (fun d : ℕ => (negativeCount d : ℝ) - Real.log (d : ℝ) / 2)
      =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with d hd
  simpa [Real.norm_eq_abs] using count_log_bound d hd

end D5.S3.Combinatorics.Geometry.Ehrhart.LimBayadReeveNegativeBlock
