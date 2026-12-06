/- GID: D5/S3/Analytic/Polynomial/DencilLagAbel
   generality: P
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilLagAbel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted lag monotonicity and Abel transfer for Dencil's endpoint minimum. -/

module

public import D5.S3.Analytic.Polynomial.DencilEndpointMinimum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lag monotonicity for Dencil's endpoint minimum

Ascending Pochhammer convolutions control the positive terminating coefficients
and the decrease of the signed lags. Finite Abel summation transfers uniform
lower bounds on Chebyshev partial-sum differences to the sign polynomial.
-/

open Finset Polynomial
open scoped BigOperators

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

open Ring (multichoose)

private theorem multichoose_eq_div (a : ℝ) (j : ℕ) :
    multichoose a j = (ascPochhammer ℝ j).eval a / (j.factorial : ℝ) := by
  apply (eq_div_iff (by positivity : (j.factorial : ℝ) ≠ 0)).2
  rw [mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    ascPochhammer_smeval_eq_eval]

private theorem multichoose_pos {a : ℝ} (ha : 0 < a) (j : ℕ) :
    0 < multichoose a j := by
  rw [multichoose_eq_div]
  exact div_pos (ascPochhammer_pos _ _ ha) (by positivity)

theorem multichoose_succ (a : ℝ) (j : ℕ) :
    multichoose a (j + 1) = multichoose a j * ((a + j) / (j + 1)) := by
  simp only [multichoose_eq_div, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, div_mul_div_comm, mul_comm (j.factorial : ℝ)]

private theorem multichoose_convolution (a b : ℝ) (m : ℕ) :
    (∑ j ∈ range (m + 1), multichoose a j * multichoose b (m - j)) =
      multichoose (a + b) m := by
  have h := Ring.add_choose_eq m (Commute.all (-a) (-b))
  rw [← neg_add, Ring.choose_neg', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hsign (i : ℕ) (x : ℝ) : (i : ℤ).negOnePow • x = (-1 : ℝ) ^ i * x := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow_natCast, smul_eq_mul]
  simp only [Ring.choose_neg', hsign] at h
  have hs : ∀ j ∈ range (m + 1),
      ((-1 : ℝ) ^ j * multichoose a j) * ((-1 : ℝ) ^ (m - j) * multichoose b (m - j)) =
        (-1 : ℝ) ^ m * (multichoose a j * multichoose b (m - j)) := by
    intro j hj
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hj; omega)]
  rw [sum_congr rfl hs, ← mul_sum] at h
  exact (mul_left_cancel₀ (by positivity : (-1 : ℝ) ^ m ≠ 0) h).symm

/-- Factor the terminating coefficients into a signed and a positive normalized
ascending Pochhammer factor. -/
private theorem coeff_eq_multichoose {α : ℝ} {n j : ℕ} (hα : 1 < α) (hj : j ≤ n) :
    coeff α n j = multichoose (-α) j * multichoose α (n - j) / multichoose α n := by
  induction j with
  | zero => simp [coeff, (multichoose_pos (by linarith : 0 < α) n).ne']
  | succ j ih =>
    let m := n - (j + 1)
    have hnj : n - j = m + 1 := by dsimp [m]; omega
    have hn : n = m + j + 1 := by dsimp [m]; omega
    have hnReal : (n : ℝ) = m + j + 1 := by exact_mod_cast hn
    have hαm : α + (m : ℝ) ≠ 0 := by positivity
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
    have hh : multichoose α n ≠ 0 := (multichoose_pos (by linarith : 0 < α) n).ne'
    change coeff α n (j + 1) = multichoose (-α) (j + 1) * multichoose α m / multichoose α n
    rw [coeff_succ, ih (by omega), hnj, multichoose_succ α m, multichoose_succ (-α) j]
    have hr : (j : ℝ) + 1 - α - n = -(α + m) := by linarith
    rw [hr, show (j : ℝ) - n = -(m + 1) by linarith]
    field_simp [hαm, hm, hj', hh]
    ring

/-- The positive form of the coefficient recurrence, including the zero at
degree `n + 1`. -/
theorem coeff_succ_terminating {α : ℝ} {n j : ℕ} (hα : 1 < α) (hj : j ≤ n) :
    coeff α n (j + 1) =
      coeff α n j * (((j : ℝ) - α) / (j + 1) *
        (((n : ℝ) - j) / ((n : ℝ) - j + α - 1))) := by
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hd : (n : ℝ) - j + α - 1 ≠ 0 := by linarith
  have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [coeff_succ, show (j : ℝ) + 1 - α - n = -((n : ℝ) - j + α - 1) by ring,
    show (j : ℝ) - n = -((n : ℝ) - j) by ring]
  field_simp [hd, hj']

private theorem signed_multichoose_pos {α : ℝ} (hα : 1 < α) (hα₂ : α < 2)
    {j : ℕ} (hj : 2 ≤ j) : 0 < multichoose (-α) j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) = 1 + 1 by rfl, multichoose_succ, Ring.multichoose_one_right]
    simp only [Nat.cast_one]
    have h₁ : -α < 0 := by linarith
    have h₂ : (-α + 1) / ((1 : ℝ) + 1) < 0 := by
      norm_num
      linarith
    exact mul_pos_of_neg_of_neg h₁ h₂
  | succ j hj ih =>
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    rw [multichoose_succ]
    exact mul_pos ih (div_pos (by linarith) (by positivity))

private theorem signed_multichoose_le {α : ℝ} (hα : 1 < α) (hα₂ : α < 2)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) :
    multichoose (-α) j ≤ multichoose (-α) i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have hle : (-α + (j : ℝ)) / (j + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith
    rw [multichoose_succ]
    exact (mul_le_of_le_one_right (signed_multichoose_pos hα hα₂ (hi.trans hij)).le hle).trans ih

/-- The terminating coefficients of degrees two through `n` are positive. -/
theorem coeff_pos {α : ℝ} {n j : ℕ} (hα : 1 < α) (hα₂ : α < 2)
    (hj₂ : 2 ≤ j) (hj : j ≤ n) : 0 < coeff α n j := by
  have hα₀ : 0 < α := by linarith
  rw [coeff_eq_multichoose hα hj]
  exact div_pos (mul_pos (signed_multichoose_pos hα hα₂ hj₂) (multichoose_pos hα₀ _))
    (multichoose_pos hα₀ _)

private theorem coeff_succ_lt {α : ℝ} {n j : ℕ} (hα : 1 < α) (hα₂ : α < 2)
    (hj₂ : 2 ≤ j) (hj : j ≤ n) : coeff α n (j + 1) < coeff α n j := by
  have hj₂' : (2 : ℝ) ≤ j := by exact_mod_cast hj₂
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hd : 0 < (n : ℝ) - j + α - 1 := by linarith
  have hr₁ : 0 ≤ ((j : ℝ) - α) / (j + 1) := div_nonneg (by linarith) (by positivity)
  have hr₂ : ((j : ℝ) - α) / (j + 1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hr₃ : ((n : ℝ) - j) / ((n : ℝ) - j + α - 1) ≤ 1 := by
    apply (div_le_iff₀ hd).2
    linarith
  rw [coeff_succ_terminating hα hj]
  exact mul_lt_of_lt_one_right (coeff_pos hα hα₂ hj₂ hj)
    ((mul_le_of_le_one_right hr₁ hr₃).trans_lt hr₂)

private theorem coeff_le_of_le {α : ℝ} {n i j : ℕ} (hα : 1 < α) (hα₂ : α < 2)
    (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : coeff α n j ≤ coeff α n i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    exact (coeff_succ_lt hα hα₂ (hi.trans hij) (by omega)).le.trans (ih (by omega))

private theorem coeff_le_multichoose {α : ℝ} {n j : ℕ} (hα : 1 < α) (hα₂ : α < 2)
    (hj₂ : 2 ≤ j) (hj : j ≤ n) : coeff α n j ≤ multichoose (-α) j := by
  have hα₀ : 0 < α := by linarith
  have hmono : Monotone (multichoose α) := monotone_nat_of_le_succ fun i => by
    rw [multichoose_succ]
    have h : 1 ≤ (α + (i : ℝ)) / (i + 1) := by
      apply (le_div_iff₀ (by positivity)).2
      linarith
    simpa using mul_le_mul_of_nonneg_left h (multichoose_pos hα₀ i).le
  rw [coeff_eq_multichoose hα hj, div_le_iff₀ (multichoose_pos hα₀ _)]
  exact mul_le_mul_of_nonneg_left (hmono (Nat.sub_le _ _))
    (signed_multichoose_pos hα hα₂ hj₂).le

/-- The sum of the terminating coefficients is zero in every positive degree. -/
private theorem sum_coeff_eq_zero {α : ℝ} {n : ℕ} (hα : 1 < α) (hn : 0 < n) :
    ∑ j ∈ range (n + 1), coeff α n j = 0 := by
  calc
    _ = (∑ j ∈ range (n + 1), multichoose (-α) j * multichoose α (n - j)) /
        multichoose α n := by
      rw [div_eq_mul_inv, sum_mul]
      simp only [← div_eq_mul_inv]
      exact sum_congr rfl fun j hj => coeff_eq_multichoose hα (by have := mem_range.mp hj; omega)
    _ = 0 := by
      rw [multichoose_convolution, neg_add_cancel, multichoose_eq_div]
      simp [hn.ne']

/-- Removing the constant and linear terms of the convolution with
`(1-z)^{-(α-1)}` gives the exact positive tail used in the lag bound. -/
private theorem sum_multichoose_lag_tail (α : ℝ) {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ range m, multichoose (-α) (i + 2) * multichoose (α - 1) (m - 1 - i)) =
      ((α - 1) + (2 - α) / ((m : ℝ) + 1)) * multichoose (α - 1) m := by
  have hc := multichoose_convolution (-α) (α - 1) (m + 1)
  have hz : (ascPochhammer ℝ (m + 1)).eval (-1) = 0 := by
    simpa using (ascPochhammer_eval_neg_coe_nat_of_lt (R := ℝ) (k := 1)
      (show 1 < m + 1 by omega))
  rw [show -α + (α - 1) = -1 by ring, multichoose_eq_div (-1), hz, zero_div,
    sum_range_succ', sum_range_succ'] at hc
  simp only [Ring.multichoose_zero_right, Nat.zero_add, Ring.multichoose_one_right, one_mul,
    Nat.sub_zero, Nat.add_sub_cancel] at hc
  have htail :
      (∑ x ∈ range m, multichoose (-α) (x + 1 + 1) *
          multichoose (α - 1) (m + 1 - (x + 1 + 1))) =
        ∑ i ∈ range m, multichoose (-α) (i + 2) * multichoose (α - 1) (m - 1 - i) := by
    apply sum_congr rfl
    intro i _
    rw [show i + 1 + 1 = i + 2 by omega, show m + 1 - (i + 2) = m - 1 - i by omega]
  rw [htail, multichoose_succ (α - 1) m] at hc
  have hd : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd] at hc ⊢
  linear_combination hc

/-- The positive normalizer `A = -c₁` in the terminating range of Section 19. -/
def normalizer (α : ℝ) (n : ℕ) : ℝ := α * n / (α + n - 1)

private theorem one_lt_normalizer {α : ℝ} {n : ℕ} (hα : 1 < α) (hn : 2 ≤ n) :
    1 < normalizer α n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply (lt_div_iff₀ (by linarith : 0 < α + n - 1)).2
  nlinarith [mul_pos (show 0 < α - 1 by linarith) (show 0 < (n : ℝ) - 1 by linarith)]

private theorem sum_coeff_tail_eq {α : ℝ} {n : ℕ} (hα : 1 < α) (hn : 2 ≤ n) :
    (∑ i ∈ range (n - 1), coeff α n (i + 2)) = normalizer α n - 1 := by
  have hs := sum_coeff_eq_zero hα (show 0 < n by omega)
  rw [show n + 1 = (n - 1) + 1 + 1 by omega, sum_range_succ', sum_range_succ'] at hs
  have hzero : coeff α n 0 = 1 := by simp [coeff]
  have hone : coeff α n 1 = -normalizer α n := by rw [coeff_one, normalizer, neg_div]
  simp only [Nat.zero_add, Nat.add_assoc, hzero, hone] at hs
  change (∑ i ∈ range (n - 1), coeff α n (i + 2)) + -normalizer α n + 1 = 0 at hs
  linarith

private theorem beta_split (α : ℝ) (n k m : ℕ) (hm : n - k ≤ m + 1) :
    beta α n k =
      normalizer α n * coeff α n (k + 1) -
        ∑ i ∈ range m, coeff α n (i + 2) * coeff α n (k + (i + 2)) := by
  unfold beta
  have hs : (∑ j ∈ range (n - k), coeff α n (j + 1) * coeff α n (j + 1 + k)) =
      ∑ j ∈ range (m + 1), coeff α n (j + 1) * coeff α n (j + 1 + k) := by
    apply sum_subset (range_mono hm)
    intro j _ hj
    rw [coeff_eq_zero_of_lt (show n < j + 1 + k by
      have : ¬ j < n - k := fun h => hj (mem_range.mpr h)
      omega), mul_zero]
  rw [hs, sum_range_succ']
  simp only [Nat.zero_add, Nat.add_assoc]
  rw [coeff_one, normalizer, neg_div, Nat.add_comm 1 k]
  have htail :
      (∑ i ∈ range m, coeff α n (i + (1 + 1)) * coeff α n (i + (1 + (k + 1)))) =
        ∑ i ∈ range m, coeff α n (i + 2) * coeff α n (k + (i + 2)) := by
    apply sum_congr rfl
    intro i _
    rw [show i + (1 + (k + 1)) = k + (i + 2) by omega]
  rw [htail]
  ring

/-- Every positive lag in the terminating range dominates its leading coefficient. -/
theorem coeff_le_beta {α : ℝ} {n k : ℕ} (hα : 1 < α) (hα₂ : α < 2)
    (hk : 1 ≤ k) (hkn : k < n) : coeff α n (k + 1) ≤ beta α n k := by
  let m := n - k - 1
  have hsum : (∑ i ∈ range m, coeff α n (i + 2) * coeff α n (k + (i + 2))) ≤
      (normalizer α n - 1) * coeff α n (k + 1) := by
    calc
      _ ≤ ∑ i ∈ range m, coeff α n (i + 2) * coeff α n (k + 1) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (coeff_le_of_le hα hα₂ (by omega) (by omega) (by omega))
          (coeff_pos hα hα₂ (by omega) (by omega)).le
      _ ≤ ∑ i ∈ range (n - 1), coeff α n (i + 2) * coeff α n (k + 1) := by
        apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        intro i hi _
        have hi' := mem_range.mp hi
        exact mul_nonneg (coeff_pos hα hα₂ (by omega) (by omega)).le
          (coeff_pos hα hα₂ (by omega) (by omega)).le
      _ = _ := by rw [← sum_mul, sum_coeff_tail_eq hα (by omega)]
  rw [beta_split α n k m (by dsimp [m]; omega)]
  linarith

private theorem multichoose_shift (t : ℝ) (m : ℕ) :
    t * multichoose (t + 1) m = ((m : ℝ) + t) * multichoose t m := by
  have h := congrArg (fun p : ℝ[X] => p.eval t)
    (ascPochhammer_succ_left ℝ m)
  rw [ascPochhammer_succ_eval, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one] at h
  simp only [multichoose_eq_div]
  rw [← mul_div_assoc, ← mul_div_assoc, ← h]
  ring

private theorem coeff_mul_end_factor {α : ℝ} {n r : ℕ} (hα : 1 < α) (hr : r ≤ n) :
    coeff α n r * (((n : ℝ) - r) / ((n : ℝ) - r + α - 1)) =
      coeff α n r - multichoose (-α) r * multichoose (α - 1) (n - r) / multichoose α n := by
  have hα₀ : 0 < α := by linarith
  have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - r := Nat.cast_sub hr
  have h := multichoose_shift (α - 1) (n - r)
  rw [sub_add_cancel, hcast] at h
  have hd : (n : ℝ) - r + α - 1 ≠ 0 := by
    have : (r : ℝ) ≤ n := by exact_mod_cast hr
    linarith
  have hn := (multichoose_pos hα₀ n).ne'
  rw [coeff_eq_multichoose hα hr]
  field_simp [hd, hn]
  linear_combination -multichoose (-α) r * h

/-- The strict one-step lag estimate of Section 19, before multiplying by the
quadratic Abel weight. -/
private theorem beta_succ_lt {α : ℝ} {n k : ℕ} (hα : 1 < α) (hα₂ : α < 2)
    (hk : 1 ≤ k) (hkn : k + 1 < n) :
    beta α n (k + 1) < (((k : ℝ) + 1 - α) / (k + 2)) * beta α n k := by
  let m := n - k - 1
  let v : ℝ := ((k : ℝ) + 1 - α) / (k + 2)
  let f : ℕ → ℝ := fun r =>
    multichoose (-α) r * multichoose (α - 1) (n - r) / multichoose α n
  let b : ℝ := v * f (k + 1)
  have hα₀ : 0 < α := by linarith
  have ht : 0 < α - 1 := by linarith
  have hm : 0 < m := by dsimp [m]; omega
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hv : 0 < v := div_pos (by linarith) (by positivity)
  have hhead : v * coeff α n (k + 1) - coeff α n (k + 2) = b := by
    have hs : coeff α n (k + 2) = v * (coeff α n (k + 1) - f (k + 1)) := by
      rw [coeff_succ_terminating hα (show k + 1 ≤ n by omega),
        mul_left_comm (coeff α n (k + 1)), coeff_mul_end_factor hα (show k + 1 ≤ n by omega)]
      congr 1
      dsimp [v]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hs]
    dsimp [b]
    ring
  have hpoint (r : ℕ) (hkr : k + 1 ≤ r) (hr : r ≤ n) :
      v * coeff α n r - coeff α n (r + 1) ≤ v * f r := by
    have hkr' : (k : ℝ) + 1 ≤ r := by exact_mod_cast hkr
    have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
    have hratio : v ≤ ((r : ℝ) - α) / (r + 1) := by
      dsimp [v]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ α + 1 by linarith) (sub_nonneg.mpr hkr')]
    have hend : 0 ≤ ((n : ℝ) - r) / ((n : ℝ) - r + α - 1) :=
      div_nonneg (sub_nonneg.mpr hr') (by linarith)
    have hc : 0 ≤ coeff α n r := (coeff_pos hα hα₂ (by omega) hr).le
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hend) hc
    rw [← coeff_succ_terminating hα hr, mul_left_comm (coeff α n r),
      coeff_mul_end_factor hα hr] at h
    change v * (coeff α n r - f r) ≤ coeff α n (r + 1) at h
    linarith
  have hb : 0 < b := mul_pos hv
    (div_pos (mul_pos (signed_multichoose_pos hα hα₂ (by omega)) (multichoose_pos ht _))
      (multichoose_pos hα₀ _))
  have hsum :
      (∑ i ∈ range m, coeff α n (i + 2) *
        (v * coeff α n (k + (i + 2)) - coeff α n (k + (i + 2) + 1))) < b := by
    let d : ℝ := v * multichoose (-α) (k + 1) / multichoose α n
    have hd : 0 < d := div_pos (mul_pos hv (signed_multichoose_pos hα hα₂ (by omega)))
      (multichoose_pos hα₀ _)
    calc
      _ ≤ ∑ i ∈ range m, coeff α n (i + 2) * (v * f (k + (i + 2))) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        have hi'' : i < n - k - 1 := hi'
        exact mul_le_mul_of_nonneg_left (hpoint _ (by omega) (by omega))
          (coeff_pos hα hα₂ (by omega) (by omega)).le
      _ ≤ ∑ i ∈ range m, d *
          (multichoose (-α) (i + 2) * multichoose (α - 1) (m - 1 - i)) := by
        apply sum_le_sum
        intro i hi
        have hi' : i < n - k - 1 := mem_range.mp hi
        have h₁ := coeff_le_multichoose hα hα₂ (show 2 ≤ i + 2 by omega)
          (show i + 2 ≤ n by omega)
        have h₂ := signed_multichoose_le hα hα₂ (show 2 ≤ k + 1 by omega)
          (show k + 1 ≤ k + (i + 2) by omega)
        have hp : 0 ≤ coeff α n (i + 2) := (coeff_pos hα hα₂ (by omega) (by omega)).le
        have hq : 0 ≤ multichoose (-α) (k + 1) := (signed_multichoose_pos hα hα₂ (by omega)).le
        have hg : 0 ≤ multichoose (α - 1) (m - 1 - i) := (multichoose_pos ht _).le
        have hs := mul_le_mul h₂ h₁ hp hq
        have hfinal :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hv.le)
              (multichoose_pos hα₀ n).le) hg
        dsimp only [f, d]
        rw [show n - (k + (i + 2)) = m - 1 - i by dsimp [m]; omega]
        convert hfinal using 1 <;> ring
      _ < b := by
        rw [← mul_sum, sum_multichoose_lag_tail α hm]
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        have hcap : (α - 1) + (2 - α) / ((m : ℝ) + 1) < 1 := by
          have hdiv : (2 - α) / ((m : ℝ) + 1) < 2 - α := by
            apply (div_lt_iff₀ (by positivity)).2
            nlinarith [mul_pos (show 0 < 2 - α by linarith) hm']
          linarith
        have hcompare := mul_lt_mul_of_pos_left
          (mul_lt_of_lt_one_left (multichoose_pos ht m) hcap) hd
        convert hcompare using 1
        change v * (multichoose (-α) (k + 1) * multichoose (α - 1) (n - (k + 1)) /
          multichoose α n) = d * multichoose (α - 1) m
        rw [show n - (k + 1) = m by dsimp [m]; omega]
        dsimp [d]
        ring
  have hA : b < normalizer α n * b := by
    simpa using mul_lt_mul_of_pos_right (one_lt_normalizer hα (by omega)) hb
  have heq : v * beta α n k - beta α n (k + 1) =
      normalizer α n * b -
        ∑ i ∈ range m, coeff α n (i + 2) *
          (v * coeff α n (k + (i + 2)) - coeff α n (k + (i + 2) + 1)) := by
    have htail :
        (∑ i ∈ range m, coeff α n (i + 2) *
          (v * coeff α n (k + (i + 2)) - coeff α n (k + (i + 2) + 1))) =
        v * (∑ i ∈ range m, coeff α n (i + 2) * coeff α n (k + (i + 2))) -
          ∑ i ∈ range m, coeff α n (i + 2) * coeff α n (k + 1 + (i + 2)) := by
      simp_rw [mul_sub, sum_sub_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · exact sum_congr rfl fun i _ => by
          rw [show k + (i + 2) + 1 = k + 1 + (i + 2) by omega]
    rw [beta_split α n k m (by dsimp [m]; omega),
      beta_split α n (k + 1) m (by dsimp [m]; omega), ← hhead, htail]
    change _ = normalizer α n * (v * coeff α n (k + 1) - coeff α n (k + 1 + 1)) - _
    ring
  change beta α n (k + 1) < v * beta α n k
  exact sub_pos.mp (heq.symm ▸ sub_pos.mpr (hsum.trans hA))

/-- The weight multiplying the Chebyshev partial sums after Abel summation. -/
def lagWeight (α : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * (k + 1) * beta α n k

@[simp]
private theorem lagWeight_terminal (α : ℝ) (n : ℕ) : lagWeight α n n = 0 := by
  simp [lagWeight, beta]

/-- The quadratic lag weights strictly decrease, including the last step to zero. -/
theorem lagWeight_succ_lt {α : ℝ} {n k : ℕ} (hα : 1 < α) (hα₂ : α < 2)
    (hk : 1 ≤ k) (hkn : k < n) : lagWeight α n (k + 1) < lagWeight α n k := by
  have hc := coeff_pos hα hα₂ (show 2 ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
  have hb : 0 < beta α n k := hc.trans_le (coeff_le_beta hα hα₂ hk hkn)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  by_cases h : k + 1 < n
  · have h₁ := mul_lt_mul_of_pos_left (beta_succ_lt hα hα₂ hk h)
      (show 0 < ((k : ℝ) + 1) * (k + 2) by positivity)
    have hd : (k : ℝ) + 2 ≠ 0 := by positivity
    have he : ((k : ℝ) + 1) * (k + 2) *
        ((((k : ℝ) + 1 - α) / (k + 2)) * beta α n k) =
        ((k : ℝ) + 1) * ((k : ℝ) + 1 - α) * beta α n k := by
      field_simp [hd]
    rw [he] at h₁
    have h₂ := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (show (k : ℝ) + 1 - α < k by linarith)
        (show 0 < (k : ℝ) + 1 by positivity)) hb
    unfold lagWeight
    push_cast
    convert h₁.trans h₂ using 1 <;> ring
  · rw [show k + 1 = n by omega, lagWeight_terminal]
    unfold lagWeight
    positivity

/-- The first `i` terms of the Chebyshev sum with reciprocal linear weights. -/
def chebyshevPartial (i : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range i, (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x / ((j : ℝ) + 2)

@[simp]
theorem chebyshevPartial_one (x : ℝ) : chebyshevPartial 1 x = 1 / 2 := by
  simp [chebyshevPartial, Polynomial.Chebyshev.U_zero]

/-- Finite Abel summation expresses the evaluated sign polynomial in terms of
the consecutive drops of the quadratic lag weights. -/
private theorem Q_eval_eq_abel (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (Q α n).eval x = ∑ i ∈ range (n - 1),
      (lagWeight α n (i + 1) - lagWeight α n (i + 2)) * chebyshevPartial (i + 1) x := by
  let f : ℕ → ℝ := fun i => lagWeight α n (i + 1)
  let g : ℕ → ℝ := fun i =>
    (Polynomial.Chebyshev.U ℝ (i : ℤ)).eval x / ((i : ℝ) + 2)
  have hf : f (n - 1) = 0 := by
    dsimp [f]
    rw [Nat.sub_add_cancel hn, lagWeight_terminal]
  have h := sum_range_by_parts f g (n - 1 + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel, hf, zero_mul, zero_sub, ← sum_neg_distrib,
    ← neg_mul, neg_sub] at h
  rw [sum_range_succ, hf, zero_mul, add_zero] at h
  change (∑ i ∈ range (n - 1), lagWeight α n (i + 1) *
    ((Polynomial.Chebyshev.U ℝ (i : ℤ)).eval x / ((i : ℝ) + 2))) =
      ∑ i ∈ range (n - 1),
        (lagWeight α n (i + 1) - lagWeight α n (i + 2)) * chebyshevPartial (i + 1) x at h
  rw [← h]
  simp only [Q, eval_finsetSum, eval_mul, eval_C]
  apply sum_congr rfl
  intro i _
  have hi : (i : ℝ) + 2 ≠ 0 := by positivity
  unfold lagWeight
  push_cast
  field_simp [hi]
  ring

/-- A common lower bound on the partial-sum differences, starting at the
second term, transfers to the endpoint difference with factor `a₂`. -/
theorem Q_sub_eval_neg_one_ge_of_partial {α x δ : ℝ} {n : ℕ}
    (hα : 1 < α) (hα₂ : α < 2) (hn : 2 ≤ n)
    (hpartial : ∀ i : ℕ, 2 ≤ i → i < n →
      δ ≤ chebyshevPartial i x - chebyshevPartial i (-1)) :
    δ * lagWeight α n 2 ≤ (Q α n).eval x - (Q α n).eval (-1) := by
  let a : ℕ → ℝ := lagWeight α n
  have hsum : (∑ i ∈ range (n - 2), (a (i + 2) - a (i + 3))) = a 2 := by
    have h := sum_range_sub' (fun i => a (i + 2)) (n - 2)
    simpa only [Nat.add_assoc, Nat.zero_add, show n - 2 + 2 = n by omega,
      show a n = 0 from lagWeight_terminal α n, sub_zero] using h
  rw [Q_eval_eq_abel α (by omega) x, Q_eval_eq_abel α (by omega) (-1), ← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [show n - 1 = (n - 2) + 1 by omega, sum_range_succ']
  simp only [zero_add, chebyshevPartial_one, sub_self, mul_zero, add_zero]
  change δ * a 2 ≤ _
  rw [← hsum, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hw : 0 ≤ a (i + 2) - a (i + 3) :=
    sub_nonneg.mpr (lagWeight_succ_lt hα hα₂ (show 1 ≤ i + 2 by omega)
      (show i + 2 < n by omega)).le
  change δ * (a (i + 2) - a (i + 3)) ≤
    (a (i + 2) - a (i + 3)) * (chebyshevPartial (i + 2) x - chebyshevPartial (i + 2) (-1))
  rw [mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hpartial _ (by omega) (by omega)) hw

private theorem neg_one_partial_formula (i : ℕ) :
    chebyshevPartial i (-1) = (if Even i then 0 else 1) -
      ∑ j ∈ range i, (-1 : ℝ) ^ j / ((j : ℝ) + 2) := by
  unfold chebyshevPartial
  simp only [Polynomial.Chebyshev.U_eval_neg_one, Int.cast_negOnePow_natCast,
    Int.cast_natCast]
  rw [← neg_one_geom_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have hj : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hj]
  ring

private theorem alternating_reciprocal_eq_integral (i : ℕ) :
    (∑ j ∈ range i, (-1 : ℝ) ^ j / ((j : ℝ) + 2)) =
      ∫ u : ℝ in 0..1, u * ∑ j ∈ range i, (-u) ^ j := by
  have hterm (u : ℝ) (j : ℕ) : u * (-u) ^ j = (-1 : ℝ) ^ j * u ^ (j + 1) := by
    rw [show -u = -1 * u by ring, mul_pow, pow_succ]
    ring
  simp_rw [mul_sum, hterm]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [Nat.cast_add, div_eq_mul_inv, add_assoc]
  · intro j _
    have hc : Continuous (fun u : ℝ => (-1 : ℝ) ^ j * u ^ (j + 1)) := by fun_prop
    exact hc.intervalIntegrable 0 1

/-- All endpoint partial sums are bounded by `log 2`. Even partial sums are
nonpositive, and odd partial sums are bounded by integrating a finite geometric series. -/
private theorem chebyshevPartial_neg_one_le_log_two (i : ℕ) :
    chebyshevPartial i (-1) ≤ Real.log 2 := by
  let f : ℝ → ℝ := fun u => u * ∑ j ∈ range i, (-u) ^ j
  have hf : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have hf_eq (u : ℝ) (hu : u ∈ Set.Icc 0 1) : f u = u * (1 - (-u) ^ i) / (1 + u) := by
    have h := geom_sum_mul_of_le_one (x := -u) (show -u ≤ 1 by linarith [hu.1]) i
    rw [sub_neg_eq_add] at h
    apply (eq_div_iff (by linarith [hu.1] : 1 + u ≠ 0)).2
    unfold f
    rw [mul_assoc, h]
  rw [neg_one_partial_formula, alternating_reciprocal_eq_integral]
  change (if Even i then 0 else 1) - (∫ u in (0 : ℝ)..1, f u) ≤ Real.log 2
  split_ifs with hi
  · have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..1, f u := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro u hu
      rw [hf_eq u hu]
      have hpow : (-u) ^ i ≤ 1 := by
        rw [hi.neg_pow]
        exact pow_le_one₀ hu.1 hu.2
      exact div_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hpow)) (by linarith [hu.1])
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  · have hodd := Nat.not_even_iff_odd.mp hi
    let g : ℝ → ℝ := fun u => (u + 1)⁻¹
    have hg : IntervalIntegrable g MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      apply (continuous_id.add continuous_const).continuousOn.inv₀
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      intro u hu
      change u + 1 ≠ 0
      linarith [hu.1]
    have hg_int : (∫ u in (0 : ℝ)..1, g u) = Real.log 2 := by
      unfold g
      rw [intervalIntegral.integral_comp_add_right]
      norm_num [integral_inv_of_pos]
    have hcomp : (∫ u in (0 : ℝ)..1, 1 - g u) ≤ ∫ u in (0 : ℝ)..1, f u := by
      apply intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const.sub hg) hf
      intro u hu
      rw [hf_eq u hu, hodd.neg_pow, sub_neg_eq_add]
      dsimp [g]
      have hd : 0 < 1 + u := by linarith [hu.1]
      rw [show (u + 1)⁻¹ = 1 / (1 + u) by rw [add_comm, one_div],
        le_div_iff₀ hd]
      have h₁ : (1 - 1 / (1 + u)) * (1 + u) = u := by
        field_simp
        ring
      rw [h₁]
      nlinarith [mul_nonneg hu.1 (pow_nonneg hu.1 i)]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hg, integral_one, hg_int] at hcomp
    linarith

/-- The (71/100) bound for the Chebyshev partial sums suffices for the
(1/100) weighted endpoint margin. -/
theorem Q_sub_eval_neg_one_ge_cent_of_partial {α x : ℝ} {n : ℕ}
    (hα : 1 < α) (hα₂ : α < 2) (hn : 2 ≤ n)
    (hpartial : ∀ i : ℕ, 2 ≤ i → i < n → (71 : ℝ) / 100 ≤ chebyshevPartial i x) :
    (1 / 100 : ℝ) * lagWeight α n 2 ≤ (Q α n).eval x - (Q α n).eval (-1) := by
  apply Q_sub_eval_neg_one_ge_of_partial hα hα₂ hn
  intro i hi hin
  have hlog := Real.log_two_lt_d9
  linarith [hpartial i hi hin, chebyshevPartial_neg_one_le_log_two i]

private theorem lagWeight_two_ge_coeff_product {α : ℝ} {n : ℕ}
    (hα : 1 < α) (hα₂ : α < 2) (hn : 3 ≤ n) :
    normalizer α n * (α - 1) * (2 - α) *
        ((((n : ℝ) - 1) / ((n : ℝ) - 1 + α - 1)) *
         (((n : ℝ) - 2) / ((n : ℝ) - 2 + α - 1))) ≤ lagWeight α n 2 := by
  have hc : 6 * coeff α n 3 =
      normalizer α n * (α - 1) * (2 - α) *
        ((((n : ℝ) - 1) / ((n : ℝ) - 1 + α - 1)) *
         (((n : ℝ) - 2) / ((n : ℝ) - 2 + α - 1))) := by
    have hone : coeff α n 1 = -normalizer α n := by rw [coeff_one, normalizer, neg_div]
    rw [show (3 : ℕ) = 2 + 1 by rfl, coeff_succ_terminating hα (show 2 ≤ n by omega),
      show (2 : ℕ) = 1 + 1 by rfl, coeff_succ_terminating hα (show 1 ≤ n by omega), hone]
    norm_num
    ring
  rw [← hc]
  have h := mul_le_mul_of_nonneg_left
    (coeff_le_beta hα hα₂ (show 1 ≤ 2 by decide) (show 2 < n by omega))
    (show (0 : ℝ) ≤ 6 by norm_num)
  rw [show lagWeight α n 2 = 6 * beta α n 2 by norm_num [lagWeight]]
  exact h

/-- For degrees at least 163, the second lag meets the normalized lower bound
used to convert the Abel estimate into a quantitative endpoint margin. -/
private theorem normalized_lagWeight_two_gt {α : ℝ} {n : ℕ}
    (hα : 1 < α) (hα₂ : α < 2) (hn : 163 ≤ n) :
    (49 / 100 : ℝ) * (2 - α) < lagWeight α n 2 / (normalizer α n ^ 2 * (α - 1)) := by
  have hn' : (163 : ℝ) ≤ n := by exact_mod_cast hn
  have hA₀ := (zero_lt_one' ℝ).trans (one_lt_normalizer hα (show 2 ≤ n by omega))
  have hα₀ : 0 < α := by linarith
  have hα₁ : 0 < α - 1 := by linarith
  have hA₂ : normalizer α n < 2 := by
    refine lt_trans ?_ hα₂
    unfold normalizer
    apply (div_lt_iff₀ (by linarith)).2
    nlinarith [mul_pos hα₀ hα₁]
  let d₁ : ℝ := ((n : ℝ) - 1) / ((n : ℝ) - 1 + α - 1)
  let d₂ : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 2 + α - 1)
  have hd₁ : ((n : ℝ) - 1) / n ≤ d₁ := by
    apply div_le_div_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hd₂ : ((n : ℝ) - 2) / ((n : ℝ) - 1) ≤ d₂ := by
    apply div_le_div_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hprod : ((n : ℝ) - 2) / n ≤ d₁ * d₂ := by
    have h := mul_le_mul hd₁ hd₂ (div_nonneg (by linarith) (by linarith))
      ((div_nonneg (by linarith) (by linarith)).trans hd₁)
    have hn₀ : (n : ℝ) ≠ 0 := by linarith
    have hn₁ : (n : ℝ) - 1 ≠ 0 := by linarith
    rwa [show ((n : ℝ) - 1) / n * (((n : ℝ) - 2) / ((n : ℝ) - 1)) =
      ((n : ℝ) - 2) / n by field_simp [hn₀, hn₁]] at h
  have hlarge : (49 / 100 : ℝ) * 2 < ((n : ℝ) - 2) / n := by
    apply (lt_div_iff₀ (by linarith)).2
    linarith
  have hsmall : (49 / 100 : ℝ) * normalizer α n < d₁ * d₂ :=
    (mul_lt_mul_of_pos_left hA₂ (by norm_num)).trans (hlarge.trans_le hprod)
  have hcompare := mul_lt_mul_of_pos_left hsmall
    (mul_pos (mul_pos hA₀ hα₁) (show 0 < 2 - α by linarith))
  have hbound : normalizer α n * (α - 1) * (2 - α) * (d₁ * d₂) ≤ lagWeight α n 2 :=
    lagWeight_two_ge_coeff_product hα hα₂ (by omega)
  apply (lt_div_iff₀ (mul_pos (sq_pos_of_pos hA₀) hα₁)).2
  convert hcompare.trans_le hbound using 1
  ring

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
