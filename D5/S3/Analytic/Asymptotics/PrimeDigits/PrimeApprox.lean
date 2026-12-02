/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit inclusive and strict prime-count estimates from a Chebyshev psi bound. -/

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real MeasureTheory Set intervalIntegral
open scoped Nat.Prime Chebyshev
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace Hyman

/-- The real inequality supplied by the repository's Schoenfeld theorem. -/
def PsiEstimate : Prop :=
  ∀ x : ℝ, 5000 ≤ x → |Chebyshev.psi x - x| ≤ (7 / 8 : ℝ) * √x * (log x)^2

def li (x : ℝ) : ℝ := if 2 ≤ x then ∫ t in 2..x, 1 / log t else 0

def primesLT (x : ℝ) : ℝ := Nat.primeCounting' ⌈x⌉₊

theorem log_two_half : (1 / 2 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]

theorem log_ten_bounds : 2 < log 10 ∧ log 10 < 3 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9, (show (5 / 2 : ℝ)^3 < (exp 1)^3 from
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide : 3 ≠ 0))]

private theorem log_base_bounds : 2 ≤ log 5000 ∧ log 5000 ≤ 10 := by
  constructor
  · exact log_ten_bounds.1.le.trans (Real.log_le_log (by norm_num) (by norm_num))
  · calc
      log 5000 ≤ log ((10 : ℝ)^4) := Real.log_le_log (by norm_num) (by norm_num)
      _ ≤ 10 := by
        rw [Real.log_pow]
        have h : log 10 < (5 / 2 : ℝ) := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have hp : (10 : ℝ)^2 < (exp 1)^5 := by
            calc
              (10 : ℝ)^2 < (8 / 3 : ℝ)^5 := by norm_num
              _ ≤ (exp 1)^5 := by gcongr; linarith [Real.exp_one_gt_d9]
          have he : (exp (5 / 2))^2 = (exp 1)^5 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
            congr 1
            norm_num
          nlinarith [Real.exp_pos (5 / 2)]
        norm_num
        linarith

private theorem thetaEstimate (psiBound : PsiEstimate) {x : ℝ} (hx : 5000 ≤ x) :
    |Chebyshev.theta x - x| ≤ 2 * √x * (log x)^2 := by
  have hl := log_base_bounds.1.trans (Real.log_le_log (by norm_num) hx)
  have hs := Real.sqrt_nonneg x
  calc
    |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
      rw [show Chebyshev.theta x - x = (Chebyshev.psi x - x) -
        (Chebyshev.psi x - Chebyshev.theta x) by ring]
      exact abs_sub _ _
    _ ≤ (7 / 8 : ℝ) * √x * (log x)^2 + 2 * √x * log x :=
      add_le_add (psiBound x hx) (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith))
    _ ≤ _ := by
      have h : 0 ≤ √x * (log x * (log x - 2)) :=
        mul_nonneg hs (mul_nonneg (by linarith) (by linarith))
      have h' : 0 ≤ √x * (log x)^2 := by positivity
      nlinarith only [h, h']

private theorem thetaErrorIntegrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ (Chebyshev.theta t - t) / (t * (log t)^2)) volume a b := by
  have ht : IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * (log t)^2)) volume a b :=
    ((Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set
      (show uIcc a b ⊆ Icc 2 b by rw [uIcc_of_le hab]; exact Icc_subset_Icc_left ha)).intervalIntegrable
  have hi : ContinuousOn (fun t : ℝ ↦ t / (t * (log t)^2)) (uIcc a b) := by
    intro t ht
    have h : 1 < t := by rw [uIcc_of_le hab] at ht; linarith [ht.1]
    have hn := ne_of_gt (lt_trans zero_lt_one h)
    have hl := (Real.log_pos h).ne'
    have hd := mul_ne_zero hn (pow_ne_zero 2 hl)
    fun_prop
  simpa only [sub_div] using ht.sub hi.intervalIntegrable

private theorem ratioDerivative (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun z ↦ z / log z) (1 / log t - t / (t * (log t)^2)) t := by
  have hn : t ≠ 0 := by linarith
  have hl := (Real.log_pos ht).ne'
  have hd := (hasDerivAt_id t).div (Real.hasDerivAt_log hn) hl
  change HasDerivAt (fun z ↦ z / log z) ((1 * log t - t * t⁻¹) / log t ^ 2) t at hd
  convert hd using 1
  field_simp

private theorem baseIntegral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / log t) =
      b / log b - a / log a + ∫ t in a..b, t / (t * (log t)^2) := by
  have hcont : ∀ t ∈ uIcc a b, 1 < t := by
    rw [uIcc_of_le hab]
    exact fun t ht ↦ ha.trans_le ht.1
  have h₁ : ContinuousOn (fun t : ℝ ↦ 1 / log t) (uIcc a b) := by
    intro t ht
    have h := hcont t ht
    have hn : t ≠ 0 := by linarith
    have hl := (Real.log_pos h).ne'
    fun_prop
  have h₂ : ContinuousOn (fun t : ℝ ↦ t / (t * (log t)^2)) (uIcc a b) := by
    intro t ht
    have h := hcont t ht
    have hn : t ≠ 0 := by linarith
    have hl := (Real.log_pos h).ne'
    have hd := mul_ne_zero hn (pow_ne_zero 2 hl)
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ ratioDerivative t (hcont t ht))
    (h₁.intervalIntegrable.sub h₂.intervalIntegrable)
  rw [intervalIntegral.integral_sub h₁.intervalIntegrable h₂.intervalIntegrable] at h
  linarith

private theorem AbelError {x : ℝ} (hx : 5000 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) - li x =
      ((Nat.primeCounting 5000 : ℝ) - li 5000) +
      (Chebyshev.theta x - x) / log x -
      (Chebyshev.theta 5000 - 5000) / log 5000 +
      ∫ t in 5000..x, (Chebyshev.theta t - t) / (t * (log t)^2) := by
  have hx₂ : 2 ≤ x := by linarith
  have ht (b : ℝ) (hb : 2 ≤ b) :=
    ((Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set
      (show uIcc 2 b ⊆ Icc 2 b from (uIcc_of_le hb).le)).intervalIntegrable
  have he := thetaErrorIntegrable (by norm_num : (2 : ℝ) ≤ 5000) hx
  have hθ : IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * (log t)^2))
      volume 5000 x := (ht 5000 (by norm_num)).symm.trans (ht x hx₂)
  have hid : IntervalIntegrable (fun t : ℝ ↦ t / (t * (log t)^2)) volume 5000 x := by
    simpa only [sub_div, sub_sub_cancel] using hθ.sub he
  have hlog (b : ℝ) (hb : 2 ≤ b) :
      IntervalIntegrable (fun t : ℝ ↦ 1 / log t) volume 2 b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hb] at ht
    have hp : 1 < t := by linarith [ht.1]
    have hn : t ≠ 0 := by linarith
    have hl := (Real.log_pos hp).ne'
    fun_prop
  have h₁ := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx₂
  have h₂ := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by norm_num : (2 : ℝ) ≤ 5000)
  rw [show ⌊(5000 : ℝ)⌋₊ = 5000 by norm_num] at h₂
  have h₃ := integral_add_adjacent_intervals (ht 5000 (by norm_num)) hθ
  have h₄ := integral_add_adjacent_intervals (hlog 5000 (by norm_num))
    ((hlog 5000 (by norm_num)).symm.trans (hlog x hx₂))
  have h₅ := baseIntegral (by norm_num : (1 : ℝ) < 5000) hx
  rw [li, if_pos hx₂, li, if_pos (by norm_num : (2 : ℝ) ≤ 5000)]
  simp only [sub_div]
  rw [intervalIntegral.integral_sub hθ hid]
  linarith

private theorem li_small {x : ℝ} (hx : x ≤ 5000) : li x ∈ Icc (0 : ℝ) 10000 := by
  by_cases h : 2 ≤ x
  · rw [li, if_pos h]
    have hpoint : ∀ t ∈ Icc 2 x, 0 ≤ 1 / log t ∧ 1 / log t ≤ 2 := by
      intro t ht
      have hl := log_two_half.trans_le (Real.log_le_log (by norm_num) ht.1)
      exact ⟨by positivity, (div_le_iff₀ (by linarith)).2 (by linarith)⟩
    refine ⟨integral_nonneg h (fun t ht ↦ (hpoint t ht).1), ?_⟩
    have hint : ContinuousOn (fun t : ℝ ↦ 1 / log t) (uIcc 2 x) := by
      rw [uIcc_of_le h]
      intro t ht
      have hp : 1 < t := by linarith [ht.1]
      have hn : t ≠ 0 := by linarith
      have hl := (Real.log_pos hp).ne'
      fun_prop
    calc
      _ ≤ ∫ _ in (2 : ℝ)..x, (2 : ℝ) :=
        integral_mono_on h hint.intervalIntegrable (intervalIntegrable_const) (fun t ht ↦ (hpoint t ht).2)
      _ ≤ _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith
  · simp [li, h]

private theorem prime_small {x : ℝ} (hx : x ≤ 5000) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ∈ Icc (0 : ℝ) 10000 := by
  have h : ⌊x⌋₊ ≤ 5000 := by
    simpa using Nat.floor_mono hx
  refine ⟨by positivity, ?_⟩
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 10000
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  exact_mod_cast (Nat.count_le (p := Nat.Prime)).trans (show ⌊x⌋₊ + 1 ≤ 10000 by omega)

private theorem endpointError (psiBound : PsiEstimate) {x : ℝ} (hx : 5000 ≤ x) :
    |(Chebyshev.theta x - x) / log x| ≤ 2 * √x * log x := by
  have hp : 0 < log x := Real.log_pos (by linarith)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  convert thetaEstimate psiBound hx using 1 <;> ring

private theorem integralError (psiBound : PsiEstimate) {x : ℝ} (hx : 5000 ≤ x) :
    |∫ t in 5000..x, (Chebyshev.theta t - t) / (t * (log t)^2)| ≤ 4 * √x := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 / √t) (uIcc 5000 x) := by
    rw [uIcc_of_le hx]
    intro t ht
    have hn : √t ≠ 0 := (Real.sqrt_pos.2 (by linarith [ht.1])).ne'
    fun_prop
  have hs : (∫ t in 5000..x, 2 / √t) = 4 * √x - 4 * √5000 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcont.intervalIntegrable
    rw [uIcc_of_le hx]
    intro t ht
    have hp : 0 < t := by linarith [ht.1]
    convert (Real.hasDerivAt_sqrt hp.ne').const_mul 4 using 1
    field_simp [(Real.sqrt_pos.2 hp).ne']
    <;> ring
  calc
    _ ≤ ∫ t in 5000..x, |(Chebyshev.theta t - t) / (t * (log t)^2)| :=
      intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ t in 5000..x, 2 / √t := by
      apply integral_mono_on hx (thetaErrorIntegrable (by norm_num) hx).abs hcont.intervalIntegrable
      intro t ht
      have hp : 0 < t := by linarith [ht.1]
      have hl : 0 < log t := Real.log_pos (by linarith [ht.1])
      have hden : 0 < t * (log t)^2 := by positivity
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
      convert thetaEstimate psiBound ht.1 using 1
      have hs₁ := Real.sq_sqrt hp.le
      field_simp [(Real.sqrt_pos.2 hp).ne']
      rw [hs₁]
    _ ≤ _ := by rw [hs]; linarith [Real.sqrt_nonneg 5000]

theorem primeApprox_le (psiBound : PsiEstimate) {x : ℝ} (hx : 1 ≤ x) :
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - li x| ≤ 12000 + 4 * √x * log x := by
  by_cases h : x ≤ 5000
  · have hp := prime_small h
    have hi := li_small h
    have hn : 0 ≤ 4 * √x * log x := by
      have := Real.log_nonneg hx
      positivity
    exact (abs_le.2 ⟨by linarith [hp.1, hi.2], by linarith [hp.2, hi.1]⟩ :
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - li x| ≤ 10000).trans (by linarith)
  have hb : (5000 : ℝ) ≤ x := le_of_not_ge h
  have hc : |(Nat.primeCounting 5000 : ℝ) - li 5000| ≤ 10000 := by
    have hp := prime_small (le_refl (5000 : ℝ))
    have hi := li_small (le_refl (5000 : ℝ))
    rw [show ⌊(5000 : ℝ)⌋₊ = 5000 by norm_num] at hp
    exact abs_le.2 ⟨by linarith [hp.1, hi.2], by linarith [hp.2, hi.1]⟩
  have hs : √(5000 : ℝ) ≤ 71 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hbase : 2 * √(5000 : ℝ) * log 5000 ≤ 1420 := by
    calc
      _ ≤ (2 : ℝ) * 71 * 10 := by gcongr <;> exact log_base_bounds.2
      _ = _ := by norm_num
  have hl := log_base_bounds.1.trans (Real.log_le_log (by norm_num) hb)
  have hm : 0 ≤ √x * (log x - 2) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  rw [AbelError hb]
  apply abs_le.2
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  obtain ⟨h₃, h₄⟩ := abs_le.1 (endpointError psiBound hb)
  obtain ⟨h₅, h₆⟩ := abs_le.1 ((endpointError psiBound (le_refl (5000 : ℝ))).trans hbase)
  obtain ⟨h₇, h₈⟩ := abs_le.1 (integralError psiBound hb)
  constructor <;> linarith

private theorem prime_count_endpoint {x : ℝ}  :
    |primesLT x - (Nat.primeCounting ⌊x⌋₊ : ℝ)| ≤ 1 := by
  have hlo : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
  have hhi : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.2 (by push_cast; exact (Nat.lt_floor_add_one x).le)
  rw [primesLT, Nat.primeCounting_eq_primeCounting'_succ]
  have hm := Nat.monotone_primeCounting' hhi
  have hn := Nat.monotone_primeCounting' hlo
  have hv : Nat.primeCounting' (⌊x⌋₊ + 1) ≤ Nat.primeCounting' ⌊x⌋₊ + 1 := by
    change Nat.count Nat.Prime (⌊x⌋₊ + 1) ≤ Nat.count Nat.Prime ⌊x⌋₊ + 1
    rw [Nat.count_succ]
    split <;> omega
  have h₁ : (Nat.primeCounting' ⌈x⌉₊ : ℝ) ≤ Nat.primeCounting' (⌊x⌋₊ + 1) := by exact_mod_cast hm
  have h₂ : (Nat.primeCounting' (⌊x⌋₊ + 1) : ℝ) ≤ (Nat.primeCounting' ⌈x⌉₊ : ℝ) + 1 := by
    exact_mod_cast (hv.trans (Nat.add_le_add_right hn 1))
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem primeApprox (psiBound : PsiEstimate) {x : ℝ} (hx : 1 ≤ x) :
    |primesLT x - li x| ≤ 12001 + 4 * √x * log x := by
  calc
    _ = |(primesLT x - (Nat.primeCounting ⌊x⌋₊ : ℝ)) +
      ((Nat.primeCounting ⌊x⌋₊ : ℝ) - li x)| := by ring_nf
    _ ≤ 1 + (12000 + 4 * √x * log x) :=
      (abs_add_le _ _).trans (add_le_add prime_count_endpoint (primeApprox_le psiBound hx))
    _ = _ := by ring

end Hyman
