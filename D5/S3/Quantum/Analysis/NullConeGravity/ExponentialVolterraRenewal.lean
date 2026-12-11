/- GID: D5/S3/Quantum/Analysis/NullConeGravity/ExponentialVolterraRenewal
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/ExponentialVolterraRenewal
   mirror-E: none(waiver:interval-identities-have-no-experimental-premise)
   anchors: []
   utility: none
   digest: Exact Volterra renewal and exponential responses for the radiation decay kernel. -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exponential Volterra renewal -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal

open MeasureTheory

noncomputable section

/-- The causal kernel in logarithmic time. -/
def kernel (x : ℝ) : ℝ := 3 / 8 * (Real.exp (-x / 4) - Real.exp (-3 * x / 4))

/-- The proposed resolvent evaluated at the lag from the source time. -/
def resolventAt (x y : ℝ) : ℝ := 3 / 16 * (1 - Real.exp (-(x - y)))

private theorem integral_exp_pair (x a b : ℝ) (h : b - a ≠ 0) :
    (∫ y in 0..x, Real.exp (-a * y) * Real.exp (-b * (x - y))) =
      (Real.exp (-a * x) - Real.exp (-b * x)) / (b - a) := by
  have hderiv (y : ℝ) : HasDerivAt
      (fun z : ℝ => Real.exp (-b * x + (b - a) * z) / (b - a))
      (Real.exp (-a * y) * Real.exp (-b * (x - y))) y := by
    have hf := (((hasDerivAt_id y).const_mul (b - a)).const_add (-b * x)).exp.div_const (b - a)
    convert hf using 1
    · rfl
    · simp only [id_eq, mul_one]
      rw [← Real.exp_add]
      have he : -a * y + -b * (x - y) = -b * x + (b - a) * y := by ring
      rw [he, mul_div_cancel_right₀ _ h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show -b * x + (b - a) * x = -a * x by ring]
  simp [sub_div]

private theorem renewal (x : ℝ) :
    resolventAt x 0 = kernel x + ∫ y in 0..x, kernel y * resolventAt x y := by
  have hi (a : ℝ) (ha : a ≠ 0) (ha' : 1 - a ≠ 0) :
      (∫ y in 0..x, Real.exp (-a * y) * (1 - Real.exp (-(x - y)))) =
        (Real.exp (-a * x) - 1) / (-a) -
          (Real.exp (-a * x) - Real.exp (-x)) / (1 - a) := by
    simp_rw [mul_sub, mul_one]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h0 := integral_exp_pair x a 0 (by simpa using ha)
    have h1 := integral_exp_pair x a 1 ha'
    simpa using congrArg₂ (· - ·) h0 h1
  simp only [kernel, resolventAt, sub_zero]
  have hf (y : ℝ) :
      3 / 8 * (Real.exp (-y / 4) - Real.exp (-3 * y / 4)) *
          (3 / 16 * (1 - Real.exp (-(x - y)))) =
        (3 / 8 * (3 / 16)) *
          (Real.exp (-(1 / 4 : ℝ) * y) * (1 - Real.exp (-(x - y))) -
            Real.exp (-(3 / 4 : ℝ) * y) * (1 - Real.exp (-(x - y)))) := by
    rw [show -y / 4 = -(1 / 4 : ℝ) * y by ring,
      show -3 * y / 4 = -(3 / 4 : ℝ) * y by ring]
    ring
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    hi (1 / 4) (by norm_num) (by norm_num), hi (3 / 4) (by norm_num) (by norm_num)]
  rw [show -x / 4 = -(1 / 4 : ℝ) * x by ring,
    show -3 * x / 4 = -(3 / 4 : ℝ) * x by ring]
  ring

private theorem exponential_response (x ν : ℝ) (hν : ν ≠ 0) (hν₁ : 1 - ν ≠ 0) :
    Real.exp (-ν * x) + (∫ y in 0..x, resolventAt x y * Real.exp (-ν * y)) =
      3 / (16 * ν) + 3 / (16 * (1 - ν)) * Real.exp (-x) +
        (1 - 3 / (16 * ν) - 3 / (16 * (1 - ν))) * Real.exp (-ν * x) := by
  have hf (y : ℝ) :
      resolventAt x y * Real.exp (-ν * y) =
        3 / 16 * (Real.exp (-ν * y) - Real.exp (-ν * y) * Real.exp (-(x - y))) := by
    unfold resolventAt
    ring
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h0 := integral_exp_pair x ν 0 (by simpa using hν)
  have h1 := integral_exp_pair x ν 1 hν₁
  rw [show (∫ y in 0..x, Real.exp (-ν * y)) = (Real.exp (-ν * x) - 1) / (-ν) by
    simpa using h0]
  rw [show (∫ y in 0..x, Real.exp (-ν * y) * Real.exp (-(x - y))) =
    (Real.exp (-ν * x) - Real.exp (-x)) / (1 - ν) by simpa using h1]
  field_simp
  ring

/-- The resolvent solves the renewal identity and transfers the three decay profiles exactly. -/
theorem renewal_and_responses (x : ℝ) :
    let observe := resolventAt x
    observe 0 = kernel x + (∫ y in 0..x, kernel y * observe y) ∧
    Real.exp (-(1 / 4 : ℝ) * x) + (∫ y in 0..x, observe y * Real.exp (-(1 / 4 : ℝ) * y)) =
      3 / 4 + 1 / 4 * Real.exp (-x) ∧
    Real.exp (-(3 / 4 : ℝ) * x) + (∫ y in 0..x, observe y * Real.exp (-(3 / 4 : ℝ) * y)) =
      1 / 4 + 3 / 4 * Real.exp (-x) ∧
    Real.exp (-(7 / 4 : ℝ) * x) + (∫ y in 0..x, observe y * Real.exp (-(7 / 4 : ℝ) * y)) =
      3 / 28 - 1 / 4 * Real.exp (-x) + 8 / 7 * Real.exp (-(7 / 4 : ℝ) * x) := by
  refine ⟨renewal x, ?_, ?_, ?_⟩
  · convert exponential_response x (1 / 4) (by norm_num) (by norm_num) using 1
    ring
  · convert exponential_response x (3 / 4) (by norm_num) (by norm_num) using 1
    ring
  · convert exponential_response x (7 / 4) (by norm_num) (by norm_num) using 1
    ring

end
end D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal
