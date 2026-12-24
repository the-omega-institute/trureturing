/- GID: D5/S3/HilbertOperators/CenteredUnitaryConjugation
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/CenteredUnitaryConjugation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the centered unitary conjugation remainder by a double commutator. -/

module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.NoncommRing

/-!
Omega original.

The centered average of two opposite conjugations is controlled by the double
commutator with the self-adjoint generator.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex NormedSpace

namespace D5.S3.HilbertOperators.CenteredUnitaryConjugation

universe u

/-- A unital complex C⋆-algebra with a specified self-adjoint generator. -/
structure System where
  carrier : Type u
  [algebra : CStarAlgebra carrier]
  generator : selfAdjoint carrier

attribute [instance] System.algebra

private noncomputable def orbit {A : Type*} [CStarAlgebra A] (k y : A) (t : ℝ) : A :=
  exp (t • k) * y * exp ((-t) • k)

/-- The orbit of an element under conjugation by the unitary exponential. -/
noncomputable def conjugation (s : System) (input : ℝ × s.carrier) : s.carrier :=
  let k := I • (s.generator : s.carrier)
  exp (input.1 • k) * input.2 * exp ((-input.1) • k)

private theorem orbit_derivative {A : Type*} [CStarAlgebra A] (k y : A) (t : ℝ) :
    HasDerivAt (orbit k y) (orbit k ⁅k, y⁆ t) t := by
  have hRight : HasDerivAt (fun r : ℝ => exp ((-r) • k))
      ((-k) * exp ((-t) • k)) t := by
    simpa only [smul_neg, neg_smul] using (hasDerivAt_exp_smul_const' (-k) t)
  unfold orbit
  convert ((hasDerivAt_exp_smul_const k t).mul_const y).mul hRight using 1
  simp only [Ring.lie_def, mul_sub, sub_mul, neg_mul, mul_neg]
  noncomm_ring

private theorem orbit_norm {A : Type*} [CStarAlgebra A] {k : A}
    (hk : k ∈ skewAdjoint A) (y : A) (t : ℝ) : ‖orbit k y t‖ = ‖y‖ := by
  have hUnit (r : ℝ) : exp (r • k) ∈ unitary A := by
    let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    apply exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff] at hk ⊢
    rw [star_smul, star_trivial, hk, smul_neg]
  unfold orbit
  rw [CStarRing.norm_mul_mem_unitary _ (hUnit (-t)), CStarRing.norm_mem_unitary_mul _ (hUnit t)]

private theorem centered_orbit_bound {A : Type*} [CStarAlgebra A] {k : A}
    (hk : k ∈ skewAdjoint A) (y : A) (t : ℝ) :
    ‖(1 / 2 : ℝ) • (orbit k y t + orbit k y (-t)) - y‖ ≤
      t ^ 2 / 2 * ‖⁅k, ⁅k, y⁆⁆‖ := by
  let f (r : ℝ) : A := (1 / 2 : ℝ) • (orbit k y r + orbit k y (-r))
  let d := ⁅k, y⁆
  let bound := ‖⁅k, d⁆‖
  have hDerivative (r : ℝ) :
      HasDerivAt f ((1 / 2 : ℝ) • (orbit k d r - orbit k d (-r))) r := by
    have hTime : HasDerivAt (fun v : ℝ => -v) (-1) r :=
      (hasDerivAt_id r).neg
    have hNeg := HasDerivAt.scomp r (orbit_derivative k y (-r)) hTime
    simpa only [f, d, Function.comp_def, Pi.add_def, Pi.smul_def, neg_smul, one_smul,
      sub_eq_add_neg] using ((orbit_derivative k y r).add hNeg).const_smul (1 / 2 : ℝ)
  have hEven : f (-t) = f t := by simp [f, add_comm]
  have hZero : f 0 = y := by
    simp only [f, orbit, zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one]
    rw [← two_smul ℝ y, smul_smul]
    norm_num
  have hPositive (r : ℝ) (hr : 0 ≤ r) : ‖f r - f 0‖ ≤ r ^ 2 / 2 * bound := by
    have hSpeed (v : ℝ) (hv : v ∈ Set.Ioo 0 r) : ‖deriv f v‖ ≤ v * bound := by
      have hMean : ‖orbit k d v - orbit k d (-v)‖ ≤ bound * ‖v - -v‖ := by
        refine (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
          (fun x _ => (orbit_derivative k d x).differentiableAt) (fun x _ => ?_)
          (Set.mem_univ (-v)) (Set.mem_univ v)
        rw [(orbit_derivative k d x).deriv, orbit_norm hk]
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hv.1] : 0 ≤ v - -v)] at hMean
      rw [(hDerivative v).deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      calc
        (1 / 2 : ℝ) * ‖orbit k d v - orbit k d (-v)‖ ≤
            (1 / 2 : ℝ) * (bound * (v - -v)) := mul_le_mul_of_nonneg_left hMean (by norm_num)
        _ = v * bound := by ring
    have hIntegral := norm_sub_le_integral_of_norm_deriv_le_of_le hr
      (fun x _ => (hDerivative x).continuousAt.continuousWithinAt)
      (fun x _ => (hDerivative x).differentiableAt.differentiableWithinAt)
      (Filter.Eventually.of_forall hSpeed)
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun x : ℝ => x * bound) 0 r)
    simpa [intervalIntegral.integral_mul_const, integral_id] using hIntegral
  rcases le_total 0 t with ht | ht
  · simpa only [hZero] using hPositive t ht
  · simpa only [hEven, hZero, neg_sq] using hPositive (-t) (neg_nonneg.mpr ht)

/-- Symmetrizing the unitary conjugations at opposite times gives an error bounded
by the squared time times half the norm of the double commutator. -/
theorem centered_bound (s : System) :
    let observe := conjugation s
    ∀ (y : s.carrier) (t : ℝ),
      ‖(1 / 2 : ℝ) • (observe (t, y) + observe (-t, y)) - y‖ ≤
        t ^ 2 / 2 * ‖⁅(s.generator : s.carrier), ⁅(s.generator : s.carrier), y⁆⁆‖ := by
  dsimp only
  intro y t
  let x : s.carrier := s.generator
  have hSkew : I • x ∈ skewAdjoint s.carrier :=
    s.generator.prop.smul_mem_skewAdjoint conj_I
  have hComm : ⁅I • x, ⁅I • x, y⁆⁆ = -⁅x, ⁅x, y⁆⁆ := by
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [← mul_smul, Complex.I_mul_I, neg_smul, one_smul]
  simpa only [conjugation, orbit, hComm, norm_neg, x] using centered_orbit_bound hSkew y t

end D5.S3.HilbertOperators.CenteredUnitaryConjugation
