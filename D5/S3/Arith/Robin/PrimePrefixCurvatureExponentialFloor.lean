/- GID: D5/S3/Arith/Robin/PrimePrefixCurvatureExponentialFloor
   generality: I
   mirror-B: D5/B/S3/Arith/Robin/PrimePrefixCurvatureExponentialFloor
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: The literal curvature times exp is strictly increasing from one half and has a strict whole-axis exponential floor. -/

import D5.S3.Arith.Robin.PrimePrefixPhiCurvature
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.Probability.Moments.MGFAnalytic

/-!
PrimorialGlobalLaplaceEnvelope supplies Phi and its first derivative.
PrimePrefixPhiCurvature supplies the literal second derivative, its
continuity and zero value, and its positive-axis closed form.

The new exponential-polynomial sign chain proves that exp(v)*Phi''(v)
strictly increases on the entire nonnegative axis from its literal zero
value 1/2. The resulting positive remainder is the exact density used
by the original A exponential-floor bound. No Robin signed tail or RH
acceptance is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set Filter MeasureTheory
open scoped Topology Interval
open D5.S3.Arith.Robin.PrimorialGlobalLaplaceEnvelope

namespace D5.S3.Arith.Robin.PrimePrefixCurvatureExponentialFloor

open D5.S3.Arith.Robin.PrimePrefixPhiCurvature
  (B continuous_B B_zero actualPhi_second_derivative rate_eq B_closed)

/-- The literal curvature after the fixed unit-rate exponential floor. -/
def curvatureRemainder (v : ℝ) : ℝ :=
  deriv (deriv actualPhi) v - Real.exp (-v)/2

def tiltedB (v : ℝ) : ℝ := Real.exp v * B v

private def exponentialGap (v : ℝ) : ℝ :=
  Real.exp v - Real.exp (-v) - 2*v

private theorem hasDerivAt_exponentialGap (v : ℝ) :
    HasDerivAt exponentialGap (Real.exp v+Real.exp (-v)-2) v := by
  have h := ((Real.hasDerivAt_exp v).sub ((hasDerivAt_id v).neg.exp)).sub
    ((hasDerivAt_id v).const_mul 2)
  apply h.congr_deriv
  dsimp
  ring

private theorem exponentialGap_derivative_pos {v : ℝ} (hv : 0 < v) :
    0 < Real.exp v+Real.exp (-v)-2 := by
  have he : 1 < Real.exp v := by simpa using Real.exp_lt_exp.mpr hv
  have hformula : Real.exp v+Real.exp (-v)-2 =
      (Real.exp v-1)^2/Real.exp v := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [hformula]
  exact div_pos (pow_pos (sub_pos.mpr he) 2) (Real.exp_pos v)

private theorem exponentialGap_strictMono :
    StrictMonoOn exponentialGap (Ici (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (show ContinuousOn exponentialGap (Ici (0 : ℝ)) from
      (show Continuous exponentialGap by unfold exponentialGap; fun_prop).continuousOn)
  intro v hv
  have hv0 : 0 < v := by simpa only [interior_Ici, mem_Ioi] using hv
  rw [(hasDerivAt_exponentialGap v).deriv]
  exact exponentialGap_derivative_pos hv0

private theorem exponentialGap_pos {v : ℝ} (hv : 0 < v) :
    0 < exponentialGap v := by
  have h := exponentialGap_strictMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv.le) hv
  simpa [exponentialGap] using h

private theorem tiltedB_closed {v : ℝ} (hv : 0 < v) :
    tiltedB v = actualPhi v*(v-1+Real.exp (-v))/v^2 := by
  unfold tiltedB
  rw [B_closed hv]
  have he : Real.exp v*Real.exp (-v) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    Real.exp v*(actualPhi v*Real.exp (-v)*(v-1+Real.exp (-v))/v^2)
        = (Real.exp v*Real.exp (-v))*
          (actualPhi v*(v-1+Real.exp (-v)))/v^2 := by ring
    _ = actualPhi v*(v-1+Real.exp (-v))/v^2 := by rw [he]; ring

theorem hasDerivAt_tiltedB {v : ℝ} (hv : 0 < v) :
    HasDerivAt tiltedB
      (actualPhi v*(1-2*v*Real.exp (-v)-Real.exp (-v)^2)/v^3) v := by
  have hclosed : HasDerivAt
      (fun w : ℝ => actualPhi w*(w-1+Real.exp (-w))/w^2)
      (actualPhi v*(1-2*v*Real.exp (-v)-Real.exp (-v)^2)/v^3) v := by
    have hnum := (hasDerivAt_actualPhi v).mul
      (((hasDerivAt_id v).sub_const 1).add ((hasDerivAt_id v).neg.exp))
    have h := hnum.div ((hasDerivAt_id v).pow 2) (pow_ne_zero 2 hv.ne')
    apply h.congr_deriv
    dsimp
    rw [rate_eq hv.ne']
    field_simp [hv.ne']
    <;> ring
  apply hclosed.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hv] with w hw
  exact tiltedB_closed (show 0 < w from hw)

private theorem tiltedB_derivative_pos {v : ℝ} (hv : 0 < v) :
    0 < deriv tiltedB v := by
  have he : Real.exp (-v)*Real.exp v = 1 := by
    rw [← Real.exp_add]
    simp
  have hid : 1-2*v*Real.exp (-v)-Real.exp (-v)^2 =
      Real.exp (-v)*exponentialGap v := by
    unfold exponentialGap
    nlinarith [he]
  rw [(hasDerivAt_tiltedB hv).deriv, hid]
  exact div_pos
    (mul_pos (actualPhi_pos v) (mul_pos (Real.exp_pos (-v)) (exponentialGap_pos hv)))
    (pow_pos hv 3)

private theorem tiltedB_strictMono : StrictMonoOn tiltedB (Ici (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    ((Real.continuous_exp.mul continuous_B).continuousOn)
  intro v hv
  exact tiltedB_derivative_pos (by simpa only [interior_Ici, mem_Ioi] using hv)

private theorem floor_lt {v : ℝ} (hv : 0 < v) :
    Real.exp (-v)/2 < deriv (deriv actualPhi) v := by
  have h := tiltedB_strictMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv.le) hv
  have hz : tiltedB 0 = (1/2 : ℝ) := by simp [tiltedB, B_zero]
  rw [hz] at h
  unfold tiltedB at h
  have hm := mul_lt_mul_of_pos_left h (Real.exp_pos (-v))
  have he : Real.exp (-v)*Real.exp v = 1 := by
    rw [← Real.exp_add]
    simp
  rw [actualPhi_second_derivative]
  rw [← mul_assoc, he, one_mul] at hm
  simpa only [div_eq_mul_inv, one_mul] using hm

/-- Exact positive remainder for the same literal actual Phi on the whole positive axis. -/
theorem result :
    StrictMonoOn (fun v : ℝ => Real.exp v*deriv (deriv actualPhi) v)
      (Ici (0 : ℝ)) ∧
    (∀ v : ℝ, 0 < v →
      Real.exp (-v)/2 < deriv (deriv actualPhi) v ∧
      0 < curvatureRemainder v) ∧
    curvatureRemainder 0 = 0 := by
  have hfun : (fun v : ℝ => Real.exp v*deriv (deriv actualPhi) v) = tiltedB := by
    funext v
    rw [actualPhi_second_derivative]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact tiltedB_strictMono
  · intro v hv
    have hf := floor_lt hv
    exact ⟨hf, sub_pos.mpr hf⟩
  · simp [curvatureRemainder, actualPhi_second_derivative, B_zero]

end D5.S3.Arith.Robin.PrimePrefixCurvatureExponentialFloor
