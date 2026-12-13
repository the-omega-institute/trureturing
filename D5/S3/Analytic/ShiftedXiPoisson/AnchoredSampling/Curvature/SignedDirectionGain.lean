/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SignedDirectionGain
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SignedDirectionGain
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Directional gain at fixed weak-gap recovery depths. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness

/-! The optimizing direction of the actual Hessian at fixed weak-gap recovery depths. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit

private theorem exact_directional_minimum {A B Q : ℝ} (hDiag : Q < A) :
    let D := A - Q
    let E := 2 * B^2 / (Real.sqrt (D^2 + 4 * B^2) + D)
    let s := Real.sqrt (B^2 + (D+E)^2)
    let a := -B/s
    let b := (D+E)/s
    0 ≤ E ∧ 0 < b ∧ a^2+b^2 = 1 ∧
      A*a^2+2*B*a*b+Q*b^2 = Q-E ∧
      ∀ u v : ℝ, u^2+v^2=1 → Q-E ≤ A*u^2+2*B*u*v+Q*v^2 := by
  intro D E s a b
  have hD : 0 < D := sub_pos.mpr hDiag
  let r := Real.sqrt (D^2+4*B^2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r^2 = D^2+4*B^2 := Real.sq_sqrt (by positivity)
  have hSum : 0 < r+D := add_pos_of_nonneg_of_pos hr0 hD
  have hE0 : 0 ≤ E := div_nonneg (by positivity) hSum.le
  have hEform : E = (r-D)/2 := by
    apply (div_eq_iff hSum.ne').mpr
    nlinarith only [hr]
  have hRoot : E*(D+E) = B^2 := by rw [hEform]; nlinarith only [hr]
  let T := D+E
  have hT : 0 < T := add_pos_of_pos_of_nonneg hD hE0
  have hs2 : s^2 = B^2+T^2 := Real.sq_sqrt (by positivity)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity : 0 < B^2+T^2)
  have ha : a*s = -B := div_mul_cancel₀ _ hs.ne'
  have hb : b*s = T := div_mul_cancel₀ _ hs.ne'
  have hUnit : a^2+b^2 = 1 := by
    dsimp [a,b]
    rw [div_pow,div_pow,← add_div,neg_sq,hs2,div_self (by positivity)]
  have hSquare (u v : ℝ) (hUV : u^2+v^2=1) :
      (A*u^2+2*B*u*v+Q*v^2-(Q-E))*T = (T*u+B*v)^2 := by
    change E*T = B^2 at hRoot
    have hT' : T = A-Q+E := rfl
    calc
      _ = T*(T*u^2+2*B*u*v+E*v^2) := by
        rw [hT']
        linear_combination (Q-E)*(A-Q+E)*hUV
      _ = _ := by linear_combination v^2*hRoot
  have hab : T*a+B*b = 0 := by
    apply mul_right_cancel₀ hs.ne'
    calc
      (T*a+B*b)*s = T*(a*s)+B*(b*s) := by ring
      _ = 0 := by rw [ha,hb]; ring
      _ = 0*s := by ring
  refine ⟨hE0,div_pos hT hs,hUnit,?_,?_⟩
  · have h := hSquare a b hUnit
    rw [hab,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hT.ne')
  · intro u v hUV
    have h := hSquare u v hUV
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (h.symm ▸ sq_nonneg (T*u+B*v)) hT)

private theorem radial_numerator_slope {rho g : ℝ} (hrho : anchorRadialNumerator rho = 0)
    (hg : g ≠ 0) :
    -anchorRadialNumerator (rho*(1-g))/g =
      rho*(-76+106*rho-72*rho^2) - (53-72*rho)*rho^2*g - 24*rho^3*g^2 := by
  apply (div_eq_iff hg).2
  unfold anchorRadialNumerator at hrho ⊢
  linear_combination -hrho

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
