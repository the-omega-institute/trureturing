/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/CenteredRate/EnergyBand
   generality: I
   mirror-B: none(waiver:shared-proof-helper-documented-by-its-consumers)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform area bound for a band around a tilted positive quadratic. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.CenteredRate.EnergyBand

noncomputable section

open Set MeasureTheory
open scoped ENNReal
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

/-- The area of an energy band for a tilted positive quadratic is linear in its width. -/
theorem tilted_ellipse_band_measure {H D : ℝ} (hH : 0 < H) (hD : 0 < D)
    (u ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (volume : Measure (ℝ × ℝ))
      {p | |H*p.1^2+D*p.2^2+u*(p.2-p.1)-1| ≤ ε} ≤
      ENNReal.ofReal ((3*Real.pi/(√H*√D))*ε) := by
  let v : ℝ × ℝ := (-u/(2*H),u/(2*D))
  let b := H*v.1^2+D*v.2^2
  let Q (p : ℝ × ℝ) := H*p.1^2+D*p.2^2
  let F (p : ℝ × ℝ) := Q p+u*(p.2-p.1)
  have hId (p : ℝ × ℝ) : Q (p+v) = F p+b := by
    dsimp [Q,F,b,v]
    field_simp [hH.ne',hD.ne']
    ring
  let lo := 1-ε+b
  let hi := 1+2*ε+b
  let U := {p | Q p < hi}
  let V := {p | Q p < lo}
  have hShift : MeasurePreserving (fun p => p+v) volume volume :=
    measurePreserving_add_right volume v
  have hUm : MeasurableSet U := measurableSet_lt (by dsimp [Q]; fun_prop) measurable_const
  have hVm : MeasurableSet V := measurableSet_lt (by dsimp [Q]; fun_prop) measurable_const
  have hSub : {p | |F p-1| ≤ ε} ⊆ (fun p => p+v) ⁻¹' (U \ V) := by
    intro p hp
    have hp' := abs_le.mp (show |F p-1| ≤ ε from hp)
    change Q (p+v) < hi ∧ ¬Q (p+v) < lo
    rw [hId]
    exact ⟨by dsimp [hi]; linarith only [hp'.2,hε], by dsimp [lo]; linarith only [hp'.1]⟩
  have hVle : V ⊆ U := fun _ hp => (show _ < lo from hp).trans (by dsimp [lo,hi]; linarith)
  have hU : volume U = ENNReal.ofReal (hi/(√H*√D))*NNReal.pi :=
    ellipse_slice_volume H D hi hH hD
  have hV : volume V = ENNReal.ofReal (lo/(√H*√D))*NNReal.pi :=
    ellipse_slice_volume H D lo hH hD
  have hVfin : volume V ≠ ⊤ := by rw [hV]; finiteness
  refine (measure_mono hSub).trans ?_
  rw [hShift.measure_preimage (hUm.diff hVm).nullMeasurableSet, measure_sdiff hVle hVm.nullMeasurableSet hVfin,
    hU,hV]
  have hlo : 0 ≤ lo := by dsimp [lo,b]; positivity
  rw [← ENNReal.sub_mul (fun _ _ => ENNReal.coe_ne_top),
    ← ENNReal.ofReal_sub _ (div_nonneg hlo (by positivity))]
  have hPi : (↑NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [hPi, ← ENNReal.ofReal_mul (sub_nonneg.mpr (by
    exact div_le_div_of_nonneg_right (le_of_lt (by dsimp [lo,hi]; linarith)) (by positivity)))]
  apply le_of_eq
  congr 1
  dsimp [hi,lo]
  ring

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.CenteredRate.EnergyBand
