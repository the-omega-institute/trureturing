import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseExactCorrection
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the exact positive-height correction to the ellipse profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped Topology
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
open ContactBranchUniformProfile ContactProfileEllipseExactCorrection

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactProfileEllipseExactCorrection

open ContactBranchRelativeProfile.SaturationReadout (signature actual zeroReadout saturationFamily)

private noncomputable def exactCorrectionArena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {H D k G L : ℝ}, 0 < H → 0 < D → 0 < G → 0 ≤ L → L ≤ 1/√H →
      let b := 1/√H
      let V := (√(H+D-H*D*L^2)-H*L)/(H+D)
      let a := H*D/(H+D)
      let C := √(1/H+1/D)
      read (H,D,k,G,C) - read (H,D,k,G,L) -
        (16*k/(3*G*√(H+D)))*(1-a*L^2)^((3:ℝ)/2) =
        (16*D*k/G)*(b*(1-(1-D*V^2)^((3:ℝ)/2))/(3*D) - L*V^2/2 - V^3/3)

private theorem exact_correction_zero_impossible :
    ¬ (let b : ℝ := 1/√1
       let V : ℝ := (√(1+1-1*1*1^2)-1*1)/(1+1)
       let a : ℝ := 1*1/(1+1)
       (0:ℝ) - 0 - (16*1/(3*1*√(1+1)))*(1-a*1^2)^((3:ℝ)/2) =
         (16*1*1/1)*(b*(1-(1-1*V^2)^((3:ℝ)/2))/(3*1)-1*V^2/2-V^3/3)) := by
  intro h
  let B : ℝ := (16/(3*√2))*(1/2)^((3:ℝ)/2)
  have hB : 0 < B := by
    dsimp [B]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  have hV : ((√(1+1-1*1*(1:ℝ)^2)-1*1)/(1+1)) = 0 := by norm_num
  have hEq : -(B:ℝ) = 0 := by
    dsimp only at h
    rw [hV] at h
    convert h using 1 <;> norm_num [B]
  exact hB.ne' (neg_eq_zero.mp hEq)


private theorem exact_correction_zero_rejected : ¬ exactCorrectionArena.Law zeroReadout := by
  intro h
  exact exact_correction_zero_impossible
    (h (H := 1) (D := 1) (k := 1) (G := 1) (L := 1)
      zero_lt_one zero_lt_one zero_lt_one zero_le_one (by norm_num))

noncomputable def exactCorrectionFamily : Registration exactCorrectionArena
    (type_of% @contact_profile_exact_positive_correction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@contact_profile_exact_positive_correction,zeroReadout,exact_correction_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity exactCorrectionArena.Law
    actual zeroReadout exact_correction_zero_rejected
  dependence := saturationFamily.dependence

set_option linter.style.longLine false in
noncomputable def exactCorrectionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contact_profile_exact_positive_correction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseExactCorrection.contact_profile_exact_positive_correction.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseExactCorrection.exactCorrectionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exactCorrectionArena⟩
  objectArena := .source ⟨exactCorrectionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exactCorrectionArena ⟨exactCorrectionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseExactCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContactProfileEllipseExactCorrection
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
