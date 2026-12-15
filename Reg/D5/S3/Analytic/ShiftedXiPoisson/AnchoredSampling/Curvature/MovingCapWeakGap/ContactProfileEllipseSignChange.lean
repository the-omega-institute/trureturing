import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseSignChange
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the cubic correction at the ellipse weight sign change. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped Topology
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
open ContactBranchUniformProfile ContactProfileEllipseSignChange

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactProfileEllipseSignChange

open ContactBranchRelativeProfile.SaturationReadout (signature actual zeroReadout saturationFamily)

private noncomputable def correctionArena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {H D k G : ℝ}, 0 < H → 0 < D → 0 < G →
      let b := 1/√H
      let C := √(1/H+1/D)
      let a := H*D/(H+D)
      Tendsto (fun δ : ℝ =>
        (read (H,D,k,G,C) - read (H,D,k,G,b-δ) -
          (16*k/(3*G*√(H+D)))*(1-a*(b-δ)^2)^((3:ℝ)/2))/δ^3)
        (𝓝[>] (0:ℝ)) (𝓝 (8*D*k/(3*G)))

private theorem zero_cannot_have_cubic_correction :
    ¬ Tendsto (fun δ : ℝ =>
      ((0:ℝ) - 0 -
        (16*1/(3*1*√(1+1)))*(1-(1*1/(1+1))*(1/√1-δ)^2)^((3:ℝ)/2))/δ^3)
      (𝓝[>] (0:ℝ)) (𝓝 (8*1*1/(3*1))) := by
  intro h
  have hNear : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hNonpos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ((0:ℝ) - 0 -
        (16*1/(3*1*√(1+1)))*(1-(1*1/(1+1))*(1/√1-δ)^2)^((3:ℝ)/2))/δ^3 ≤ 0 := by
    filter_upwards [hNear,hPos] with δ hδ1 hδ0
    rw [sub_self, zero_sub]
    apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg hδ0.le 3)
    apply neg_nonpos.mpr
    apply mul_nonneg (by positivity)
    apply Real.rpow_nonneg
    have hsq : (1-δ)^2 ≤ (1:ℝ)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hδ1.le) (sub_le_self _ hδ0.le) 2
    norm_num
    linarith only [hsq]
  have hc := le_of_tendsto h hNonpos
  norm_num at hc


private theorem correction_zero_rejected : ¬ correctionArena.Law zeroReadout := by
  intro h
  exact zero_cannot_have_cubic_correction
    (h (H := 1) (D := 1) (k := 1) (G := 1) zero_lt_one zero_lt_one zero_lt_one)

noncomputable def correctionFamily : Registration correctionArena
    (type_of% @contact_profile_sign_change_cubic_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@contact_profile_sign_change_cubic_limit,zeroReadout,correction_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity correctionArena.Law
    actual zeroReadout correction_zero_rejected
  dependence := saturationFamily.dependence

set_option linter.style.longLine false in
noncomputable def correctionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contact_profile_sign_change_cubic_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseSignChange.contact_profile_sign_change_cubic_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseSignChange.correctionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨correctionArena⟩
  objectArena := .source ⟨correctionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source correctionArena ⟨correctionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseSignChange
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

end ContactProfileEllipseSignChange
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
