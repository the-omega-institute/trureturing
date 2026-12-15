import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveQuintic
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the fifth-order correction at the tilted contact-profile endpoint. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped Topology
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
open ContactBranchUniformProfile ContactProfileActiveQuintic

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactProfileActiveQuintic

open ContactBranchRelativeProfile.SaturationReadout (signature actual zeroReadout saturationFamily)

private noncomputable def quinticArena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {H D k G : ℝ}, 0 < H → 0 < D → 0 < G →
      let c3 := k*(H+D)*(H-D)/(3*G*H^2*D^2)
      Tendsto (fun l : ℝ => l^5*(read (H,D,k,G,-l)-2*k/(G*H*l)-c3/l^3))
        atTop (𝓝 (k*(H+D)^2*(3*D^2-6*H*D-H^2)/(24*G*H^3*D^4)))

private theorem quintic_zero_rejected : ¬ quinticArena.Law zeroReadout := by
  intro h
  have hunit := h (H := 1) (D := 1) (k := 1) (G := 1) zero_lt_one zero_lt_one zero_lt_one
  change Tendsto (fun l : ℝ =>
    l^5*((0:ℝ)-2*1/(1*1*l)-(1*(1+1)*(1-1)/(3*1*(1:ℝ)^2*(1:ℝ)^2))/l^3))
    atTop (𝓝 (1*(1+1)^2*(3*(1:ℝ)^2-6*1*1-1^2)/(24*1*(1:ℝ)^3*(1:ℝ)^4))) at hunit
  have hlimit : Tendsto (fun l : ℝ => -(l^5*(2/l))) atTop (𝓝 (-(2/3):ℝ)) := by
    have hfun (l : ℝ) :
        l^5*((0:ℝ)-2*1/(1*1*l)-(1*(1+1)*(1-1)/(3*1*(1:ℝ)^2*(1:ℝ)^2))/l^3) =
          -(l^5*(2/l)) := by norm_num [mul_neg]
    simp_rw [hfun] at hunit
    convert hunit using 1
    norm_num
  have hUpper : ∀ᶠ l : ℝ in atTop, -(l^5*(2/l)) ≤ -1 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with l hl
    have hpos : 0 < l := zero_lt_one.trans_le hl
    rw [show -(l^5*(2/l)) = -2*l^4 by field_simp [hpos.ne'] ]
    nlinarith only [pow_le_pow_left₀ zero_le_one hl 4]
  have hbad := le_of_tendsto hlimit hUpper
  norm_num at hbad

noncomputable def quinticFamily : Registration quinticArena
    (type_of% @contact_profile_active_quintic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@contact_profile_active_quintic,zeroReadout,quintic_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity quinticArena.Law
    actual zeroReadout quintic_zero_rejected
  dependence := saturationFamily.dependence

set_option linter.style.longLine false in
noncomputable def quinticAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contact_profile_active_quintic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveQuintic.contact_profile_active_quintic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveQuintic.quinticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quinticArena⟩
  objectArena := .source ⟨quinticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quinticArena ⟨quinticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveQuintic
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


end ContactProfileActiveQuintic
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
