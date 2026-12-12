import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the normalized outer cost in the uniform relative Hessian bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
  (outerHessian_at_gap outerQuadratic)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative

private abbrev signature : Signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ input => normalizeCost 0 0 1 input.1 input.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def relativeArena : Arena where
  signature := signature
  Law model :=
    let readCost := model.readout () ()
    ∀ {b : ℝ}, b < 1 →
      ∃ C ≥ 0, ∀ {c u v : ℝ}, c ∈ Icc 0 b → 0 ≤ u → u < v → v ≤ 1 →
        ∀ d : ℝ × ℝ,
        |lineHessian (fun x => readCost (c, x)) (u,v) d -
          lineHessian (limitingCost 0 0 1) (u,v) d| ≤
        C*(c*v) * lineHessian (limitingCost 0 0 1) (u,v) d

private theorem zero_rejected : ¬ relativeArena.Law zeroReadout := by
  intro h
  obtain ⟨C, _, hc⟩ := h (b := 1/2) (by norm_num)
  have hCap : (0:ℝ) ∈ Icc 0 (1/2) := by constructor <;> norm_num
  have hBound := hc (u := 1/2) (v := 1) hCap (by norm_num) (by norm_num) le_rfl (1,0)
  have hZero : lineHessian (fun _ : ℝ × ℝ => 0) ((1/2,1) : ℝ × ℝ) ((1,0) : ℝ × ℝ) = 0 := by
    norm_num [lineHessian, iteratedDeriv_const]
  simp only [zeroReadout, realize] at hBound
  rw [hZero, outerHessian_at_gap (by norm_num : (0:ℝ) < 1) (by norm_num : (1/2:ℝ) < 1)]
    at hBound
  norm_num [outerQuadratic] at hBound

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (0, (1/4,1)), (0, (1/2,1)), ?_⟩
  change normalizeCost 0 0 1 0 (1/4,1) ≠ normalizeCost 0 0 1 0 (1/2,1)
  norm_num [normalizeCost]

def outerHessianCapFamily : Registration relativeArena
    (type_of% @normalized_outer_hessian_relative) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_outer_hessian_relative, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity relativeArena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def outerHessianCapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalized_outer_hessian_relative) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative.normalized_outer_hessian_relative.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative.outerHessianCapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relativeArena⟩
  objectArena := .source ⟨relativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relativeArena ⟨outerHessianCapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative
