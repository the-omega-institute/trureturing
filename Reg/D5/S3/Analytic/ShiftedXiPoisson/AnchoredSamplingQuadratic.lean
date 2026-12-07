import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The quadratic bound depends on the remaining displacement after subtracting the linear term. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic
  (quadraticDisplacement original_minimizer_sharp_quadratic)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (legalRatios three_anchored_unique_optimum)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling (threeDesignCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set Filter
open scoped Topology

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℝ → ℝ × ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ => quadraticDisplacement) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (z : ℝ → ℝ × ℝ),
    (∀ t ∈ Ioc (0 : ℝ) 1, z t ∈ legalRatios ∧
      IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios (z t)) →
    let q := R.readout () z
    StrictMonoOn q (Ioc (0 : ℝ) 1) ∧
    Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (199 / 23328)) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + (5 / 324) * t + (199 / 23328) * t ^ 2 < (z t).1) ∧
    IsGreatest {c : ℝ | ∀ t ∈ Ioc (0 : ℝ) 1, 2 / 3 + (5 / 324) * t + c * t ^ 2 ≤ (z t).1} (199 / 23328)

private def design (t : ℝ) : ℝ × ℝ :=
  if ht : t ∈ Ioc (0 : ℝ) 1 then
    Classical.choose (three_anchored_unique_optimum ht).2.exists
  else (0, 1)

private theorem design_minimizes (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    design t ∈ legalRatios ∧
      IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios (design t) := by
  rw [design, dite_eq_left ht]
  exact Classical.choose_spec (three_anchored_unique_optimum ht).2.exists

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hone : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hbad := (h design design_minimizes).1 hhalf hone (by norm_num)
  change (0 : ℝ) < 0 at hbad
  exact (lt_irrefl _ hbad)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have hhalf : (1 / 2 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hone : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  refine ⟨design, 1 / 2, 1, ?_⟩
  exact ne_of_lt ((original_minimizer_sharp_quadratic design design_minimizes).1
    hhalf hone (by norm_num))

def quadraticFamily : Registration arena (type_of% @original_minimizer_sharp_quadratic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@original_minimizer_sharp_quadratic, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def quadraticAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@original_minimizer_sharp_quadratic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic.original_minimizer_sharp_quadratic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic.quadraticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨quadraticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingQuadratic
