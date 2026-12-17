import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Escape registration for the attained inner-slice sign law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (physicalDepth transformedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign
  (weighted_outer_transition_sign)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ
    (fun _ => ℝ × (ℝ × (ℝ × ℝ))) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ α input => transformedCost α input.1 input.2.1 input.2.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R :=
    ∀ {α : ℝ},
    let readCost := R.readout () α
    ∀ {β γ : ℝ}, 0 ≤ γ → γ < α → 0 < β →
    let F := fun z => readCost (β, γ, z)
    ∃ X : ℝ → ℝ, ∃ bStar : ℝ,
      (∀ b ∈ Ioo 0 1, ∃! a, a ∈ Ioo 0 b ∧ IsMinOn (fun x => F (x, b)) (Ioo 0 b) a) ∧
      (∀ b ∈ Ioo 0 1, X b ∈ Ioo 0 b ∧ IsMinOn (fun a => F (a, b)) (Ioo 0 b) (X b)) ∧
      let G := fun b => fderiv ℝ F (X b, b) ((0, 1) : ℝ × ℝ)
      bStar ∈ Ioo 0 1 ∧ G bStar = 0 ∧ StrictMonoOn G (Ioo 0 1) ∧
      ∀ t ∈ Ioc 0 1, ∀ z ∈ legalRatios,
        IsMinOn (fun z : ℝ × ℝ => weightedCost α β γ t z.1 z.2) legalRatios z →
        t * z.2 = min t (physicalDepth bStar)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨_, _, _, _, _, _, hmono, _⟩ := h (α := 1) (β := 1) (γ := 0)
    le_rfl zero_lt_one zero_lt_one
  have hlt := hmono (show (1 / 4 : ℝ) ∈ Ioo 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  simp [zeroReadout, realize] at hlt

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, (1, 0, (1 / 4, 1 / 2)), (1, 0, (1 / 3, 1 / 2)), ?_⟩
  change transformedCost 1 1 0 (1 / 4, 1 / 2) ≠ transformedCost 1 1 0 (1 / 3, 1 / 2)
  norm_num [transformedCost]

def outerTransitionSignFamily :
    Registration arena (type_of% @weighted_outer_transition_sign) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_transition_sign, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def outerTransitionSignAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_transition_sign) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign.weighted_outer_transition_sign.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign.outerTransitionSignFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨outerTransitionSignFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign
