import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Escape registration for the quantitative outer residual bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (physicalDepth transformedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual
  (weighted_outer_residual)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual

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
      (∀ b ∈ Ioo 0 1, X b ∈ Ioo 0 b ∧ IsMinOn (fun a => F (a, b)) (Ioo 0 b) (X b)) ∧
      let G := fun b => fderiv ℝ F (X b, b) ((0, 1) : ℝ × ℝ)
      bStar ∈ Ioo 0 1 ∧ G bStar = 0 ∧
      (∀ b₁ ∈ Ioo 0 1, ∀ b₂ ∈ Ioo 0 1, b₁ < b₂ →
        27 * β / 8 * (b₂ - b₁) ≤ G b₂ - G b₁) ∧
      ∀ b ∈ Ioo 0 1,
        |b - bStar| ≤ 8 * |G b| / (27 * β) ∧
        |physicalDepth b - physicalDepth bStar| ≤ 16 * |G b| / (27 * β)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨_, _, _, _, _, hslope, _⟩ := h (α := 1) (β := 1) (γ := 0)
    le_rfl zero_lt_one zero_lt_one
  have hstep := hslope (1 / 4) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  norm_num [zeroReadout, realize] at hstep

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, (1, 0, (1 / 4, 1 / 2)), (1, 0, (1 / 3, 1 / 2)), ?_⟩
  change transformedCost 1 1 0 (1 / 4, 1 / 2) ≠ transformedCost 1 1 0 (1 / 3, 1 / 2)
  norm_num [transformedCost]

def outerResidualFamily :
    Registration arena (type_of% @weighted_outer_residual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_residual, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def outerResidualAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_residual) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual.weighted_outer_residual.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual.outerResidualFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨outerResidualFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual
