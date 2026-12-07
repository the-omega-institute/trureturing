import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The outer depth transition reads the scaled inverse norm on the original error box. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w p => weightedCost w.1 w.2.1 w.2.2 p.1 p.2.1 p.2.2)
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def interiorDesign : ℝ × ℝ := (1 / 3, 2 / 3)

private theorem interiorDesign_mem : interiorDesign ∈ legalRatios := by
  norm_num [interiorDesign, legalRatios]

private theorem one_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have hscale : (1 / 2 : ℝ) ∈ Ioc 0 (1 / 2 : ℝ) := by norm_num
  have h := (weighted_outer_early_scale (α := 1) (β := 1) (γ := 0)
    (by norm_num) (by norm_num) (by norm_num) hscale).1
    (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨1, 1, 0⟩, (1 / 2, ((1 / 3) / (2 / 3), 1)), (1 / 2, interiorDesign), h.ne⟩

private def transitionArena : Arena where
  signature := signature
  Law R := ∀ {α β γ : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ →
    let cost := R.readout () ⟨α, β, γ⟩
    let optimal (t : ℝ) (z : ℝ × ℝ) := z ∈ legalRatios ∧
      IsMinOn (fun p => cost (t, p)) legalRatios z
    ∃ z₁, optimal 1 z₁ ∧ (∀ t ∈ Ioc (0 : ℝ) 1, ∃! z, optimal t z) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, optimal t z → t * z.2 = min t z₁.2

private theorem transition_zero_rejected : ¬ transitionArena.Law zeroReadout := by
  intro h
  have horiginal := h (α := 0) (β := 1) (γ := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, huniq, _⟩ := horiginal
  obtain ⟨z, _, hz⟩ := huniq 1 one_scale
  have hfirst := hz interiorDesign ⟨interiorDesign_mem, fun _ _ => by
    change (0 : ℝ) ≤ 0
    exact le_rfl⟩
  have hsecond := hz ((1 / 3 : ℝ), 1) ⟨by norm_num [legalRatios], fun _ _ => by
    change (0 : ℝ) ≤ 0
    exact le_rfl⟩
  have hbad := congrArg Prod.snd (hfirst.trans hsecond.symm)
  norm_num [interiorDesign] at hbad

def transitionFamily : Registration transitionArena (type_of% @weighted_outer_unique_transition) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_unique_transition, zeroReadout, transition_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    transitionArena.Law actual zeroReadout transition_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def transitionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_unique_transition) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition.weighted_outer_unique_transition.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition.transitionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨transitionArena⟩
  objectArena := .source ⟨transitionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transitionArena ⟨transitionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
