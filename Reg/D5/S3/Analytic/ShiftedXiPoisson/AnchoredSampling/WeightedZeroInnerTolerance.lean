import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The weighted design reads the cost over the full family of legal depth ratios. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

attribute [local irreducible] weightedCost

private def interior : ℝ × ℝ := (1 / 3, 2 / 3)
private def endpoint : ℝ × ℝ := (1 / 3, 1)

private theorem interior_mem : interior ∈ legalRatios := by
  norm_num [interior, legalRatios]

private theorem endpoint_mem : endpoint ∈ legalRatios := by
  norm_num [endpoint, legalRatios]

private theorem designs_ne : interior ≠ endpoint := by
  intro h
  have he := congrArg Prod.snd h
  norm_num [interior, endpoint] at he

private theorem one_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private abbrev transitionSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ)
    (fun _ => ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def transitionActual : Realization transitionSignature :=
  realize transitionSignature (fun _ w p => weightedCost w.1 0 w.2 p.1 p.2.1 p.2.2)
    (fun e => nomatch e)

private def transitionZero : Realization transitionSignature :=
  realize transitionSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def transitionArena : Arena where
  signature := transitionSignature
  Law R := ∀ {α γ : ℝ}, 0 < α → 0 < γ →
    let cost := R.readout () ⟨α, γ⟩
    let optimal (t : ℝ) (z : ℝ × ℝ) := z ∈ legalRatios ∧
      IsMinOn (fun p => cost (t, p)) legalRatios z
    ∃ z₁, optimal 1 z₁ ∧ (z₁.2 = 1 ↔ α ≤ γ) ∧ 1 / 2 ≤ z₁.2 ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∃! z, optimal t z) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, optimal t z → t * z.2 = min t z₁.2

private theorem transition_zero_rejected : ¬ transitionArena.Law transitionZero := by
  intro h
  obtain ⟨_, _, _, _, huniq, _⟩ := h (α := 1) (γ := 1) zero_lt_one zero_lt_one
  obtain ⟨_, _, hu⟩ := huniq 1 one_scale
  have hmin (p : ℝ × ℝ) :
      IsMinOn (fun q => transitionZero.readout () ⟨1, 1⟩ (1, q)) legalRatios p := by
    intro q hq
    change (0 : ℝ) ≤ 0
    exact le_rfl
  exact designs_ne ((hu interior ⟨interior_mem, hmin interior⟩).trans
    (hu endpoint ⟨endpoint_mem, hmin endpoint⟩).symm)

private theorem transition_dependence :
    ObservationalDependence transitionSignature transitionActual := by
  intro i
  obtain ⟨_, _, _, _, huniq, _⟩ := weighted_zero_inner_transition (α := 1) (γ := 1)
    zero_lt_one zero_lt_one
  obtain ⟨z, hz, hu⟩ := huniq 1 one_scale
  have h := show ∃ p ∈ legalRatios, weightedCost 1 0 1 1 z.1 z.2 ≠
      weightedCost 1 0 1 1 p.1 p.2 by
    by_contra! hall
    have hopt (p) (hp : p ∈ legalRatios) :
        IsMinOn (fun q => weightedCost 1 0 1 1 q.1 q.2) legalRatios p := by
      intro q hq
      exact (hall p hp).symm.le.trans (hz.2 hq)
    exact designs_ne ((hu interior ⟨interior_mem, hopt interior interior_mem⟩).trans
      (hu endpoint ⟨endpoint_mem, hopt endpoint endpoint_mem⟩).symm)
  obtain ⟨p, _, hp⟩ := h
  cases i
  exact ⟨⟨1, 1⟩, (1, z), (1, p), hp⟩

def transitionFamily : Registration transitionArena (type_of% @weighted_zero_inner_transition) where
  actual := transitionActual
  bridge := Iff.rfl
  variation := ⟨@weighted_zero_inner_transition, transitionZero, transition_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    transitionArena.Law transitionActual transitionZero transition_zero_rejected
  dependence := transition_dependence

private abbrev anchorSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ)
    (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def anchorActual : Realization anchorSignature :=
  realize anchorSignature (fun _ w z => weightedCost w.1 0 0 w.2 z.1 z.2) (fun e => nomatch e)

private def anchorZero : Realization anchorSignature :=
  realize anchorSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def anchorArena : Arena where
  signature := anchorSignature
  Law R := ∀ {α t : ℝ}, 0 < α → t ∈ Ioc (0 : ℝ) 1 →
    let cost := R.readout () ⟨α, t⟩
    ¬ ∃ z ∈ legalRatios, IsMinOn cost legalRatios z

private theorem half_scale : (1 / 2 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem anchor_zero_rejected : ¬ anchorArena.Law anchorZero := by
  intro h
  refine h zero_lt_one half_scale ⟨interior, interior_mem, fun _ _ => ?_⟩
  change (0 : ℝ) ≤ 0
  exact le_rfl

private theorem anchor_dependence : ObservationalDependence anchorSignature anchorActual := by
  intro i
  have h := show ∃ p ∈ legalRatios, weightedCost 1 0 0 (1 / 2) interior.1 interior.2 ≠
      weightedCost 1 0 0 (1 / 2) p.1 p.2 by
    by_contra! hall
    apply weighted_anchor_only_no_minimum zero_lt_one half_scale
    exact ⟨interior, interior_mem, fun p hp => (hall p hp).le⟩
  obtain ⟨p, _, hp⟩ := h
  cases i
  exact ⟨⟨1, 1 / 2⟩, interior, p, hp⟩

def anchorFamily : Registration anchorArena (type_of% @weighted_anchor_only_no_minimum) where
  actual := anchorActual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_only_no_minimum, anchorZero, anchor_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    anchorArena.Law anchorActual anchorZero anchor_zero_rejected
  dependence := anchor_dependence

set_option linter.style.longLine false in
def transitionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_zero_inner_transition) (Realization transitionSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance.weighted_zero_inner_transition.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance.transitionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨transitionArena⟩
  objectArena := .source ⟨transitionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transitionArena ⟨transitionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize transitionSignature transitionActual.readout transitionActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
def anchorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_only_no_minimum) (Realization anchorSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance.weighted_anchor_only_no_minimum.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance.anchorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨anchorArena⟩
  objectArena := .source ⟨anchorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source anchorArena ⟨anchorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize anchorSignature anchorActual.readout anchorActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
