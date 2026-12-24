import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The allocation comparison observes the two original weighted inverse costs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare
  (weighted_anchor_transfer_at_one)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
  (weightedCost weighted_outer_endpoint_criterion)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
  (weighted_zero_inner_transition)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedVanishingAnchor
  (weighted_vanishing_anchor_estimates)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set
open scoped Matrix.Norms.Operator

attribute [local irreducible] weightedCost

private abbrev signature : Signature where
  Params := Σ _ : ℝ, ℝ
  State _ := ℝ × ℝ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun role w z =>
    match role with
    | false => weightedCost 0 (w.1 * w.2 ^ 3) w.1 1 z.1 z.2
    | true => weightedCost (w.1 * w.2 ^ 3) 0 w.1 1 z.1 z.2) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {γ η : ℝ}, 0 < γ → 0 < η → η ≤ 1 / 168 →
    let innerOnly := R.readout false ⟨γ, η⟩
    let anchorOnly := R.readout true ⟨γ, η⟩
    ∀ p ∈ legalRatios, IsMinOn innerOnly legalRatios p →
      ∀ q ∈ legalRatios, IsMinOn anchorOnly legalRatios q →
        q.1 < p.1 ∧ anchorOnly q < innerOnly p

private def sample : ℝ × ℝ := (1 / 4, 1 / 2)

private theorem sample_mem : sample ∈ legalRatios := by
  norm_num [sample, legalRatios]

private theorem unit_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private abbrev η₀ : ℝ := 1 / 168
private abbrev ρ₀ : ℝ := η₀ ^ 3
private theorem η₀_pos : 0 < η₀ := by norm_num [η₀]
private theorem ρ₀_pos : 0 < ρ₀ := pow_pos η₀_pos 3

private def intervention (role : Bool) : Realization signature :=
  realize signature (fun i w z =>
    if i = role then
      if i then actual.readout false w sample + 1 else 0
    else actual.readout i w z) (fun e => nomatch e)

private theorem intervention_rejected (role : Bool) : ¬ arena.Law (intervention role) := by
  intro h
  cases role
  · obtain ⟨q, hq, _, _, _, _⟩ := weighted_zero_inner_transition ρ₀_pos zero_lt_one
    have hm := hq.2
    have hq_min : IsMinOn ((intervention false).readout true ⟨1, η₀⟩) legalRatios q := by
      change IsMinOn (fun z => weightedCost (1 * η₀ ^ 3) 0 1 1 z.1 z.2) legalRatios q
      simpa only [one_mul] using hm
    have hp_min : IsMinOn ((intervention false).readout false ⟨1, η₀⟩) legalRatios sample := by
      intro z _
      change (0 : ℝ) ≤ 0
      exact le_rfl
    have hbad := (h zero_lt_one η₀_pos le_rfl sample sample_mem hp_min q hq.1 hq_min).2
    change weightedCost (1 * η₀ ^ 3) 0 1 1 q.1 q.2 < 0 at hbad
    have hn : 0 ≤ weightedCost (1 * η₀ ^ 3) 0 1 1 q.1 q.2 := by
      unfold weightedCost
      positivity
    exact (not_lt_of_ge hn) hbad
  · obtain ⟨p, hp, hm⟩ :=
      (weighted_outer_endpoint_criterion le_rfl ρ₀_pos zero_le_one).1 1 unit_scale
    have hp_min : IsMinOn ((intervention true).readout false ⟨1, η₀⟩) legalRatios p := by
      change IsMinOn (fun z => weightedCost 0 (1 * η₀ ^ 3) 1 1 z.1 z.2) legalRatios p
      simpa only [one_mul] using hm
    have hq_min : IsMinOn ((intervention true).readout true ⟨1, η₀⟩) legalRatios sample := by
      intro z _
      let d := actual.readout false ⟨1, η₀⟩ sample + 1
      change d ≤ d
      exact le_rfl
    have hbad := (h zero_lt_one η₀_pos le_rfl p hp hp_min sample sample_mem hq_min).2
    have hupper := hm sample_mem
    change weightedCost 0 ρ₀ 1 1 p.1 p.2 ≤ weightedCost 0 ρ₀ 1 1 sample.1 sample.2 at hupper
    change weightedCost 0 (1 * η₀ ^ 3) 1 1 sample.1 sample.2 + 1 <
      weightedCost 0 (1 * η₀ ^ 3) 1 1 p.1 p.2 at hbad
    simp only [one_mul] at hbad
    linarith

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨intervention i, ?_, ?_, intervention_rejected i⟩
    · intro j hj
      funext p z
      cases i <;> cases j <;> first | exact (hj rfl).elim | rfl
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let cost := actual.readout role ⟨1, η₀⟩
  have hex : ∃ z ∈ legalRatios, cost sample ≠ cost z := by
    by_contra! hall
    have hm : IsMinOn cost legalRatios sample := fun z hz => (hall z hz).le
    have hy : sample.2 = 1 := by
      cases role
      · have hm' : IsMinOn (fun z => weightedCost 0 ρ₀ 1 1 z.1 z.2)
            legalRatios sample := by
          change IsMinOn (fun z => weightedCost 0 (1 * η₀ ^ 3) 1 1 z.1 z.2)
            legalRatios sample at hm
          simpa only [one_mul] using hm
        exact (weighted_outer_endpoint_criterion le_rfl ρ₀_pos zero_le_one).2.1.mpr
          zero_le_one 1 unit_scale sample ⟨sample_mem, hm'⟩
      · exact (weighted_vanishing_anchor_estimates (γ := 1) (η := η₀)
          zero_lt_one η₀_pos le_rfl unit_scale sample sample_mem hm).1
    norm_num [sample] at hy
  obtain ⟨z, _, hz⟩ := hex
  exact ⟨⟨1, η₀⟩, sample, z, hz⟩

def transferFamily : Registration arena (type_of% @weighted_anchor_transfer_at_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_transfer_at_one, intervention false, intervention_rejected false⟩
  sensitivity := sensitivity
  dependence := dependence

set_option linter.style.longLine false in
def transferAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_transfer_at_one) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare.weighted_anchor_transfer_at_one.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare.transferFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨transferFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "value"]
        stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "value"]
        stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShare
