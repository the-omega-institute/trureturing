import D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of induced edge counts and attainment in powers of cycles. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification

open _root_.CyclePowerClassification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev CycleParameters : Type := Σ _ : ℕ, ℕ

private abbrev countSignature : Signature :=
  signature CycleParameters (fun p => Finset (Fin p.1)) (fun _ => ℕ)

private def countActual : Realization countSignature :=
  realize countSignature (fun _ p U => edgeCount p.1 p.2 U) (fun e => nomatch e)

private def countIntervention : Realization countSignature :=
  realize countSignature (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev intervalSeven : Finset (Fin 7) := {0, 1, 2}

private abbrev scatteredSeven : Finset (Fin 7) := {0, 1, 4}

private theorem intervalSeven_isInterval : IsCyclicInterval intervalSeven := by
  refine Or.inr ⟨0, ?_⟩
  decide

private theorem intervalSeven_count : edgeCount 7 2 intervalSeven = 3 :=
  (interior_edgeCount_classification (n := 7) (s := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide) intervalSeven (by decide)).2.mpr
    intervalSeven_isInterval

private theorem scatteredSeven_not_interval : ¬ IsCyclicInterval scatteredSeven := by
  unfold IsCyclicInterval
  decide

private theorem scatteredSeven_compl_card : 3 ≤ scatteredSevenᶜ.card := by
  rw [Finset.card_compl, Fintype.card_fin]
  decide

private theorem count_dependence : ObservationalDependence countSignature countActual := by
  intro _
  refine ⟨⟨7, 2⟩, intervalSeven, scatteredSeven, ?_⟩
  change edgeCount 7 2 intervalSeven ≠ edgeCount 7 2 scatteredSeven
  have hbound := edgeCount_le_interval_bound_sub_one (n := 7) (s := 2)
    (by decide) (by decide) scatteredSeven (by decide) scatteredSeven_compl_card
    scatteredSeven_not_interval
  change edgeCount 7 2 scatteredSeven ≤ 2 at hbound
  rw [intervalSeven_count]
  omega

private abbrev classificationArena : Arena where
  signature := countSignature
  Law R := ∀ {n s k : ℕ}, 0 < s → 2 * s + 3 ≤ n → s + 1 ≤ k → s + 1 ≤ n - k →
    ∀ (U : Finset (Fin n)), U.card = k →
      R.readout () ⟨n, s⟩ U ≤ s * k - (s + 1).choose 2 ∧
        (edgeCount n s U = s * k - (s + 1).choose 2 ↔ IsCyclicInterval U)

private theorem classification_intervention_fails :
    ¬ classificationArena.Law countIntervention := by
  intro h
  have hbound := (h (n := 7) (s := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide) intervalSeven (by decide)).1
  change 4 ≤ 3 at hbound
  exact (by decide : ¬ (4 : ℕ) ≤ 3) hbound

def classificationEvidence :
    Registration classificationArena (type_of% (@interior_edgeCount_classification)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@interior_edgeCount_classification, countIntervention,
    classification_intervention_fails⟩
  sensitivity := sensitivity classificationArena.Law countActual countIntervention
    classification_intervention_fails
  dependence := count_dependence

def classificationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@interior_edgeCount_classification) (Realization countSignature) Unit Unit where
  unitName := `CyclePowerClassification.interior_edgeCount_classification.__information_unit
  realizationName := ``classificationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨classificationArena⟩
  objectArena := .source ⟨classificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source classificationArena ⟨classificationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p U => edgeCount p.1 p.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The left operand of the upper bound in the first conjunct.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev targetSignature : Signature :=
  signature CycleParameters (fun _ => ℕ) (fun _ => ℕ)

private def targetActual : Realization targetSignature :=
  realize targetSignature (fun _ p k => p.2 * k - (p.2 + 1).choose 2) (fun e => nomatch e)

private def targetIntervention : Realization targetSignature :=
  realize targetSignature (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev attainmentArena : Arena where
  signature := targetSignature
  Law R := ∀ {n s k : ℕ}, 0 < s → 2 * s + 3 ≤ n → s + 1 ≤ k → s + 1 ≤ n - k →
    ∃ U : Finset (Fin n), U.card = k ∧ edgeCount n s U = R.readout () ⟨n, s⟩ k

private theorem attainment_intervention_fails : ¬ attainmentArena.Law targetIntervention := by
  intro h
  obtain ⟨U, hcard, hedge⟩ := h (n := 7) (s := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide)
  change edgeCount 7 2 U = 4 at hedge
  have hbound := (interior_edgeCount_classification (n := 7) (s := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide) U hcard).1
  change edgeCount 7 2 U ≤ 3 at hbound
  omega

def attainmentEvidence :
    Registration attainmentArena (type_of% (@exists_interior_edgeCount_eq)) where
  actual := targetActual
  bridge := Iff.rfl
  variation := ⟨@exists_interior_edgeCount_eq, targetIntervention, attainment_intervention_fails⟩
  sensitivity := sensitivity attainmentArena.Law targetActual targetIntervention
    attainment_intervention_fails
  dependence := by
    intro _
    refine ⟨⟨8, 2⟩, 3, 4, ?_⟩
    change (3 : ℕ) ≠ 5
    decide

def attainmentRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@exists_interior_edgeCount_eq) (Realization targetSignature) Unit Unit where
  unitName := `CyclePowerClassification.exists_interior_edgeCount_eq.__information_unit
  realizationName := ``attainmentEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨attainmentArena⟩
  objectArena := .source ⟨attainmentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attainmentArena ⟨attainmentEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize targetSignature (fun _ p k => p.2 * k - (p.2 + 1).choose 2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- Enter the existential body and the right conjunct, then select the equality target.
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev strictBoundArena : Arena where
  signature := countSignature
  Law R := ∀ {n s : ℕ}, 0 < s → 2 * s + 3 ≤ n →
    ∀ (U : Finset (Fin n)), s + 1 ≤ U.card → s + 1 ≤ Uᶜ.card → ¬ IsCyclicInterval U →
      R.readout () ⟨n, s⟩ U ≤ s * U.card - (s + 1).choose 2 - 1

private theorem strict_bound_intervention_fails : ¬ strictBoundArena.Law countIntervention := by
  intro h
  have hbound := h (n := 7) (s := 2) (by decide) (by decide) scatteredSeven
    (by decide) scatteredSeven_compl_card scatteredSeven_not_interval
  change 4 ≤ 2 at hbound
  exact (by decide : ¬ (4 : ℕ) ≤ 2) hbound

def strictBoundEvidence :
    Registration strictBoundArena (type_of% (@edgeCount_le_interval_bound_sub_one)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@edgeCount_le_interval_bound_sub_one, countIntervention,
    strict_bound_intervention_fails⟩
  sensitivity := sensitivity strictBoundArena.Law countActual countIntervention
    strict_bound_intervention_fails
  dependence := count_dependence

def strictBoundRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@edgeCount_le_interval_bound_sub_one) (Realization countSignature) Unit Unit where
  unitName := `CyclePowerClassification.edgeCount_le_interval_bound_sub_one.__information_unit
  realizationName := ``strictBoundEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨strictBoundArena⟩
  objectArena := .source ⟨strictBoundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source strictBoundArena ⟨strictBoundEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p U => edgeCount p.1 p.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The edge count on the left of the strict bound.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev maximizerArena : Arena where
  signature := countSignature
  Law R := ∀ {n s : ℕ}, 0 < s → ∀ (U : Finset (Fin n)),
    IsEdgeMaximizer s U ↔ R.readout () ⟨n, s⟩ U = maxEdgeCount n s U.card

private theorem maximizer_intervention_fails : ¬ maximizerArena.Law countIntervention := by
  intro h
  have hmax : IsEdgeMaximizer 2 intervalSeven := by
    intro V hcard
    rw [intervalSeven_count]
    have hcard' : V.card = 3 := hcard.trans (by decide)
    exact (interior_edgeCount_classification (n := 7) (s := 2) (k := 3)
      (by decide) (by decide) (by decide) (by decide) V hcard').1
  have hedge := (h (n := 7) (s := 2) (by decide) intervalSeven).mp hmax
  change (4 : ℕ) = 3 at hedge
  exact (by decide : ¬ (4 : ℕ) = 3) hedge

def maximizerEvidence :
    Registration maximizerArena (type_of% (@isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount, countIntervention,
    maximizer_intervention_fails⟩
  sensitivity := sensitivity maximizerArena.Law countActual countIntervention
    maximizer_intervention_fails
  dependence := count_dependence

def maximizerRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount) (Realization countSignature) Unit Unit where
  unitName := `CyclePowerClassification.isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount.__information_unit
  realizationName := ``maximizerEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨maximizerArena⟩
  objectArena := .source ⟨maximizerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maximizerArena ⟨maximizerEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p U => edgeCount p.1 p.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- Enter the right side of the iff and select the left side of the equality.
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification
