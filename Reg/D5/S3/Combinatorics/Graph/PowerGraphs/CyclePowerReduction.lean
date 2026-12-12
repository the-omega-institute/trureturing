import D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerReduction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of edge accounting and the strict gap in powers of cycles. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification

open _root_.CyclePowerClassification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.WellCoveredPowerCliqueProduct (metricPower)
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

private theorem intervalSeven_isClique :
    (metricPower 7 2).IsClique (intervalSeven : Set (Fin 7)) := by
  intro x hx y hy hxy
  exact (by decide : ∀ a b : Fin 7, a ∈ intervalSeven → b ∈ intervalSeven →
    a ≠ b → (metricPower 7 2).Adj a b) x y hx hy hxy

private theorem intervalSeven_count : edgeCount 7 2 intervalSeven = 3 :=
  (edgeCount_eq_choose_two_iff 7 2 intervalSeven).2 intervalSeven_isClique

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
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerReduction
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

private abbrev deficitArena : Arena where
  signature := countSignature
  Law R := ∀ {n s : ℕ}, 2 * s < n → ∀ (U : Finset (Fin n)),
    s * U.card - R.readout () ⟨n, s⟩ U = s * Uᶜ.card - edgeCount n s Uᶜ

private theorem deficit_intervention_fails : ¬ deficitArena.Law countIntervention := by
  intro h
  have hbad := h (n := 7) (s := 2) (by decide) intervalSeven
  have hactual := deficit_compl (n := 7) (s := 2) (by decide) intervalSeven
  rw [intervalSeven_count] at hactual
  change 2 * 3 - 4 = 2 * intervalSevenᶜ.card - edgeCount 7 2 intervalSevenᶜ at hbad
  change 2 * 3 - 3 = 2 * intervalSevenᶜ.card - edgeCount 7 2 intervalSevenᶜ at hactual
  omega

def deficitEvidence :
    Registration deficitArena (type_of% (@deficit_compl)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@deficit_compl, countIntervention,
    deficit_intervention_fails⟩
  sensitivity := sensitivity deficitArena.Law countActual countIntervention
    deficit_intervention_fails
  dependence := count_dependence

def deficitRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@deficit_compl) (Realization countSignature) Unit Unit where
  unitName := `CyclePowerClassification.deficit_compl.__information_unit
  realizationName := ``deficitEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨deficitArena⟩
  objectArena := .source ⟨deficitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source deficitArena ⟨deficitEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p U => edgeCount p.1 p.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerReduction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The subtracted edge count on the left of the deficit equality.
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev pairBoundArena : Arena where
  signature := countSignature
  Law R := ∀ (n s : ℕ) (U : Finset (Fin n)), R.readout () ⟨n, s⟩ U ≤ U.card.choose 2

private theorem pair_bound_intervention_fails : ¬ pairBoundArena.Law countIntervention := by
  intro h
  have hbad := h 7 2 intervalSeven
  change (4 : ℕ) ≤ 3 at hbad
  exact (by decide : ¬ (4 : ℕ) ≤ 3) hbad

def pairBoundEvidence :
    Registration pairBoundArena (type_of% (@edgeCount_le_choose_two)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@edgeCount_le_choose_two, countIntervention,
    pair_bound_intervention_fails⟩
  sensitivity := sensitivity pairBoundArena.Law countActual countIntervention
    pair_bound_intervention_fails
  dependence := count_dependence

def pairBoundRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@edgeCount_le_choose_two) (Realization countSignature) Unit Unit where
  unitName := `CyclePowerClassification.edgeCount_le_choose_two.__information_unit
  realizationName := ``pairBoundEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨pairBoundArena⟩
  objectArena := .source ⟨pairBoundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairBoundArena ⟨pairBoundEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p U => edgeCount p.1 p.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerReduction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The left operand of the pair-count upper bound.
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev pairEqualityArena : Arena where
  signature := countSignature
  Law R := ∀ (n s : ℕ) (U : Finset (Fin n)),
    R.readout () ⟨n, s⟩ U = U.card.choose 2 ↔ (metricPower n s).IsClique (U : Set (Fin n))

private theorem pair_equality_intervention_fails : ¬ pairEqualityArena.Law countIntervention := by
  intro h
  have hbad := (h 7 2 intervalSeven).2 intervalSeven_isClique
  change (4 : ℕ) = 3 at hbad
  exact (by decide : ¬ (4 : ℕ) = 3) hbad

def pairEqualityEvidence :
    Registration pairEqualityArena (type_of% (@edgeCount_eq_choose_two_iff)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@edgeCount_eq_choose_two_iff, countIntervention,
    pair_equality_intervention_fails⟩
  sensitivity := sensitivity pairEqualityArena.Law countActual countIntervention
    pair_equality_intervention_fails
  dependence := count_dependence

def pairEqualityRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@edgeCount_eq_choose_two_iff) (Realization countSignature) Unit Unit where
  unitName := `CyclePowerClassification.edgeCount_eq_choose_two_iff.__information_unit
  realizationName := ``pairEqualityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨pairEqualityArena⟩
  objectArena := .source ⟨pairEqualityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairEqualityArena ⟨pairEqualityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p U => edgeCount p.1 p.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerReduction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The edge count in the equality on the left of the iff.
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerClassification
