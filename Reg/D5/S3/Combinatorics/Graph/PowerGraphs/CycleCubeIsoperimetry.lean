import D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the edge count and the attained value in a cycle cube. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry

open _root_.D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry
open _root_.D5.S3.Combinatorics.Graph.PowerGraphs.CycleSquareIsoperimetry (IsInterval)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev countSignature : Signature :=
  signature ℕ (fun m => Finset (Fin (m + 8))) (fun _ => ℕ)

private def countActual : Realization countSignature :=
  realize countSignature (fun _ _ U => edgeCount U) (fun e => nomatch e)

private def countIntervention : Realization countSignature :=
  realize countSignature (fun _ _ _ => 7) (fun e => nomatch e)

private abbrev countArena : Arena where
  signature := countSignature
  Law R := ∀ {m : ℕ} (U : Finset (Fin (m + 8))), 4 ≤ U.card → U.card ≤ m + 8 - 4 →
    R.readout () m U ≤ 3 * U.card - 6 ∧
      (edgeCount U = 3 * U.card - 6 ↔
        (0 < m ∧ IsInterval U) ∨ IsAntipodalTransversal U)

private theorem count_intervention_fails : ¬ countArena.Law countIntervention := by
  intro h
  let U : Finset (Fin (0 + 8)) := {0, 1, 2, 3}
  have hbound := (h U (by decide) (by decide)).1
  change 7 ≤ 6 at hbound
  exact (by decide : ¬ 7 ≤ 6) hbound

def countEvidence : Registration countArena (type_of% (@classification)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@classification, countIntervention, count_intervention_fails⟩
  sensitivity :=
    sensitivity countArena.Law countActual countIntervention count_intervention_fails
  dependence := by
    intro role
    cases role
    exact ⟨0, {0, 1, 2, 3}, {0, 1, 2, 4}, by decide⟩

def classificationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@classification) (Realization countSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry.classification.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry.countEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ _ U => edgeCount U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev targetSignature : Signature :=
  signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def targetActual : Realization targetSignature :=
  realize targetSignature (fun _ _ k => 3 * k - 6) (fun e => nomatch e)

private def targetIntervention : Realization targetSignature :=
  realize targetSignature (fun _ _ _ => 7) (fun e => nomatch e)

private abbrev targetArena : Arena where
  signature := targetSignature
  Law R := ∀ (m k : ℕ), 4 ≤ k → k ≤ m + 8 - 4 →
    ∃ U : Finset (Fin (m + 8)), U.card = k ∧ edgeCount U = R.readout () m k

private theorem target_intervention_fails : ¬ targetArena.Law targetIntervention := by
  intro h
  obtain ⟨U, hk, he⟩ := h 0 4 (by decide) (by decide)
  change edgeCount U = 7 at he
  have hbound := (classification U (by omega) (by omega)).1
  omega

def targetEvidence : Registration targetArena (type_of% (@attains_bound)) where
  actual := targetActual
  bridge := Iff.rfl
  variation := ⟨attains_bound, targetIntervention, target_intervention_fails⟩
  sensitivity :=
    sensitivity targetArena.Law targetActual targetIntervention target_intervention_fails
  dependence := by
    intro role
    cases role
    exact ⟨1, 4, 5, by decide⟩

def attainmentRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attains_bound) (Realization targetSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry.attains_bound.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry.targetEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨targetArena⟩
  objectArena := .source ⟨targetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source targetArena ⟨targetEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize targetSignature (fun _ _ k => 3 * k - 6) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry
