import D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the classification and attained value in a fourth-power cycle. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry

open _root_.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry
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
  realize countSignature (fun _ _ _ => 11) (fun e => nomatch e)

private abbrev countArena : Arena where
  signature := countSignature
  Law R := ∀ {m : ℕ} (U : Finset (Fin (m + 8))), 5 ≤ U.card → U.card ≤ m + 8 - 5 →
    R.readout () m U ≤ 4 * U.card - 10 ∧
      (edgeCount U = 4 * U.card - 10 ↔
        (11 ≤ m + 8 ∧ IsInterval U) ∨ IsAntipodalTransversal U)

private theorem count_intervention_fails : ¬ countArena.Law countIntervention := by
  intro h
  let U : Finset (Fin (2 + 8)) := {0, 1, 2, 3, 4}
  have hbound := (h U (by decide) (by decide)).1
  change 11 ≤ 10 at hbound
  exact (by decide : ¬ 11 ≤ 10) hbound

def countEvidence : Registration countArena (type_of% (@classification)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@classification, countIntervention, count_intervention_fails⟩
  sensitivity :=
    sensitivity countArena.Law countActual countIntervention count_intervention_fails
  dependence := by
    intro role
    cases role
    let U : Finset (Fin (2 + 8)) := {0, 1, 2, 3, 4}
    let W : Finset (Fin (2 + 8)) := {0, 1, 2, 3, 5}
    refine ⟨2, U, W, ?_⟩
    change edgeCount U ≠ edgeCount W
    have he : edgeCount U = 10 := (classification U (by decide) (by decide)).2.mpr
      (Or.inr ⟨rfl, by decide⟩)
    intro hw
    have hten : edgeCount W = 4 * W.card - 10 := by
      rw [← hw, he, show W.card = 5 by decide]
    rcases (classification W (by decide) (by decide)).2.mp hten with h | h
    · exact (by decide : ¬ 11 ≤ 2 + 8) h.1
    · exact ((h.2 0).mp (by decide)) (by decide)

def classificationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@classification) (Realization countSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry.classification.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry.countEvidence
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
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry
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
  realize targetSignature (fun _ _ k => 4 * k - 10) (fun e => nomatch e)

private def targetIntervention : Realization targetSignature :=
  realize targetSignature (fun _ _ _ => 11) (fun e => nomatch e)

private abbrev targetArena : Arena where
  signature := targetSignature
  Law R := ∀ (m k : ℕ), 5 ≤ k → k ≤ m + 8 - 5 →
    ∃ U : Finset (Fin (m + 8)), U.card = k ∧ edgeCount U = R.readout () m k

private theorem target_intervention_fails : ¬ targetArena.Law targetIntervention := by
  intro h
  obtain ⟨U, hk, he⟩ := h 2 5 (by decide) (by decide)
  change edgeCount U = 11 at he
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
    exact ⟨3, 5, 6, by decide⟩

def attainmentRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@attains_bound) (Realization targetSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry.attains_bound.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry.targetEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨targetArena⟩
  objectArena := .source ⟨targetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source targetArena ⟨targetEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize targetSignature (fun _ _ k => 4 * k - 10) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry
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

end Reg.D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry
