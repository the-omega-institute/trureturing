import D5.S3.ConceptDynamics.Experiment.PairedThresholdDrift
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.PairedThresholdDrift

open _root_.D5.S3.ConceptDynamics.Experiment.PairedThresholdDrift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

abbrev signature : Signature where
  Params := Σ I : Type u, I
  State p := p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p reference => reference p.2) (fun e => nomatch e)

def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

open Classical in
abbrev arena : Arena where
  signature := signature.{u}
  Law obs :=
    ∀ {I : Type u} [Fintype I] (weight reference : I → ℝ) (_nonnegative : ∀ i, 0 ≤ weight i)
      (fault : I → Prop) (threshold radius : ℝ) (_radius_nonneg : 0 ≤ radius),
      IsGreatest
        { drift : ℝ | ∃ observed : I → ℝ,
            (∀ i, ¬ fault i → |observed i - reference i| ≤ radius) ∧
            thresholdMass weight observed threshold - thresholdMass weight reference threshold =
              drift }
        (∑ i, if reference i ≤ threshold ∧ (fault i ∨ threshold - radius < obs.readout () ⟨I, i⟩ reference)
            then weight i else 0)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro enforce
  have modified := enforce (I := ULift.{u} Unit) (fun _ => 1) (fun _ => 0)
    (fun _ => zero_le_one) (fun _ => False) 0 0 le_rfl
  obtain ⟨observed, admissible, hmass⟩ := modified.1
  have hz : observed = fun _ => 0 := by
    funext i
    exact abs_nonpos_iff.mp (by simpa using admissible i (fun h => h))
  rw [hz] at hmass
  norm_num [erased, realize, thresholdMass] at hmass

def family : Registration arena.{u} (type_of% (@greatest_threshold_drift.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_threshold_drift.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other h => (h (Subsingleton.elim other role)).elim, rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} Unit, ⟨()⟩⟩, (fun _ => 0), (fun _ => 1), ?_⟩
    norm_num [actual, realize]

def lowerThresholdRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@greatest_threshold_drift.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.ConceptDynamics.Experiment.PairedThresholdDrift.greatest_threshold_drift.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Experiment.PairedThresholdDrift.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p reference => reference p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Experiment.PairedThresholdDrift
    definition := none
    coordinates := #[0, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "fn", "fn", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.PairedThresholdDrift
