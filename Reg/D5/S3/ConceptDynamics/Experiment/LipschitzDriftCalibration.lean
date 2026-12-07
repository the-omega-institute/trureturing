import D5.S3.ConceptDynamics.Experiment.LipschitzDriftCalibration
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.LipschitzDriftCalibration

open _root_.D5.S3.ConceptDynamics.Experiment.LipschitzDriftCalibration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

abbrev signature : Signature where
  Params := Σ I : Type u, Σ _ : I, I
  State p := p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p reading => difference reading p.2.1 p.2.2) (fun e => nomatch e)

def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law obs :=
    ∀ {I : Type u} [Fintype I] [Nonempty I]
      (time reading template bound : I → ℝ) (gain rate : ℝ) (_rate_nonnegative : 0 ≤ rate),
      (∃ (drift : ℝ → ℝ) (err : I → ℝ),
        (∀ a b, |drift a - drift b| ≤ rate * |a - b|) ∧
        (∀ i, reading i = gain * template i + drift (time i) + err i) ∧
        (∀ i, |err i| ≤ bound i)) ↔
      ∀ i j, |obs.readout () ⟨I, i, j⟩ reading - gain * difference template i j| ≤
        bound i + bound j + rate * |time i - time j|

private def spike : ULift.{u} Bool → ℝ := fun i => if i.down then 1 else 0

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro enforce
  let zero : ULift.{u} Bool → ℝ := fun _ => 0
  have modified := enforce zero spike zero zero 0 0 (le_refl 0)
  have eraseFits :
      ∀ i j, |erased.readout () ⟨ULift.{u} Bool, i, j⟩ spike - 0 * difference zero i j| ≤
        zero i + zero j + 0 * |zero i - zero j| := by
    intro i j
    norm_num [erased, realize, zero]
  have original := (feasible_iff zero spike zero zero 0 0 (le_refl 0)).mp
    (modified.mpr eraseFits) ⟨true⟩ ⟨false⟩
  norm_num [spike, difference, zero] at original

def family : Registration arena.{u} (type_of% (@feasible_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_iff.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other h => (h (Subsingleton.elim other role)).elim, rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} Bool, ⟨true⟩, ⟨false⟩⟩, (fun _ => 0), spike, ?_⟩
    norm_num [actual, realize, spike, difference]

def differenceRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@feasible_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.ConceptDynamics.Experiment.LipschitzDriftCalibration.feasible_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Experiment.LipschitzDriftCalibration.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p reading => difference reading p.2.1 p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Experiment.LipschitzDriftCalibration
    definition := none
    coordinates := #[0, 10, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.LipschitzDriftCalibration
