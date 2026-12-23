import D5.S3.Quantum.Measurement.Dephasing.SharedPhasePPT
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

/-! Registers threshold dependence of the sharp positive contraction bound. -/

noncomputable section

open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.SharedPhasePPT

open _root_.D5.S3.Quantum.Measurement.Dephasing.SharedPhasePPT
  (coherenceScore feasible_score_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ threshold => threshold) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs :=
    ∀ {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] (threshold : ℝ),
      (∃ A : Matrix I I ℂ, A.PosSemidef ∧ ((1 : Matrix I I ℂ) - A).PosSemidef ∧
        threshold ≤ coherenceScore A) ↔
      obs.readout () () threshold ≤ (Fintype.card I : ℝ) - 1

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro mutant
  let I := PUnit.{u+1}
  have allowed := (mutant (I := I) 1).mpr (by norm_num [erased, realize, I])
  have impossible := (feasible_score_iff (I := I) 1).mp allowed
  norm_num [I] at impossible

def family : Registration arena.{u} (type_of% (@feasible_score_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_score_iff.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other h => (h (Subsingleton.elim other role)).elim, rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    norm_num [actual, realize]

def thresholdRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@feasible_score_iff.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Dephasing.SharedPhasePPT.feasible_score_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.SharedPhasePPT.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ threshold => threshold) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.SharedPhasePPT
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.SharedPhasePPT
