import D5.S3.ConceptDynamics.Experiment.CommonGainRatios
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.CommonGainRatios

open _root_.D5.S3.ConceptDynamics.Experiment.CommonGainRatios (compatible_iff)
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
  realize signature (fun _ _ gainFloor => gainFloor) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs :=
    ∀ {I : Type u} (numerator ratio cap : I → ℝ)
      (reference refCap gainFloor : ℝ)
      (_hgain : 0 < gainFloor) (_hrefCap : 0 ≤ refCap)
      (_hclear : refCap < gainFloor * reference),
      (∃ (gain refError : ℝ) (error : I → ℝ), gainFloor ≤ gain ∧
        |refError| ≤ refCap ∧ (∀ i, |error i| ≤ cap i) ∧
        ∀ i, ratio i = (gain * numerator i + error i) / (gain * reference + refError)) ↔
      ∃ observedReference : ℝ,
        |observedReference - gainFloor * reference| ≤ refCap ∧
        ∀ i, |ratio i * observedReference - obs.readout () () gainFloor * numerator i| ≤ cap i

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro enforce
  have modified := enforce (I := PUnit.{u + 1}) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    1 0 1 zero_lt_one le_rfl (by norm_num)
  obtain ⟨observedReference, referenceFits, numeratorFits⟩ := modified.mp (by
    refine ⟨1, 0, fun _ => 0, le_rfl, ?_, ?_, ?_⟩ <;> norm_num)
  have referenceFixed : observedReference = 1 := by
    have h := le_antisymm (show |observedReference - 1| ≤ 0 by simpa using referenceFits)
      (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  have impossible := numeratorFits PUnit.unit
  norm_num [referenceFixed, erased, realize] at impossible

def family : Registration arena.{u} (type_of% (@compatible_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compatible_iff.{u}, erased, erased_fails⟩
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

def gainFloorRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@compatible_iff.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Experiment.CommonGainRatios.compatible_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Experiment.CommonGainRatios.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ gainFloor => gainFloor) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Experiment.CommonGainRatios
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.CommonGainRatios
