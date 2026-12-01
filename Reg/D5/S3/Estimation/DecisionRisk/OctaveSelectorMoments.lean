import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments

open _root_.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev sig : Signature where
  Params := Unit
  State _ := Selector
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e)

/-- The uncalibrated observer reads the second-degree channel a second time. -/
def repeated : Realization sig := realize sig (fun _ _ t => moment 2 t) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law R := ∀ q z : ℝ,
    (∃ t : Selector, Admissible t ∧ moment 0 t = 1/4 ∧ moment 2 t = 7/24*q ∧
      R.readout () () t = 31/160*z) ↔
    19/56 ≤ q ∧ q ≤ 37/56 ∧ lower q ≤ z ∧ z ≤ 1-lower (1-q)

private theorem repeated_fails : ¬ arena.Law repeated := by
  intro h
  obtain ⟨t,_,_,sq,quart⟩ := (h (1/2) (1/2)).mpr (by norm_num [lower])
  change moment 2 t = _ at quart
  linarith

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  obtain ⟨l,_,_,_,hl⟩ := (octave_selector_moments (1/2) (lower (1/2))).mpr (by norm_num [lower])
  obtain ⟨h,_,_,_,hh⟩ := (octave_selector_moments (1/2) (1-lower (1/2))).mpr (by norm_num [lower])
  refine ⟨(),l,h,?_⟩
  change moment 4 l ≠ moment 4 h
  rw [hl,hh]
  norm_num [lower]

def evidence : Registration arena (type_of% (@octave_selector_moments)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@octave_selector_moments,repeated,repeated_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨repeated,?_,rfl,repeated_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def octaveRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@octave_selector_moments) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments.octave_selector_moments.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg","arg","body","arg","arg","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms octaveRegistration
end Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
