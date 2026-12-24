import D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence

open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace small_exact_signsProbe
private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℚ) (fun _ => ℚ)
private def actual : Realization signature :=
  realize signature (fun _ _ m => covariance m) (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () 2 = 0 ∧ covariance 3 < 0 ∧ covariance 4 = 0
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h.1
  change (1:ℚ) = 0 at bad
  norm_num [covariance,total,oneFixed,twoFixed,weightNone,weightOne,weightTwo,pairs,triples] at bad
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),3,5,?_⟩
  change covariance 3 ≠ covariance 5
  norm_num [covariance,total,oneFixed,twoFixed,weightNone,weightOne,weightTwo,pairs,triples]
def family : Registration arena (type_of% @small_exact_signs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨small_exact_signs, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@small_exact_signs) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence.small_exact_signsProbe.unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence.small_exact_signsProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => covariance m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end small_exact_signsProbe

namespace conditioning_obstructs_negative_assocProbe
private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℚ) (fun _ => ℚ)
private def actual : Realization signature :=
  realize signature (fun _ _ m => oneFixed m) (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 17920) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m : ℚ) (_hm : 4 < m), (R.readout () () m / total m)^2 < twoFixed / total m
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h 5 (by norm_num)
  change (17920 / total 5)^2 < twoFixed / total 5 at bad
  norm_num [covariance,total,oneFixed,twoFixed,weightNone,weightOne,weightTwo,pairs,triples] at bad
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),3,5,?_⟩
  change oneFixed 3 ≠ oneFixed 5
  norm_num [covariance,total,oneFixed,twoFixed,weightNone,weightOne,weightTwo,pairs,triples]
def family : Registration arena (type_of% @conditioning_obstructs_negative_assoc) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨conditioning_obstructs_negative_assoc, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@conditioning_obstructs_negative_assoc) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence.conditioning_obstructs_negative_assocProbe.unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence.conditioning_obstructs_negative_assocProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => oneFixed m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end conditioning_obstructs_negative_assocProbe

end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence
