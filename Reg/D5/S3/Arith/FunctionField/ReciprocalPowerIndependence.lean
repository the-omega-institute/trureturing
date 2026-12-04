import D5.S3.Arith.FunctionField.ReciprocalPowerIndependence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.FieldLift

/-! Source-bound audit of the field-indexed family of reciprocal powers. -/

namespace Reg.D5.S3.Arith.FunctionField.ReciprocalPowerIndependence

open _root_.D5.S3.Arith.FunctionField.ReciprocalPowerIndependence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

abbrev signature : Signature where
  Params := Σ K : Type u, Field K
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := letI := p.2; RatFunc p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p => @reciprocalPowerTerm p.1 p.2) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ =>
    letI : Field p.1 := p.2
    0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ (K : Type u) [inst : Field K],
    LinearIndependent K (R.readout () ⟨K, inst⟩)

private theorem zero_family_dependent (K : Type u) [Field K] :
    ¬ LinearIndependent K (fun _ : ℕ => (0 : RatFunc K)) := by
  intro hzero
  have hone := linearIndependent_iff'.mp hzero {0} (fun _ => 1) (by simp) 0 (by simp)
  exact one_ne_zero hone

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact zero_family_dependent (ULift.{u} ℚ) (h (ULift.{u} ℚ))

def family : Registration arena.{u} (type_of% @linear_independent_reciprocal_powers.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨linear_independent_reciprocal_powers, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    have distinct (K : Type u) [Field K] : reciprocalPowerTerm K 0 ≠ reciprocalPowerTerm K 1 :=
      (linear_independent_reciprocal_powers K).injective.ne Nat.zero_ne_one
    refine ⟨⟨ULift.{u} ℚ, inferInstance⟩, 0, 1, ?_⟩
    exact distinct (ULift.{u} ℚ)

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@linear_independent_reciprocal_powers.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Arith.FunctionField.ReciprocalPowerIndependence.unit
  realizationName := `Reg.D5.S3.Arith.FunctionField.ReciprocalPowerIndependence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p => @reciprocalPowerTerm p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.FunctionField.ReciprocalPowerIndependence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.FunctionField.ReciprocalPowerIndependence
