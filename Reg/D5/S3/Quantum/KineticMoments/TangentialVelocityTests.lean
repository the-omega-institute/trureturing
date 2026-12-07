import D5.S3.Quantum.KineticMoments.TangentialVelocityTests
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.Quantum.KineticMoments.TangentialVelocityTests

open _root_.D5.S3.Quantum.KineticMoments.TangentialVelocityTests (weighted_tests)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe uK uA uI

abbrev signature : Signature where
  Params := Type uA
  State A := A
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ A := A
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{uA} :=
  realize signature (fun _ _ weight => weight) (fun e => nomatch e)

-- Erase the polynomial witness fiber without requiring a ring instance on every state type.
open Classical in
def erased : Realization signature.{uA} :=
  realize signature (fun _ A weight => if h : A = Polynomial (ULift.{uA} ℚ) then
    Eq.mp h.symm 0 else weight) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{uA}
  Law obs :=
    ∀ {K : Type uK} {A : Type uA} {I : Type uI} [CommRing K] [CommRing A] [Algebra K A]
      (alongFirst alongSecond : Derivation K A A) (weight : A) (velocity : I → A)
      (firstDirection secondDirection : I → K)
      (_firstWeight : alongFirst weight = 0) (_secondWeight : alongSecond weight = 0)
      (_firstVelocity : ∀ i, alongFirst (velocity i) = algebraMap K A (firstDirection i))
      (_secondVelocity : ∀ i, alongSecond (velocity i) = algebraMap K A (secondDirection i)),
      alongFirst (alongSecond weight) = 0 ∧
      (∀ i, alongFirst (alongSecond (weight * velocity i)) = 0) ∧
      ∀ i j, alongFirst (alongSecond (weight * (velocity i * velocity j))) =
        obs.readout () A weight * algebraMap K A
          (firstDirection i * secondDirection j + secondDirection i * firstDirection j)

private theorem erased_fails : ¬ arena.{uK, uA, uI}.Law erased := by
  intro enforce
  let _ : Algebra (ULift.{uK} ℚ) (ULift.{uA} ℚ) := ULift.algebra' ℚ _
  let _ : Algebra (ULift.{uK} ℚ) (Polynomial (ULift.{uA} ℚ)) := ULift.algebra' ℚ _
  let _ : IsScalarTower (ULift.{uK} ℚ) (ULift.{uA} ℚ) (Polynomial (ULift.{uA} ℚ)) :=
    inferInstance
  let D : Derivation (ULift.{uK} ℚ) (Polynomial (ULift.{uA} ℚ)) (Polynomial (ULift.{uA} ℚ)) :=
    Polynomial.derivative'.restrictScalars (ULift.{uK} ℚ)
  have witness := enforce (K := ULift.{uK} ℚ) (A := Polynomial (ULift.{uA} ℚ))
    (I := PUnit.{uI + 1}) D D 1 (fun _ => Polynomial.X)
    (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    (fun _ => by simp [D]) (fun _ => by simp [D])
  have impossible := witness.2.2 PUnit.unit PUnit.unit
  have erasedZero :
      erased.readout () (Polynomial (ULift.{uA} ℚ)) 1 = 0 := by
    simp [erased, realize]
  rw [erasedZero, zero_mul] at impossible
  simp [D] at impossible
  have coefficient := congrArg (fun p : Polynomial (ULift.{uA} ℚ) => p.coeff 0) impossible
  have twoZero : (2 : ULift.{uA} ℚ) = 0 := by
    simpa [← two_mul] using coefficient
  have rationalZero : (2 : ℚ) = 0 := congrArg ULift.down twoZero
  norm_num at rationalZero

def family : Registration arena.{uK, uA, uI} (type_of% (@weighted_tests.{uK, uA, uI})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_tests.{uK, uA, uI}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other h => (h (Subsingleton.elim other role)).elim, rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    exact ⟨ULift.{uA} ℚ, 0, 1, zero_ne_one⟩

def weightRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@weighted_tests.{uK, uA, uI}) (Realization signature.{uA}) Unit Unit where
  unitName := `D5.S3.Quantum.KineticMoments.TangentialVelocityTests.weighted_tests.__information_unit
  realizationName := `Reg.D5.S3.Quantum.KineticMoments.TangentialVelocityTests.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{uK, uA, uI}⟩
  objectArena := .source ⟨arena.{uK, uA, uI}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{uK, uA, uI} ⟨family.{uK, uA, uI}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ weight => weight) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.KineticMoments.TangentialVelocityTests
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.KineticMoments.TangentialVelocityTests
