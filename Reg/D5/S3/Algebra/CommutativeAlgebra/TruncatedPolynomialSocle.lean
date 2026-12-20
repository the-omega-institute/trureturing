import D5.S3.Algebra.CommutativeAlgebra.TruncatedPolynomialSocle
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.Polynomial.Quotient

/-! Observations of positive truncation and multiplication in the quotient. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.TruncatedPolynomialSocle

open _root_.D5.S3.Algebra.CommutativeAlgebra.TruncatedPolynomialSocle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u

private abbrev TestField := ULift.{u} ℚ

private abbrev degreeSignature :=
  signature Unit (fun _ => ℕ) (fun _ => Prop)

private def degreeActual : Realization degreeSignature :=
  realize degreeSignature (fun _ _ d => 0 < d) (fun e => nomatch e)

private def degreeRejected : Realization degreeSignature :=
  realize degreeSignature (fun _ _ _ => True) (fun e => nomatch e)

private abbrev localityArena : Arena where
  signature := degreeSignature
  Law R := ∀ {B : Type u} [CommRing B] [IsLocalRing B] {d : ℕ},
    R.readout () () d → IsLocalRing (Truncated B d)

private theorem locality_rejected : ¬ localityArena.{u}.Law degreeRejected := by
  intro law
  let := law (B := TestField.{u}) (d := 0) True.intro
  exact (one_ne_zero : (1 : Truncated TestField.{u} 0) ≠ 0)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (by simp [powerIdeal]))

private theorem degree_dependence : ObservationalDependence degreeSignature degreeActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 < (0 : ℕ)) ≠ (0 < (1 : ℕ))
  intro h
  exact Nat.lt_irrefl _ (h.symm ▸ Nat.one_pos)

def localitySource : Registration localityArena.{u} (type_of% @isLocalRing.{u}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@isLocalRing.{u}, degreeRejected, locality_rejected⟩
  sensitivity := sensitivity localityArena.Law degreeActual degreeRejected locality_rejected
  dependence := degree_dependence

private abbrev MultiplicationParameters :=
  Σ B : Type u, Σ _inst : CommRing B, Σ d : ℕ, Truncated B d

private abbrev QuotientState (p : MultiplicationParameters.{u}) : Type u :=
  letI := p.2.1
  Truncated p.1 p.2.2.1

private abbrev multiplicationSignature :=
  signature MultiplicationParameters.{u} QuotientState QuotientState

private def observedProduct (p : MultiplicationParameters.{u}) (a : QuotientState p) :
    QuotientState p :=
  letI := p.2.1
  a * p.2.2.2

private def multiplicationActual : Realization multiplicationSignature.{u} :=
  realize multiplicationSignature (fun _ p a => observedProduct p a) (fun e => nomatch e)

private def multiplicationRejected : Realization multiplicationSignature.{u} :=
  realize multiplicationSignature (fun _ p _ => letI := p.2.1; (1 : QuotientState p))
    (fun e => nomatch e)

private abbrev formulaArena : Arena where
  signature := multiplicationSignature.{u}
  Law R := ∀ {B : Type u} [inst : CommRing B] [IsLocalRing B]
    {d : ℕ} (hd : 0 < d) (x : Truncated B d),
    letI : IsLocalRing (Truncated B d) := isLocalRing hd
    (∀ a ∈ IsLocalRing.maximalIdeal (Truncated B d), R.readout () ⟨B, inst, d, x⟩ a = 0) ↔
      ∃! b : B, (∀ a ∈ IsLocalRing.maximalIdeal B, a * b = 0) ∧ topTerm d b = x

private abbrev transferArena : Arena where
  signature := multiplicationSignature.{u}
  Law R := ∀ {B : Type u} [inst : CommRing B] [IsLocalRing B] {d : ℕ} (hd : 0 < d)
    (_hsimple : ∀ h : B, h ≠ 0 → (∀ a ∈ IsLocalRing.maximalIdeal B, a * h = 0) →
      ∀ z : B, (∀ a ∈ IsLocalRing.maximalIdeal B, a * z = 0) → ∃ b : B, b * h = z),
    letI : IsLocalRing (Truncated B d) := isLocalRing hd
    ∀ h : Truncated B d, h ≠ 0 →
      (∀ a ∈ IsLocalRing.maximalIdeal (Truncated B d), a * h = 0) →
      ∀ z : Truncated B d,
        (∀ a ∈ IsLocalRing.maximalIdeal (Truncated B d), a * z = 0) →
        ∃ b : Truncated B d, R.readout () ⟨B, inst, d, h⟩ b = z

private theorem formula_rejected : ¬ formulaArena.{u}.Law multiplicationRejected := by
  intro law
  let : IsLocalRing (Truncated TestField.{u} 1) := isLocalRing Nat.one_pos
  have h := (socle_iff_existsUnique Nat.one_pos (0 : Truncated TestField.{u} 1)).mp
    (by simp)
  have hfalse := (law Nat.one_pos (0 : Truncated TestField.{u} 1)).mpr h 0
    (IsLocalRing.maximalIdeal _).zero_mem
  exact (one_ne_zero : (1 : Truncated TestField.{u} 1) ≠ 0) hfalse

private theorem transfer_rejected : ¬ transferArena.{u}.Law multiplicationRejected := by
  intro law
  let : IsLocalRing (Truncated TestField.{u} 1) := isLocalRing Nat.one_pos
  have hOne : ∀ a ∈ IsLocalRing.maximalIdeal (Truncated TestField.{u} 1), a * 1 = 0 := by
    have e : Truncated TestField.{u} 1 ≃+* TestField.{u} := by
      have hideal : powerIdeal TestField.{u} 1 =
          Ideal.span {Polynomial.X - Polynomial.C (0 : TestField.{u})} := by
        simp [powerIdeal]
      exact (Ideal.quotEquivOfEq hideal).trans
        (Polynomial.quotientSpanXSubCAlgEquiv (0 : TestField.{u})).toRingEquiv
    intro a ha
    rw [mul_one]
    by_contra hne
    have hu : IsUnit (e a) := isUnit_iff_ne_zero.mpr (fun h => hne (e.map_eq_zero_iff.mp h))
    exact ((IsLocalRing.mem_maximalIdeal _).mp ha) (by simpa using hu.map e.symm)
  obtain ⟨_, hfalse⟩ := law (B := TestField.{u}) Nat.one_pos
    (fun h hh _ z _ => ⟨z / h, div_mul_cancel₀ _ hh⟩) 1 one_ne_zero hOne 0 (by simp)
  exact (one_ne_zero : (1 : Truncated TestField.{u} 1) ≠ 0) hfalse

private theorem multiplication_dependence :
    ObservationalDependence multiplicationSignature.{u} multiplicationActual := by
  intro _
  let : IsLocalRing (Truncated TestField.{u} 1) := isLocalRing Nat.one_pos
  refine ⟨⟨TestField.{u}, inferInstance, 1, 1⟩, 0, 1, ?_⟩
  change (0 : Truncated TestField.{u} 1) * 1 ≠ 1 * 1
  simp

def formulaSource :
    Registration formulaArena.{u} (type_of% @socle_iff_existsUnique.{u}) where
  actual := multiplicationActual
  bridge := Iff.rfl
  variation := ⟨socle_iff_existsUnique, multiplicationRejected, formula_rejected⟩
  sensitivity := sensitivity formulaArena.Law multiplicationActual multiplicationRejected
    formula_rejected
  dependence := multiplication_dependence

def transferSource : Registration transferArena.{u} (type_of% @simpleSocle.{u}) where
  actual := multiplicationActual
  bridge := Iff.rfl
  variation := ⟨simpleSocle, multiplicationRejected, transfer_rejected⟩
  sensitivity := sensitivity transferArena.Law multiplicationActual multiplicationRejected
    transfer_rejected
  dependence := multiplication_dependence

def localityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isLocalRing.{u}) (Realization degreeSignature) Unit Unit where
  unitName := .str ``isLocalRing "audit"
  realizationName := ``localitySource
  realizationSource := none
  generated := false
  arena := .source ⟨localityArena⟩
  objectArena := .source ⟨localityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source localityArena ⟨localitySource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize degreeSignature (fun _ _ d => 0 < d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.TruncatedPolynomialSocle
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def formulaAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@socle_iff_existsUnique.{u}) (Realization multiplicationSignature.{u}) Unit Unit where
  unitName := .str ``socle_iff_existsUnique "audit"
  realizationName := ``formulaSource
  realizationSource := none
  generated := false
  arena := .source ⟨formulaArena⟩
  objectArena := .source ⟨formulaArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source formulaArena ⟨formulaSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize multiplicationSignature.{u}
    (fun _ p a => observedProduct p a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.TruncatedPolynomialSocle
    definition := none
    coordinates := #[0, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def transferAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@simpleSocle.{u}) (Realization multiplicationSignature.{u}) Unit Unit where
  unitName := .str ``simpleSocle "audit"
  realizationName := ``transferSource
  realizationSource := none
  generated := false
  arena := .source ⟨transferArena⟩
  objectArena := .source ⟨transferArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transferArena ⟨transferSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize multiplicationSignature.{u}
    (fun _ p a => observedProduct p a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.TruncatedPolynomialSocle
    definition := none
    coordinates := #[0, 3, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.TruncatedPolynomialSocle
