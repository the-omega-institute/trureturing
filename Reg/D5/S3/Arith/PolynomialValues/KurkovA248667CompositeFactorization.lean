import D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Ring.ULift
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization

open _root_.D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open Polynomial

universe u v

/-! The coefficient and map laws observe the same polynomial recurrence.
The coefficient law varies the leading-coefficient occurrence and keeps
the vanishing of the higher coefficients in the full statement. -/

private abbrev RecurrenceParams := Σ R : Type u, Σ _ : CommRing R, R

private abbrev recurrenceSignature :=
  Reg.Support.UniverseSingleReadout.signature RecurrenceParams.{u}
    (fun _ => ℕ) (fun p => letI : CommRing p.1 := p.2.1; Polynomial p.1)

private def recurrenceReadout (_ : Unit) (p : RecurrenceParams.{u}) (m : ℕ) :
    @Polynomial p.1 (letI : CommRing p.1 := p.2.1; inferInstance) :=
  @Q p.1 p.2.1 p.2.2 m

private def recurrenceActual : Realization recurrenceSignature.{u} :=
  realize recurrenceSignature recurrenceReadout (fun e => nomatch e)

private def recurrenceZero : Realization recurrenceSignature.{u} :=
  realize recurrenceSignature
    (fun _ p _ => letI : CommRing p.1 := p.2.1; 0) (fun e => nomatch e)

private theorem recurrenceDependence :
    ObservationalDependence recurrenceSignature.{u} recurrenceActual := by
  intro i
  refine ⟨⟨ULift.{u} ℤ, inferInstance, 1⟩, 0, 1, ?_⟩
  change Q (1 : ULift.{u} ℤ) 0 ≠ Q (1 : ULift.{u} ℤ) 1
  intro h
  have hc := congrArg (fun P : Polynomial (ULift.{u} ℤ) => P.coeff 1) h
  simp [Q, coeff_one] at hc

namespace Coefficient

private abbrev arena : Arena where
  signature := recurrenceSignature.{u}
  Law V := ∀ {R : Type u} [inst : CommRing R] (a : R) (m : ℕ),
    (∀ k, m < k → (Q a m).coeff k = 0) ∧ (V.readout () ⟨R, inst, a⟩ m).coeff m = a ^ m

private theorem zero_fails : ¬ arena.{u}.Law recurrenceZero := by
  intro h
  have hc := (h (R := ULift.{u} ℤ) 1 0).2
  simp [recurrenceZero, realize] at hc

def family : Registration arena.{u} (type_of% (@Q_coeff.{u})) where
  actual := recurrenceActual
  bridge := Iff.rfl
  variation := ⟨@Q_coeff, recurrenceZero, zero_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law recurrenceActual recurrenceZero zero_fails
  dependence := recurrenceDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Q_coeff.{u}) (Realization recurrenceSignature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization.Q_coeff.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization.Coefficient.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recurrenceSignature.{u} recurrenceReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coefficient

namespace Map

private abbrev arena : Arena where
  signature := recurrenceSignature.{u}
  Law V := ∀ {R : Type u} {S : Type v} [inst : CommRing R] [CommRing S]
    (f : R →+* S) (a : R) (m : ℕ),
    (V.readout () ⟨R, inst, a⟩ m).map f = Q (f a) m

private theorem zero_fails : ¬ arena.{u, v}.Law recurrenceZero := by
  intro h
  let f : ULift.{u} ℤ →+* ULift.{v} ℤ :=
    (ULift.ringEquiv.symm : ℤ ≃+* ULift.{v} ℤ).toRingHom.comp ULift.ringEquiv.toRingHom
  have hp := h f 1 0
  simp [recurrenceZero, realize, Q] at hp

def family : Registration arena.{u, v} (type_of% (@Q_map.{u, v})) where
  actual := recurrenceActual
  bridge := Iff.rfl
  variation := ⟨@Q_map, recurrenceZero, zero_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u, v}.Law recurrenceActual recurrenceZero zero_fails
  dependence := recurrenceDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Q_map.{u, v}) (Realization recurrenceSignature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization.Q_map.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization.Map.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recurrenceSignature.{u} recurrenceReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Map

private abbrev divisorSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Polynomial ℤ)

private def divisorReadout (_ _ : Unit) (p : ℕ) : Polynomial ℤ := C (p : ℤ)

private def divisorActual : Realization divisorSignature :=
  realize divisorSignature divisorReadout (fun e => nomatch e)

private def divisorOne : Realization divisorSignature :=
  realize divisorSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem divisorDependence : ObservationalDependence divisorSignature divisorActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change C (0 : ℤ) ≠ C 1
  simp

namespace Primitive

private abbrev arena : Arena where
  signature := divisorSignature
  Law V := ∀ P : ℤ[X], P.IsPrimitive ↔
    ∀ p : ℕ, Nat.Prime p → ¬ V.readout () () p ∣ P

private theorem one_fails : ¬ arena.Law divisorOne := by
  intro h
  exact (h 1).mp (by simp) 2 Nat.prime_two (one_dvd _)

def family : Registration arena (type_of% (@primitive_iff_no_prime)) where
  actual := divisorActual
  bridge := Iff.rfl
  variation := ⟨primitive_iff_no_prime, divisorOne, one_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law divisorActual divisorOne one_fails
  dependence := divisorDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@primitive_iff_no_prime) (Realization divisorSignature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization.primitive_iff_no_prime.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization.Primitive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize divisorSignature divisorReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Primitive

namespace Reduction

private abbrev arena : Arena where
  signature := divisorSignature
  Law V := ∀ (P : ℤ[X]) (p : ℕ),
    V.readout () () p ∣ P ↔ P.map (Int.castRingHom (ZMod p)) = 0

private theorem one_fails : ¬ arena.Law divisorOne := by
  intro h
  have hz := (h 1 2).mp (one_dvd _)
  simp at hz

def family : Registration arena (type_of% (@C_dvd_iff_zmod)) where
  actual := divisorActual
  bridge := Iff.rfl
  variation := ⟨C_dvd_iff_zmod, divisorOne, one_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law divisorActual divisorOne one_fails
  dependence := divisorDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@C_dvd_iff_zmod) (Realization divisorSignature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization.C_dvd_iff_zmod.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization.Reduction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize divisorSignature divisorReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reduction

end Reg.D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
