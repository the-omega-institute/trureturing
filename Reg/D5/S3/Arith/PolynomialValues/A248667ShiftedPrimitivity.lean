import D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The readout is the numerator polynomial indexed by a natural number.
The parameter is the integer shift. Each law retains its original positivity hypotheses.
The closure laws observe the conclusion and keep the original numerator polynomials
in their premises. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity

open _root_.D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity
open _root_.D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization (Q)
open _root_.D5.S1.Recurrence.Invariants.SelfReferentialQuotientFirstOccurrence (T)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open Polynomial

private abbrev signature := Reg.Support.SingleDependentReadout.signature ℤ
  (fun _ => ℕ) (fun _ => Polynomial ℤ)

private def observe (_ : Unit) (r : ℤ) (n : ℕ) : Polynomial ℤ :=
  shiftedNumerator n r

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 1, 2, ?_⟩
  change shiftedNumerator 1 0 ≠ shiftedNumerator 2 0
  intro h
  have hc := congrArg (fun P : Polynomial ℤ => P.coeff 1) h
  norm_num [shiftedNumerator, Q, add_comp, mul_comp, C_comp, X_comp, coeff_one] at hc

private theorem one_primitive (r : ℤ) : (shiftedNumerator 1 r).IsPrimitive := by
  simp [shiftedNumerator, Q]

namespace Reduction

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n d : ℕ), 0 < n → 0 < d → d ∣ n → ∀ r : ℤ,
    (R.readout () r n).map (Int.castRingHom (ZMod d)) =
      C (T (((r - 1) % (d : ℤ)).toNat) : ZMod d)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff 0)
    (h 2 2 (by decide) (by decide) (by decide) 1)
  norm_num [erased, realize, T] at hc

def family : Registration arena (type_of% (@shiftedNumerator_map_eq_C)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shiftedNumerator_map_eq_C, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shiftedNumerator_map_eq_C) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity.shiftedNumerator_map_eq_C.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity.Reduction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reduction

namespace Criterion

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ), 0 < n → ∀ r : ℤ,
    (R.readout () r n).IsPrimitive ↔
      ∀ p : ℕ, Nat.Prime p → p ∣ n →
        (T (((r - 1) % (p : ℤ)).toNat) : ZMod p) ≠ 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hn : 0 < (1 : ℕ) := Nat.one_pos
  have hresidues := (shiftedNumerator_isPrimitive_iff 1 hn 0).mp (one_primitive 0)
  have hprimitive := (h 1 hn 0).mpr hresidues
  exact hprimitive.ne_zero rfl

def family : Registration arena (type_of% (@shiftedNumerator_isPrimitive_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shiftedNumerator_isPrimitive_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shiftedNumerator_isPrimitive_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity.shiftedNumerator_isPrimitive_iff.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity.Criterion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion

namespace DivisorClosure

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n d : ℕ) (r : ℤ), 0 < n → 0 < d → d ∣ n →
    (shiftedNumerator n r).IsPrimitive → (R.readout () r d).IsPrimitive

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hprimitive := h 1 1 0 Nat.one_pos Nat.one_pos (dvd_refl 1) (one_primitive 0)
  exact hprimitive.ne_zero rfl

def family : Registration arena (type_of% (@shiftedNumerator_divisor_closed)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shiftedNumerator_divisor_closed, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shiftedNumerator_divisor_closed) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity.shiftedNumerator_divisor_closed.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity.DivisorClosure.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DivisorClosure

namespace ProductClosure

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) (r : ℤ), 0 < n → 0 < m →
    (shiftedNumerator n r).IsPrimitive → (shiftedNumerator m r).IsPrimitive →
      (R.readout () r (n * m)).IsPrimitive

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hprimitive := h 1 1 0 Nat.one_pos Nat.one_pos (one_primitive 0) (one_primitive 0)
  exact hprimitive.ne_zero rfl

def family : Registration arena (type_of% (@shiftedNumerator_mul_closed)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shiftedNumerator_mul_closed, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shiftedNumerator_mul_closed) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity.shiftedNumerator_mul_closed.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity.ProductClosure.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductClosure

end Reg.D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity
