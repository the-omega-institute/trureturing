import D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Arith.PolynomialValues.KurkovNumeratorValues

open _root_.D5.S1.Recurrence.Invariants.SelfReferentialQuotientFirstOccurrence (T)
open _root_.D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization (Q sourcePolynomial)
open _root_.D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open Polynomial

private abbrev unitSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ[X])

private def unitReadout (_ _ : Unit) (m : ℕ) : ℚ[X] := Q (1 : ℚ) m

private def unitActual : Realization unitSignature :=
  realize unitSignature unitReadout (fun e => nomatch e)

private def unitZero : Realization unitSignature :=
  realize unitSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem unitDependence : ObservationalDependence unitSignature unitActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change Q (1 : ℚ) 0 ≠ Q (1 : ℚ) 1
  intro h
  have he := congrArg (eval 0) h
  norm_num [Q] at he

private abbrev polynomialSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ[X])

private def polynomialReadout (_ _ : Unit) (n : ℕ) : ℤ[X] := sourcePolynomial n

private def polynomialActual : Realization polynomialSignature :=
  realize polynomialSignature polynomialReadout (fun e => nomatch e)

private def polynomialZero : Realization polynomialSignature :=
  realize polynomialSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem polynomialDependence :
    ObservationalDependence polynomialSignature polynomialActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change sourcePolynomial 0 ≠ sourcePolynomial 1
  simp [sourcePolynomial]

private abbrev seriesSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ → ℝ)

private def seriesReadout (_ _ : Unit) (h : ℕ) : ℕ → ℝ := factorialTerm h

private def seriesActual : Realization seriesSignature :=
  realize seriesSignature seriesReadout (fun e => nomatch e)

private theorem seriesDependence : ObservationalDependence seriesSignature seriesActual := by
  intro role
  refine ⟨(), 1, 2, ?_⟩
  change factorialTerm 1 ≠ factorialTerm 2
  intro h
  have he := congrFun h 2
  norm_num [factorialTerm, Nat.factorial_succ] at he

namespace UnitValues

private abbrev arena : Arena where
  signature := unitSignature
  Law V := ∀ m : ℕ,
    (V.readout () () m).eval 0 = (T m : ℚ) ∧
    (Q (1 : ℚ) (m + 1)).eval (-1) = (T m : ℚ) ∧
    (Q (1 : ℚ) m).derivative.eval 0 =
      (m.factorial : ℚ) * ∑ k ∈ Finset.range m, (1 / (↑(k + 1) : ℚ)) *
        ∑ j ∈ Finset.range (k + 1), 1 / (j.factorial : ℚ)

private theorem variation_fails : ¬ arena.Law unitZero := by
  intro law
  have he := (law 0).1
  norm_num [unitZero, realize, T] at he

def family : Registration arena (type_of% (@unit_values)) where
  actual := unitActual
  bridge := Iff.rfl
  variation := ⟨@unit_values, unitZero, variation_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law unitActual unitZero variation_fails
  dependence := unitDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@unit_values) (Realization unitSignature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.unit_values.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.UnitValues.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize unitSignature unitReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnitValues

namespace CoefficientRows

private abbrev arena : Arena where
  signature := unitSignature
  Law V := ∀ m : ℕ,
    let p := V.readout () () m
    p.natDegree = m ∧
    (increasingRow (m + 1)).map (fun c : ℕ => (c : ℚ)) =
      (List.range (m + 1)).map p.coeff ∧
    (decreasingRow (m + 1)).map (fun c : ℕ => (c : ℚ)) =
      (List.range (m + 1)).reverse.map p.coeff

private theorem variation_fails : ¬ arena.Law unitZero := by
  intro law
  have he := (law 1).1
  simp [unitZero, realize] at he

def family : Registration arena (type_of% (@coefficient_rows)) where
  actual := unitActual
  bridge := Iff.rfl
  variation := ⟨@coefficient_rows, unitZero, variation_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law unitActual unitZero variation_fails
  dependence := unitDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coefficient_rows) (Realization unitSignature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.coefficient_rows.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.CoefficientRows.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize unitSignature unitReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientRows


namespace EvalOne

private abbrev arena : Arena where
  signature := polynomialSignature
  Law V := ∀ n : ℕ, 0 < n →
    (V.readout () () n).eval₂ (Int.castRingHom ℚ) 1 =
      (∑ k ∈ Finset.range n, (k.factorial : ℚ) * ((2 * n - 1).choose k : ℚ)) ∧
    (sourcePolynomial n).eval₂ (Int.castRingHom ℚ) 1 =
      (T (2 * n - 1) : ℚ) -
        ((2 * n - 1).factorial : ℚ) / ((n - 1).factorial : ℚ) * (T (n - 1) : ℚ)

private theorem variation_fails : ¬ arena.Law polynomialZero := by
  intro law
  have he := (law 1 (by decide)).1
  norm_num [polynomialZero, realize] at he

def family : Registration arena (type_of% (@source_eval_one)) where
  actual := polynomialActual
  bridge := Iff.rfl
  variation := ⟨@source_eval_one, polynomialZero, variation_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law polynomialActual polynomialZero variation_fails
  dependence := polynomialDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@source_eval_one) (Realization polynomialSignature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.source_eval_one.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.EvalOne.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize polynomialSignature polynomialReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvalOne

namespace FactorialBlock

private abbrev arena : Arena where
  signature := polynomialSignature
  Law V := ∀ h m : ℕ,
    (∑ N ∈ Finset.Ico (h * m) (h * m + h), (m.factorial : ℝ) ^ h / (N.factorial : ℝ)) =
      (m.factorial : ℝ) ^ h * (V.readout () () h).eval₂ (Int.castRingHom ℝ) (m : ℝ) /
        ((h * m + h - 1).factorial : ℝ)

private theorem variation_fails : ¬ arena.Law polynomialZero := by
  intro law
  have he := law 1 0
  norm_num [polynomialZero, realize, Finset.sum_Ico_eq_sum_range] at he

def family : Registration arena (type_of% (@factorial_block)) where
  actual := polynomialActual
  bridge := Iff.rfl
  variation := ⟨@factorial_block, polynomialZero, variation_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law polynomialActual polynomialZero variation_fails
  dependence := polynomialDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@factorial_block) (Realization polynomialSignature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.factorial_block.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.FactorialBlock.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize polynomialSignature polynomialReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FactorialBlock

namespace FactorialSeries

private abbrev arena : Arena where
  signature := seriesSignature
  Law V := ∀ {h : ℕ}, 2 ≤ h →
    Summable (V.readout () () h) ∧ Summable (blockTerm h) ∧
      ∑' N, factorialTerm h N = ∑' m, blockTerm h m

private def seriesOne : Realization seriesSignature :=
  realize seriesSignature (fun _ _ _ _ => 1) (fun e => nomatch e)

private theorem variation_fails : ¬ arena.Law seriesOne := by
  intro law
  have hs : Summable (fun _ : ℕ => (1 : ℝ)) := (law (h := 2) (by decide)).1
  simp [summable_const_iff] at hs

def family : Registration arena (type_of% (@factorial_series)) where
  actual := seriesActual
  bridge := Iff.rfl
  variation := ⟨@factorial_series, seriesOne, variation_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law seriesActual seriesOne variation_fails
  dependence := seriesDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@factorial_series) (Realization seriesSignature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.factorial_series.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.FactorialSeries.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize seriesSignature seriesReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FactorialSeries

namespace FactorialSeriesOne

private abbrev arena : Arena where
  signature := seriesSignature
  Law V := ¬ Summable (V.readout () () 1) ∧ ¬ Summable (blockTerm 1)

private def seriesZero : Realization seriesSignature :=
  realize seriesSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem variation_fails : ¬ arena.Law seriesZero := by
  intro law
  exact law.1 summable_zero

def family : Registration arena (type_of% (@factorial_series_one)) where
  actual := seriesActual
  bridge := Iff.rfl
  variation := ⟨@factorial_series_one, seriesZero, variation_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law seriesActual seriesZero variation_fails
  dependence := seriesDependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@factorial_series_one) (Realization seriesSignature) Unit Unit where
  unitName := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.factorial_series_one.__information_unit
  realizationName := `Reg.D5.S3.Arith.PolynomialValues.KurkovNumeratorValues.FactorialSeriesOne.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize seriesSignature seriesReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FactorialSeriesOne

end Reg.D5.S3.Arith.PolynomialValues.KurkovNumeratorValues
