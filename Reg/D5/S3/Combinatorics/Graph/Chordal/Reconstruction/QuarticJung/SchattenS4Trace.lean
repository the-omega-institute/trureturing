import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Trace estimates constrain the observed quartic and Frobenius costs. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.QuarticJung Matrix Complex

noncomputable section

private abbrev matrixSig : Signature := signature Unit (fun _ => Matrix6) (fun _ => ℝ)

private def quarticActual : Realization matrixSig :=
  realize matrixSig (fun _ _ A => schatten4Pow A) (fun e => nomatch e)

private def negativeMatrix : Realization matrixSig :=
  realize matrixSig (fun _ _ _ => -1) (fun e => nomatch e)

private def positiveMatrix : Realization matrixSig :=
  realize matrixSig (fun _ _ _ => 1) (fun e => nomatch e)

private theorem quarticDependence : ObservationalDependence matrixSig quarticActual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  change schatten4Pow (0 : Matrix6) = schatten4Pow (1 : Matrix6) at h
  norm_num [schatten4Pow, Matrix.trace_one] at h

private abbrev quarticArena : Arena where
  signature := matrixSig
  Law R := ∀ A : Matrix6, 0 ≤ R.readout () () A ∧
    (A.IsHermitian → schatten4Pow A = (A ^ 4).trace.re)

private theorem quarticRejected : ¬ quarticArena.Law negativeMatrix := by
  intro h
  have hb := (h 0).1
  change (0 : ℝ) ≤ -1 at hb
  norm_num at hb

private abbrev projectionArena : Arena where
  signature := matrixSig
  Law R := ∀ A B : Matrix6,
    (hermitianPart A).IsHermitian ∧
    hermitianPart (A - B) = hermitianPart A - hermitianPart B ∧
    (A.IsHermitian → hermitianPart A = A) ∧
    R.readout () () ((1 / 2 : ℂ) • (A + Aᴴ)) ≤ schatten4Pow A

private theorem projectionRejected : ¬ projectionArena.Law positiveMatrix := by
  intro h
  have hb := (h 0 0).2.2.2
  change (1 : ℝ) ≤ schatten4Pow 0 at hb
  norm_num [schatten4Pow] at hb

private def frobeniusActual : Realization matrixSig :=
  realize matrixSig (fun _ _ A => frobeniusSq A) (fun e => nomatch e)

private theorem frobeniusDependence : ObservationalDependence matrixSig frobeniusActual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  change (Matrix.trace ((0 : Matrix6)ᴴ * 0)).re =
    (Matrix.trace ((1 : Matrix6)ᴴ * 1)).re at h
  norm_num [Matrix.trace_one] at h

private abbrev secondDerivativeArena : Arena where
  signature := matrixSig
  Law R := ∀ {X Z : Matrix6} (_hX : X.IsHermitian) (_hZ : Z.IsHermitian) (t : ℝ),
    deriv (deriv (fun s : ℝ => ((X - (s : ℂ) • Z) ^ 4).trace.re)) t =
      4 * (R.readout () () ((X - (t : ℂ) • Z) * Z) +
        1 / 2 * frobeniusSq ((X - (t : ℂ) • Z) * Z + Z * (X - (t : ℂ) • Z)))

private theorem secondDerivativeRejected : ¬ secondDerivativeArena.Law negativeMatrix := by
  intro h
  have hz : (0 : Matrix6).IsHermitian := by simp [Matrix.IsHermitian]
  have hb := h hz hz 0
  have ha := hermitian_quartic_second_derivative hz hz 0
  change _ = 4 * (-1 + 1 / 2 * frobeniusSq _) at hb
  have hzero : frobeniusSq (0 : Matrix6) = 0 := by
    change (Matrix.trace ((0 : Matrix6)ᴴ * 0)).re = 0
    simp
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, add_zero, hzero, mul_zero] at hb ha
  linarith

private abbrev traceSig : Signature := signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def traceActual : Realization traceSig :=
  realize traceSig (fun _ _ A => A.re) (fun e => nomatch e)

private def negativeTrace : Realization traceSig :=
  realize traceSig (fun _ _ _ => -1) (fun e => nomatch e)

private theorem traceDependence : ObservationalDependence traceSig traceActual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  change (0 : ℂ).re = (1 : ℂ).re at h
  norm_num at h

private abbrev tangentArena : Arena where
  signature := traceSig
  Law R := ∀ {X Z : Matrix6} (_hX : X.IsHermitian) (_hZ : Z.IsHermitian),
    ((X ^ 4).trace).re - 4 * ((X ^ 3 * Z).trace).re ≤ R.readout () () ((X - Z) ^ 4).trace

private theorem tangentRejected : ¬ tangentArena.Law negativeTrace := by
  intro h
  have hz : (0 : Matrix6).IsHermitian := by simp [Matrix.IsHermitian]
  have hb := h hz hz
  change _ ≤ (-1 : ℝ) at hb
  norm_num at hb

def quarticFamily : Registration quarticArena (type_of% @schatten4Pow_properties) where
  actual := quarticActual
  bridge := Iff.rfl
  variation := ⟨@schatten4Pow_properties, negativeMatrix, quarticRejected⟩
  sensitivity := sensitivity quarticArena.Law quarticActual negativeMatrix quarticRejected
  dependence := quarticDependence

def quartic : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten4Pow_properties) (Realization matrixSig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.schatten4Pow_properties.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace.quarticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quarticArena⟩
  objectArena := .source ⟨quarticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarticArena ⟨quarticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSig (fun _ _ A => schatten4Pow A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def projectionFamily : Registration projectionArena (type_of% @hermitianPart_properties) where
  actual := quarticActual
  bridge := Iff.rfl
  variation := ⟨@hermitianPart_properties, positiveMatrix, projectionRejected⟩
  sensitivity := sensitivity projectionArena.Law quarticActual positiveMatrix projectionRejected
  dependence := quarticDependence

def projection : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitianPart_properties) (Realization matrixSig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.hermitianPart_properties.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace.projectionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨projectionArena⟩
  objectArena := .source ⟨projectionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionArena ⟨projectionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSig (fun _ _ A => schatten4Pow A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def secondDerivativeFamily : Registration secondDerivativeArena (type_of% @hermitian_quartic_second_derivative) where
  actual := frobeniusActual
  bridge := Iff.rfl
  variation := ⟨@hermitian_quartic_second_derivative, negativeMatrix, secondDerivativeRejected⟩
  sensitivity := sensitivity secondDerivativeArena.Law frobeniusActual negativeMatrix secondDerivativeRejected
  dependence := frobeniusDependence

def secondDerivative : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitian_quartic_second_derivative) (Realization matrixSig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.hermitian_quartic_second_derivative.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace.secondDerivativeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨secondDerivativeArena⟩
  objectArena := .source ⟨secondDerivativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source secondDerivativeArena ⟨secondDerivativeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSig (fun _ _ A => frobeniusSq A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tangentFamily : Registration tangentArena (type_of% @hermitian_quartic_tangent) where
  actual := traceActual
  bridge := Iff.rfl
  variation := ⟨@hermitian_quartic_tangent, negativeTrace, tangentRejected⟩
  sensitivity := sensitivity tangentArena.Law traceActual negativeTrace tangentRejected
  dependence := traceDependence

def tangent : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitian_quartic_tangent) (Realization traceSig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.hermitian_quartic_tangent.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace.tangentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tangentArena⟩
  objectArena := .source ⟨tangentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tangentArena ⟨tangentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSig (fun _ _ A => A.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
