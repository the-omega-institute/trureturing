import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Trace estimates constrain the observed quartic and Frobenius costs. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.QuarticJung Matrix Complex

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

private def equalityActual : Realization sig :=
  realize sig (fun _ _ a b => a = b) (fun e => nomatch e)

private theorem equalityDependence : ObservationalDependence sig equalityActual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) = 0) = ((1 : ℝ) = 0) := congrFun h 0
  exact (ne_of_gt zero_lt_one) (Eq.mp he rfl)

private abbrev quarticArena : Arena where
  signature := sig
  Law R := ∀ A : Matrix6, R.readout () () 0 (schatten4Pow A) ∧
    (A.IsHermitian → schatten4Pow A = (A ^ 4).trace.re)

private theorem quarticRejected : ¬ quarticArena.Law rejected :=
  fun h => (h 0).1

private abbrev projectionArena : Arena where
  signature := sig
  Law R := ∀ A B : Matrix6,
    (hermitianPart A).IsHermitian ∧
    hermitianPart (A - B) = hermitianPart A - hermitianPart B ∧
    (A.IsHermitian → hermitianPart A = A) ∧
    R.readout () () (schatten4Pow ((1 / 2 : ℂ) • (A + Aᴴ))) (schatten4Pow A)

private theorem projectionRejected : ¬ projectionArena.Law rejected :=
  fun h => (h 0 0).2.2.2

private abbrev secondDerivativeArena : Arena where
  signature := sig
  Law R := ∀ {X Z : Matrix6} (_hX : X.IsHermitian) (_hZ : Z.IsHermitian) (t : ℝ),
    R.readout () () (deriv (deriv (fun s : ℝ => ((X - (s : ℂ) • Z) ^ 4).trace.re)) t)
      (4 * (frobeniusSq ((X - (t : ℂ) • Z) * Z) +
        1 / 2 * frobeniusSq ((X - (t : ℂ) • Z) * Z + Z * (X - (t : ℂ) • Z))))

private theorem secondDerivativeRejected : ¬ secondDerivativeArena.Law rejected :=
  fun h => h (X := 0) (Z := 0) (by simp [Matrix.IsHermitian]) (by simp [Matrix.IsHermitian]) 0

private abbrev tangentArena : Arena where
  signature := sig
  Law R := ∀ {X Z : Matrix6} (_hX : X.IsHermitian) (_hZ : Z.IsHermitian),
    R.readout () () (((X ^ 4).trace).re - 4 * ((X ^ 3 * Z).trace).re) (((X - Z) ^ 4).trace).re

private theorem tangentRejected : ¬ tangentArena.Law rejected :=
  fun h => h (X := 0) (Z := 0) (by simp [Matrix.IsHermitian]) (by simp [Matrix.IsHermitian])

def quarticFamily : Registration quarticArena (type_of% @schatten4Pow_properties) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@schatten4Pow_properties, rejected, quarticRejected⟩
  sensitivity := sensitivity quarticArena.Law actual rejected quarticRejected
  dependence := dependence

def quartic : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten4Pow_properties) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.schatten4Pow_properties.__information_unit
  realizationName := ``quarticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quarticArena⟩
  objectArena := .source ⟨quarticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarticArena ⟨quarticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def projectionFamily : Registration projectionArena (type_of% @hermitianPart_properties) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hermitianPart_properties, rejected, projectionRejected⟩
  sensitivity := sensitivity projectionArena.Law actual rejected projectionRejected
  dependence := dependence

def projection : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitianPart_properties) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.hermitianPart_properties.__information_unit
  realizationName := ``projectionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨projectionArena⟩
  objectArena := .source ⟨projectionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionArena ⟨projectionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def secondDerivativeFamily : Registration secondDerivativeArena
    (type_of% @hermitian_quartic_second_derivative) where
  actual := equalityActual
  bridge := Iff.rfl
  variation := ⟨@hermitian_quartic_second_derivative, rejected, secondDerivativeRejected⟩
  sensitivity :=
    sensitivity secondDerivativeArena.Law equalityActual rejected secondDerivativeRejected
  dependence := equalityDependence

def secondDerivative : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitian_quartic_second_derivative) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.hermitian_quartic_second_derivative.__information_unit
  realizationName := ``secondDerivativeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨secondDerivativeArena⟩
  objectArena := .source ⟨secondDerivativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source secondDerivativeArena ⟨secondDerivativeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tangentFamily : Registration tangentArena (type_of% @hermitian_quartic_tangent) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hermitian_quartic_tangent, rejected, tangentRejected⟩
  sensitivity := sensitivity tangentArena.Law actual rejected tangentRejected
  dependence := dependence

def tangent : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitian_quartic_tangent) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.hermitian_quartic_tangent.__information_unit
  realizationName := ``tangentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tangentArena⟩
  objectArena := .source ⟨tangentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tangentArena ⟨tangentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
