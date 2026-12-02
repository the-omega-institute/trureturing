import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The trace identities and tangent bounds constrain the Schatten cost readouts. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.CubicQuarticJung Matrix Complex

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def leActual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def eqActual : Realization sig :=
  realize sig (fun _ _ a b => a = b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem leDependence : ObservationalDependence sig leActual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

private theorem eqDependence : ObservationalDependence sig eqActual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) = 0) = ((1 : ℝ) = 0) := congrFun h 0
  exact (ne_of_gt zero_lt_one) (Eq.mp he rfl)

private theorem zeroHermitian : (0 : Matrix4).IsHermitian := by
  simp [Matrix.IsHermitian]

private abbrev power4Arena : Arena where
  signature := sig
  Law R := ∀ {A : Matrix4} (_hA : A.IsHermitian),
    R.readout () () (schatten4Pow A) (A ^ 4).trace.re

private theorem power4Rejected : ¬ power4Arena.Law rejected :=
  fun h => h (A := 0) zeroHermitian

def power4Family : Registration power4Arena (type_of% @schatten4Pow_of_hermitian) where
  actual := eqActual
  bridge := Iff.rfl
  variation := ⟨@schatten4Pow_of_hermitian, rejected, power4Rejected⟩
  sensitivity := sensitivity power4Arena.Law eqActual rejected power4Rejected
  dependence := eqDependence

def power4 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten4Pow_of_hermitian) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.schatten4Pow_of_hermitian.__information_unit
  realizationName := ``power4Family
  realizationSource := none
  generated := false
  arena := .source ⟨power4Arena⟩
  objectArena := .source ⟨power4Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source power4Arena ⟨power4Family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev power6Arena : Arena where
  signature := sig
  Law R := ∀ {A : Matrix4} (_hA : A.IsHermitian),
    R.readout () () (schatten6Pow A) (A ^ 6).trace.re

private theorem power6Rejected : ¬ power6Arena.Law rejected :=
  fun h => h (A := 0) zeroHermitian

def power6Family : Registration power6Arena (type_of% @schatten6Pow_of_hermitian) where
  actual := eqActual
  bridge := Iff.rfl
  variation := ⟨@schatten6Pow_of_hermitian, rejected, power6Rejected⟩
  sensitivity := sensitivity power6Arena.Law eqActual rejected power6Rejected
  dependence := eqDependence

def power6 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten6Pow_of_hermitian) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.schatten6Pow_of_hermitian.__information_unit
  realizationName := ``power6Family
  realizationSource := none
  generated := false
  arena := .source ⟨power6Arena⟩
  objectArena := .source ⟨power6Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source power6Arena ⟨power6Family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev projectionArena : Arena where
  signature := sig
  Law R := ∀ A B : Matrix4,
    (hermitianPart4 A).IsHermitian ∧
    hermitianPart4 (A - B) = hermitianPart4 A - hermitianPart4 B ∧
    (A.IsHermitian → hermitianPart4 A = A) ∧
    R.readout () () (schatten4Pow (hermitianPart4 A)) (schatten4Pow A) ∧
    R.readout () () (schatten6Pow (hermitianPart4 A)) (schatten6Pow A)

private theorem projectionRejected : ¬ projectionArena.Law rejected :=
  fun h => (h 0 0).2.2.2.1

def projectionFamily : Registration projectionArena (type_of% @hermitianPart4_properties) where
  actual := leActual
  bridge := Iff.rfl
  variation := ⟨@hermitianPart4_properties, rejected, projectionRejected⟩
  sensitivity := sensitivity projectionArena.Law leActual rejected projectionRejected
  dependence := leDependence

def projection : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitianPart4_properties) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.hermitianPart4_properties.__information_unit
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "arg", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev secondDerivativeArena : Arena where
  signature := sig
  Law R := ∀ {X Z : Matrix4} (_hX : X.IsHermitian) (_hZ : Z.IsHermitian) (t : ℝ),
    R.readout () () (deriv (deriv (fun s : ℝ => ((X - (s : ℂ) • Z) ^ 6).trace.re)) t)
      (6 * (frobeniusSq4 ((X - (t : ℂ) • Z) ^ 2 * Z +
        (X - (t : ℂ) • Z) * Z * (X - (t : ℂ) • Z)) +
        frobeniusSq4 ((X - (t : ℂ) • Z) ^ 2 * Z)))

private theorem secondDerivativeRejected : ¬ secondDerivativeArena.Law rejected :=
  fun h => h (X := 0) (Z := 0) zeroHermitian zeroHermitian 0

def secondDerivativeFamily : Registration secondDerivativeArena (type_of% @hermitian_sextic_second_derivative) where
  actual := eqActual
  bridge := Iff.rfl
  variation := ⟨@hermitian_sextic_second_derivative, rejected, secondDerivativeRejected⟩
  sensitivity := sensitivity secondDerivativeArena.Law eqActual rejected secondDerivativeRejected
  dependence := eqDependence

def secondDerivative : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitian_sextic_second_derivative) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.hermitian_sextic_second_derivative.__information_unit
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace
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

private abbrev quarticTangentArena : Arena where
  signature := sig
  Law R := ∀ {X Z : Matrix4} (_hX : X.IsHermitian) (_hZ : Z.IsHermitian),
    R.readout () () ((X ^ 4).trace.re - 4 * (X ^ 3 * Z).trace.re)
      ((X - Z) ^ 4).trace.re

private theorem quarticTangentRejected : ¬ quarticTangentArena.Law rejected :=
  fun h => h (X := 0) (Z := 0) zeroHermitian zeroHermitian

def quarticTangentFamily : Registration quarticTangentArena (type_of% @hermitian_quartic_tangent) where
  actual := leActual
  bridge := Iff.rfl
  variation := ⟨@hermitian_quartic_tangent, rejected, quarticTangentRejected⟩
  sensitivity := sensitivity quarticTangentArena.Law leActual rejected quarticTangentRejected
  dependence := leDependence

def quarticTangent : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitian_quartic_tangent) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.hermitian_quartic_tangent.__information_unit
  realizationName := ``quarticTangentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quarticTangentArena⟩
  objectArena := .source ⟨quarticTangentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarticTangentArena ⟨quarticTangentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace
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

private abbrev sexticTangentArena : Arena where
  signature := sig
  Law R := ∀ {X Z : Matrix4} (_hX : X.IsHermitian) (_hZ : Z.IsHermitian),
    R.readout () () ((X ^ 6).trace.re - 6 * (X ^ 5 * Z).trace.re)
      ((X - Z) ^ 6).trace.re

private theorem sexticTangentRejected : ¬ sexticTangentArena.Law rejected :=
  fun h => h (X := 0) (Z := 0) zeroHermitian zeroHermitian

def sexticTangentFamily : Registration sexticTangentArena (type_of% @hermitian_sextic_tangent) where
  actual := leActual
  bridge := Iff.rfl
  variation := ⟨@hermitian_sextic_tangent, rejected, sexticTangentRejected⟩
  sensitivity := sensitivity sexticTangentArena.Law leActual rejected sexticTangentRejected
  dependence := leDependence

def sexticTangent : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hermitian_sextic_tangent) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.hermitian_sextic_tangent.__information_unit
  realizationName := ``sexticTangentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sexticTangentArena⟩
  objectArena := .source ⟨sexticTangentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sexticTangentArena ⟨sexticTangentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace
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
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenTrace
