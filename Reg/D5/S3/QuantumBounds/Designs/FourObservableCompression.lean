import D5.S3.QuantumBounds.Designs.FourObservableCompression
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuantumBounds.Designs.FourObservableCompression

namespace Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression

noncomputable section

universe u

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set ℝ) (fun _ => Set ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ X Y => X = Y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (a b : ℝ)
    (_leading : 4 ≤ Module.finrank ℝ E → LeadingPlanes T a b),
    R.readout () () (Set.range (fun Q : Frame E => (compression T Q).det))
      (if Module.finrank ℝ E < 4 then ∅
        else if Module.finrank ℝ E = 4 then {a ^ 2 * b ^ 2}
        else Set.Icc 0 (a ^ 2 * b ^ 2))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  let E := EuclideanSpace ℝ (ULift.{u} (Fin 0))
  have hd : Module.finrank ℝ E = 0 := by
    simp [E, finrank_euclideanSpace]
  exact h (E := E) 0 0 0 (fun hdim => by omega)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), ∅, Set.univ, ?_⟩
  intro h
  have heq : (Set.univ : Set ℝ) = ∅ :=
    Eq.mp (congrFun h ∅) (rfl : (∅ : Set ℝ) = ∅)
  have hmem : (0 : ℝ) ∈ (Set.univ : Set ℝ) := Set.mem_univ _
  rw [heq] at hmem
  exact hmem

def source : Registration arena.{u} (type_of% @sharp_compression_range.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_compression_range.{u}, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law
    actual rejected rejected_fails
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_compression_range.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuantumBounds.Designs.FourObservableCompression.sharp_compression_range.audit
  realizationName := `Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X Y => X = Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.FourObservableCompression
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit


section CanonicalAction

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical.SkewBlock
open Matrix

private abbrev Speeds := Σ _ : ℝ, ℝ

private abbrev canonicalSignature :=
  Reg.Support.SingleDependentReadout.signature Speeds (fun _ => Coordinates)
    (fun _ => Coordinates)

private def canonicalReadout (_ : Unit) (p : Speeds) (x : Coordinates) : Coordinates :=
  (skewCanonical p.1 p.2).toEuclideanLin x

private def canonicalActual : Realization canonicalSignature :=
  realize canonicalSignature canonicalReadout (fun e => nomatch e)

private def canonicalRejected : Realization canonicalSignature :=
  realize canonicalSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem canonical_dependence : ObservationalDependence canonicalSignature canonicalActual := by
  intro i
  let basis := EuclideanSpace.basisFun Four ℝ
  refine ⟨⟨1, 0⟩, basis (Sum.inl 0), 0, ?_⟩
  change (skewCanonical 1 0).toEuclideanLin (basis (Sum.inl 0)) ≠
    (skewCanonical 1 0).toEuclideanLin 0
  rw [canonical_action_left 1 0 0, map_zero]
  simp

private abbrev leftActionArena : Arena where
  signature := canonicalSignature
  Law R := ∀ (a b : ℝ) (j : Fin 2),
    R.readout () ⟨a, b⟩ (EuclideanSpace.basisFun Four ℝ (Sum.inl j)) =
      ((![a, b] j)) • EuclideanSpace.basisFun Four ℝ (Sum.inr j)

private theorem left_action_rejected : ¬ leftActionArena.Law canonicalRejected := by
  intro law
  let basis := EuclideanSpace.basisFun Four ℝ
  have h := law 1 0 0
  change (0 : Coordinates) = ((![(1 : ℝ), 0] 0)) • basis (Sum.inr 0) at h
  have hentry := congrArg (fun x : Coordinates => x (Sum.inr 0)) h
  simp [basis, EuclideanSpace.basisFun_apply] at hentry

def leftActionSource : Registration leftActionArena (type_of% @canonical_action_left) where
  actual := canonicalActual
  bridge := Iff.rfl
  variation := ⟨@canonical_action_left, canonicalRejected, left_action_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity leftActionArena.Law
    canonicalActual canonicalRejected left_action_rejected
  dependence := canonical_dependence

def leftActionAudit : Contract.Registration.{
    _, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_action_left) (Realization canonicalSignature) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression.leftActionUnit
  realizationName := `Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression.leftActionSource
  realizationSource := none
  generated := false
  arena := .source ⟨leftActionArena⟩
  objectArena := .source ⟨leftActionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leftActionArena ⟨leftActionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize canonicalSignature canonicalReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.FourObservableCompression
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rightActionArena : Arena where
  signature := canonicalSignature
  Law R := ∀ (a b : ℝ) (j : Fin 2),
    R.readout () ⟨a, b⟩ (EuclideanSpace.basisFun Four ℝ (Sum.inr j)) =
      (-(![a, b] j)) • EuclideanSpace.basisFun Four ℝ (Sum.inl j)

private theorem right_action_rejected : ¬ rightActionArena.Law canonicalRejected := by
  intro law
  let basis := EuclideanSpace.basisFun Four ℝ
  have h := law 1 0 0
  change (0 : Coordinates) = (-(![(1 : ℝ), 0] 0)) • basis (Sum.inl 0) at h
  have hentry := congrArg (fun x : Coordinates => x (Sum.inl 0)) h
  simp [basis, EuclideanSpace.basisFun_apply] at hentry

def rightActionSource : Registration rightActionArena (type_of% @canonical_action_right) where
  actual := canonicalActual
  bridge := Iff.rfl
  variation := ⟨@canonical_action_right, canonicalRejected, right_action_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity rightActionArena.Law
    canonicalActual canonicalRejected right_action_rejected
  dependence := canonical_dependence

def rightActionAudit : Contract.Registration.{
    _, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_action_right) (Realization canonicalSignature) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression.rightActionUnit
  realizationName := `Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression.rightActionSource
  realizationSource := none
  generated := false
  arena := .source ⟨rightActionArena⟩
  objectArena := .source ⟨rightActionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rightActionArena ⟨rightActionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize canonicalSignature canonicalReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.FourObservableCompression
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CanonicalAction

end

end Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression
