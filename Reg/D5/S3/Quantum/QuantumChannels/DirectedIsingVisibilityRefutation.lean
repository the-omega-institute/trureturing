import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.QuantumChannels.DirectedIsingVisibilityRefutation
import Reg.Support.SingleDependentReadout

/-! The detector matrix is tested against its three-setting Pauli decomposition. -/

namespace Reg.D5.S3.Quantum.QuantumChannels.DirectedIsingVisibilityRefutation
open LeanInformationAudit
open Matrix
open scoped Kronecker
open _root_.D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (pauliMatrix)
open _root_.D5.S3.Quantum.QuantumChannels.DirectedIsingVisibilityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev equalitySignature (A : Type) : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => A) (fun _ => A → Prop)

private def equalityActual (A : Type) : Realization (equalitySignature A) :=
  realize (equalitySignature A) (fun _ _ x y => x = y) (fun e => nomatch e)

private def equalityBad (A : Type) : Realization (equalitySignature A) :=
  realize (equalitySignature A) (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem equality_dependence {A : Type} (a b : A) (hab : a ≠ b) :
    ObservationalDependence (equalitySignature A) (equalityActual A) := by
  intro i
  refine ⟨(), a, b, ?_⟩
  intro h
  exact hab ((Eq.mp (congrFun h a) rfl).symm)

namespace ThreeSettings
abbrev signature := equalitySignature Joint
def actual : Realization signature := equalityActual Joint
def rejected : Realization signature := equalityBad Joint
abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () effect ((1/4 : ℂ) •
    (1 + (pauliMatrix .X ⊗ₖ pauliMatrix .X) +
      (5/13 : ℂ) • ((pauliMatrix .X ⊗ₖ pauliMatrix .I) + (pauliMatrix .I ⊗ₖ pauliMatrix .X)) -
      (12/13 : ℂ) • ((pauliMatrix .Y ⊗ₖ pauliMatrix .Z) + (pauliMatrix .Z ⊗ₖ pauliMatrix .Y))))

private theorem rejected_law : ¬ arena.Law rejected := fun h => h

def family : Registration arena (type_of% (@three_settings)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_settings, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := equality_dependence (0 : Joint) 1 zero_ne_one

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_settings) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.QuantumChannels.DirectedIsingVisibilityRefutation.ThreeSettings.unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.DirectedIsingVisibilityRefutation.ThreeSettings.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.DirectedIsingVisibilityRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }
end ThreeSettings

end
end Reg.D5.S3.Quantum.QuantumChannels.DirectedIsingVisibilityRefutation
