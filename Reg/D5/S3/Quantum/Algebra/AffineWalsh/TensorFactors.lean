import D5.S3.Quantum.Algebra.AffineWalsh.TensorFactors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Observe the actual outer Kronecker product on the represented tensor image. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.TensorFactors

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Matrix
open scoped TensorProduct Kronecker

set_option autoImplicit false

noncomputable section
universe u_1

private abbrev Params := Σ K : Type u_1, Field K
private abbrev Axis := Fin 4

private abbrev matrixSignature : Signature :=
  signature Params.{u_1} (fun p => Matrix Axis Axis p.1)
    (fun p => Matrix (Axis × Axis) (Axis × Axis) p.1 → Matrix Cell Cell p.1)

private def actual : Realization matrixSignature.{u_1} :=
  realize _ (fun _ p M N => letI : Field p.1 := p.2; M ⊗ₖ N) (fun e => nomatch e)

private def erased : Realization matrixSignature.{u_1} :=
  realize _ (fun _ p _ _ => letI : Field p.1 := p.2; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := matrixSignature.{u_1}
  Law O := ∀ (K : Type u_1) [F : Field K] [CharZero K]
    (x y z : axisAffineAlgebra K),
    (affineTensorAlgebraEquiv K (x ⊗ₜ[K] (y ⊗ₜ[K] z)) : Matrix Cell Cell K) =
      O.readout () ⟨K, F⟩ (x : Matrix Axis Axis K)
        ((y : Matrix Axis Axis K) ⊗ₖ (z : Matrix Axis Axis K))

private theorem probeCharZero : CharZero (ULift.{u_1} ℚ) :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h : (_ : ℚ) = _)⟩

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro h
  let K := ULift.{u_1} ℚ
  let : CharZero K := probeCharZero
  have impossible := h K 1 1 1
  change (affineTensorAlgebraEquiv K
    (1 ⊗ₜ[K] (1 ⊗ₜ[K] 1)) : Matrix Cell Cell K) = 0 at impossible
  simp only [affineTensorAlgebraEquiv_tmul, Subalgebra.coe_one, one_kronecker_one] at impossible
  exact one_ne_zero impossible

private theorem actual_dependence : ObservationalDependence matrixSignature.{u_1} actual := by
  intro _
  let K := ULift.{u_1} ℚ
  refine ⟨⟨K, inferInstance⟩, 0, 1, ?_⟩
  intro h
  have eq := congrFun h (1 : Matrix (Axis × Axis) (Axis × Axis) K)
  change (0 : Matrix Axis Axis K) ⊗ₖ (1 : Matrix (Axis × Axis) (Axis × Axis) K) =
    (1 : Matrix Axis Axis K) ⊗ₖ (1 : Matrix (Axis × Axis) (Axis × Axis) K) at eq
  rw [zero_kronecker, one_kronecker_one] at eq
  exact zero_ne_one eq

def family : Registration arena.{u_1} (type_of% @affineTensorAlgebraEquiv_tmul.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affineTensorAlgebraEquiv_tmul.{u_1}, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineTensorAlgebraEquiv_tmul.{u_1}) (Realization matrixSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affineTensorAlgebraEquiv_tmul.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TensorFactors.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TensorFactors
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.TensorFactors
