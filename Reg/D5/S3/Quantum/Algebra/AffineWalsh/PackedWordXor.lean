import D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor.PackedCode

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ f g => (affineCode (wordXor f g)).val) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ f g : Affine, O.readout () f g = (affineCode f).val ^^^ (affineCode g).val

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (constant (0, 0, 0)) (constant (1, 0, 0))
  exact (by decide : (0 : Nat) ≠ 1) bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨constant (0, 0, 0), constant (0, 0, 0), constant (1, 0, 0), ?_⟩
  change (affineCode (wordXor (constant (0, 0, 0)) (constant (0, 0, 0)))).val ≠
    (affineCode (wordXor (constant (0, 0, 0)) (constant (1, 0, 0)))).val
  rw [affineCode_wordXor, affineCode_wordXor]
  decide

def family : Registration arena (type_of% @affineCode_wordXor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affineCode_wordXor, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineCode_wordXor) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor.affineCode_wordXor.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor.PackedCode.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ f g => (affineCode (wordXor f g)).val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor.PackedCode
