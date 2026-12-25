import D5.S3.Quantum.Algebra.AffineWalsh.UniformAffineEntropy
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.UniformAffineEntropy

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev rankSignature : Signature := signature Unit (fun _ => Affine) (fun _ => ℕ)

private def actual : Realization rankSignature :=
  realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e)

private def zeroRank : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def outputEntropy (f : Affine) : ℝ :=
  (∑ y ∈ Finset.univ.image (eval f),
    Real.negMulLog (∑ x : Cell, if eval f x = y then (1 / 64 : ℝ) else 0)) / Real.log 2

private theorem identity_rank : rank identity = 3 := by decide +kernel
private theorem constant_rank : rank (constant (0,0,0)) = 0 := by decide +kernel

private abbrev arena : Arena where
  signature := rankSignature
  Law O := ∀ f : Affine, outputEntropy f = 2 * (O.readout () () f : ℝ)

private theorem zeroRank_fails : ¬ arena.Law zeroRank := by
  intro law
  have h := law identity
  change outputEntropy identity = 2 * ((0 : ℕ) : ℝ) at h
  have actualEntropy : outputEntropy identity = 2 * (rank identity : ℝ) :=
    uniform_affine_output_entropy_bits identity
  rw [identity_rank] at actualEntropy
  rw [h] at actualEntropy
  norm_num at actualEntropy

private theorem actual_dependence : ObservationalDependence rankSignature actual := by
  intro role
  refine ⟨(), identity, constant (0,0,0), ?_⟩
  change rank identity ≠ rank (constant (0,0,0))
  rw [identity_rank, constant_rank]
  decide

def family : Registration arena (type_of% uniform_affine_output_entropy_bits) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨uniform_affine_output_entropy_bits, zeroRank, zeroRank_fails⟩
  sensitivity := sensitivity arena.Law actual zeroRank zeroRank_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    uniform_affine_output_entropy_bits (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.uniform_affine_output_entropy_bits.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.UniformAffineEntropy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.UniformAffineEntropy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

#print axioms audit

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.UniformAffineEntropy
