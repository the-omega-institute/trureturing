import D5.S3.Quantum.Algebra.AffineWalsh.AffineChoiSupport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Read the output partial trace of a channel's actual Choi matrix. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChoiSupport

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false
set_option maxRecDepth 1024

noncomputable section

private def position : Cell × Cell := ((0,0,0), (0,0,0))
private def identityKraus (j : Cell × Cell) : Matrix Cell Cell ℂ :=
  if j = position then 1 else 0
private def identityMap : MatrixMap Cell Cell ℂ :=
  MatrixMap.of_kraus identityKraus identityKraus

private theorem supported_one : (1 : Matrix Cell Cell ℂ) ∈
    LinearMap.range (affineCoefficients ℂ) := by
  let params : Cell × Cell := (identity.scale, identity.shift)
  refine ⟨Pi.single params 1, ?_⟩
  change Fintype.linearCombination ℂ
    (fun p : Cell × Cell => (Algebra.ofId ℚ ℂ).mapMatrix (forwardAffine p.1 p.2))
    (Pi.single params 1) = 1
  rw [Fintype.linearCombination_apply_single, one_smul]
  change (Algebra.ofId ℚ ℂ).mapMatrix (forwardAffine identity.scale identity.shift) = 1
  rw [forwardAffine_identity, map_one]

private theorem actual_identity : identityMap.choi_matrix.PosSemidef ∧
    outputMarginal identityMap.choi_matrix = 1 ∧
    identityMap.choi_matrix.mulVecLin.range ≤ affineChoiSpace := (affine_kraus_iff_choi identityMap).mp <| by
  refine ⟨identityKraus, rfl, ?_, ?_⟩
  · intro j
    by_cases h : j = position
    · simpa [identityKraus, h] using supported_one
    · simp [identityKraus, h]
  · rw [Finset.sum_eq_single position]
    · simp [identityKraus]
    · intro j _ h
      simp [identityKraus, h]
    · simp

private def zeroMap : MatrixMap Cell Cell ℂ :=
  MatrixMap.of_kraus (fun _ : Unit => 0) (fun _ : Unit => 0)

private theorem zero_marginal : outputMarginal zeroMap.choi_matrix = 0 := by
  unfold zeroMap
  rw [MatrixMap.choi_of_kraus]
  ext i j
  simp [outputMarginal, Matrix.vecMulVec_apply]


private abbrev marginalSignature : Signature :=
  signature Unit (fun _ => MatrixMap Cell Cell ℂ) (fun _ => Matrix Cell Cell ℂ)

private def actual : Realization marginalSignature :=
  realize marginalSignature (fun _ _ N => outputMarginal N.choi_matrix) (fun e => nomatch e)

private def rejected : Realization marginalSignature :=
  realize marginalSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := marginalSignature
  Law O := ∀ N : MatrixMap Cell Cell ℂ,
    (∃ K : (Cell × Cell) → Matrix Cell Cell ℂ, N = MatrixMap.of_kraus K K ∧
      (∀ k, K k ∈ LinearMap.range (affineCoefficients ℂ)) ∧ (∑ k, (K k)ᴴ * K k) = 1) ↔
      N.choi_matrix.PosSemidef ∧ O.readout () () N = 1 ∧
        N.choi_matrix.mulVecLin.range ≤ affineChoiSpace

private theorem rejected_law : ¬ arena.Law rejected := by
  intro bad
  have supported := (affine_kraus_iff_choi identityMap).mpr actual_identity
  exact zero_ne_one ((bad identityMap).mp supported).2.1

private theorem actual_dependence : ObservationalDependence marginalSignature actual := by
  intro role
  refine ⟨(), zeroMap, identityMap, ?_⟩
  change outputMarginal zeroMap.choi_matrix ≠ outputMarginal identityMap.choi_matrix
  rw [zero_marginal, actual_identity.2.1]
  exact zero_ne_one

def family : Registration arena (type_of% @affine_kraus_iff_choi) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_kraus_iff_choi, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_kraus_iff_choi) (Realization marginalSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affine_kraus_iff_choi.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChoiSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize marginalSignature
    (fun _ _ N => outputMarginal N.choi_matrix) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineChoiSupport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChoiSupport
