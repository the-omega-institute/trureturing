import D5.S3.LinearAlgebra.Matrix.ToeplitzInvertibleThree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound ordered product observations for invertible Toeplitz factorizations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzInvertibleThree

open LeanInformationAudit
open _root_.ToeplitzInvertibleThree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Matrix.Toeplitz.FactorizationRefutation (IsOrdinaryToeplitz)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.Matrix

noncomputable section

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

private abbrev listSignature := signature Unit (fun _ => Fin 3 → Mat3) (fun _ => Mat3)


namespace Product

abbrev readoutSignature : Signature :=
  signature (Σ _ : Mat3, Mat3) (fun _ => Mat3) (fun _ => Mat3)

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p H => p.1 * p.2 * H) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ A : Mat3, IsUnit A → ∃ L T H : Mat3,
    IsOrdinaryToeplitz L ∧ IsOrdinaryToeplitz T ∧ IsOrdinaryToeplitz H ∧
      IsUnit L ∧ IsUnit T ∧ IsUnit H ∧ A = O.readout () ⟨L, T⟩ H

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨L, T, H, _, _, _, _, _, _, impossible⟩ := law 1 isUnit_one
  change (1 : Mat3) = 0 at impossible
  exact one_ne_zero impossible

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  simp [actual, realize]

def evidence : Registration arena (type_of% @_root_.ToeplitzInvertibleThree.exists_invertible_toeplitz_factorization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.ToeplitzInvertibleThree.exists_invertible_toeplitz_factorization, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.ToeplitzInvertibleThree.exists_invertible_toeplitz_factorization) (Realization readoutSignature) Unit Unit where
  unitName := `ToeplitzInvertibleThree.exists_invertible_toeplitz_factorization.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzInvertibleThree.Product.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p H => p.1 * p.2 * H) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.ToeplitzInvertibleThree
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Product

namespace Ordered

abbrev readoutSignature : Signature :=
  listSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ F => (List.ofFn F).prod) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ A : Mat3, A.rank = 3 → ∃ F : Fin 3 → Mat3,
    (∀ i, IsOrdinaryToeplitz (F i)) ∧ (∀ i, IsUnit (F i)) ∧ A = O.readout () () F

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨F, _, _, impossible⟩ := law 1 (by simp [Matrix.rank_one])
  change (1 : Mat3) = 0 at impossible
  exact one_ne_zero impossible

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨(), fun _ => (0 : Mat3), fun _ => (1 : Mat3), ?_⟩
  simp [actual, realize, List.ofFn_succ]

def evidence : Registration arena (type_of% @_root_.ToeplitzInvertibleThree.exists_ordered_toeplitz_product) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.ToeplitzInvertibleThree.exists_ordered_toeplitz_product, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.ToeplitzInvertibleThree.exists_ordered_toeplitz_product) (Realization readoutSignature) Unit Unit where
  unitName := `ToeplitzInvertibleThree.exists_ordered_toeplitz_product.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzInvertibleThree.Ordered.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ F => (List.ofFn F).prod) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.ToeplitzInvertibleThree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ordered

end
end Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzInvertibleThree
