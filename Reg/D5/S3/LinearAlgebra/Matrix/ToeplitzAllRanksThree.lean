import D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of ordered products and minimum Toeplitz lengths. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree

open LeanInformationAudit
open _root_.ToeplitzAllRanksThree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Matrix.Toeplitz.FactorizationRefutation (IsOrdinaryToeplitz)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.Matrix

noncomputable section

private abbrev listSignature := signature Unit (fun _ => Fin 3 → Mat3) (fun _ => Mat3)

private abbrev numberSignature := signature Unit (fun _ => Mat3) (fun _ => ℕ)

private theorem count_one : toeplitzNumber (1 : Mat3) = 1 := by
  apply Nat.le_antisymm
  · apply (toeplitzNumber_spec 1).2 1
    refine ⟨by decide, fun _ => 1, ?_, ?_⟩
    · intro _ i j hi hj
      have hij : i = j ↔ i.val + 1 = j.val + 1 := by
        simp [Fin.ext_iff]
      simp [Matrix.one_apply, hij, Fin.ext_iff]
    · simp [List.ofFn_succ]
  · exact (toeplitzNumber_spec 1).1.1


namespace Invertible

abbrev readoutSignature : Signature :=
  listSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ F => (List.ofFn F).prod) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ A : Mat3, IsUnit A → ∃ F : Fin 3 → Mat3,
    (∀ i, IsOrdinaryToeplitz (F i)) ∧ (∀ i, IsUnit (F i)) ∧ A = O.readout () () F

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨F, _, _, impossible⟩ := law 1 (isUnit_one)
  change (1 : Mat3) = 0 at impossible
  exact one_ne_zero impossible

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨(), fun _ => (0 : Mat3), fun _ => (1 : Mat3), ?_⟩
  simp [actual, realize, List.ofFn_succ]

def evidence : Registration arena (type_of% @_root_.ToeplitzAllRanksThree.invertible_three) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.ToeplitzAllRanksThree.invertible_three, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.ToeplitzAllRanksThree.invertible_three) (Realization readoutSignature) Unit Unit where
  unitName := `ToeplitzAllRanksThree.invertible_three.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree.Invertible.evidence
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
    owner := `D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree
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

end Invertible

namespace Minimum

abbrev readoutSignature : Signature :=
  numberSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ A => toeplitzNumber A) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ A : Mat3, HasToeplitzDecomposition A (O.readout () () A) ∧
      ∀ k, HasToeplitzDecomposition A k → toeplitzNumber A ≤ k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  exact (Nat.lt_irrefl 0) (law 1).1.1

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨(), Matrix.diagonal ![1, 2, 3], 1, ?_⟩
  change toeplitzNumber (Matrix.diagonal ![1, 2, 3]) ≠ toeplitzNumber 1
  rw [invertible_witness.2, count_one]
  decide

def evidence : Registration arena (type_of% @_root_.ToeplitzAllRanksThree.toeplitzNumber_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.ToeplitzAllRanksThree.toeplitzNumber_spec, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.ToeplitzAllRanksThree.toeplitzNumber_spec) (Realization readoutSignature) Unit Unit where
  unitName := `ToeplitzAllRanksThree.toeplitzNumber_spec.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree.Minimum.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ A => toeplitzNumber A) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Minimum

namespace InvertibleWitness

abbrev readoutSignature : Signature :=
  numberSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ A => toeplitzNumber A) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := IsUnit (Matrix.diagonal (![1, 2, 3] : Fin 3 → ℂ)) ∧
    O.readout () () (Matrix.diagonal ![1, 2, 3]) = 3

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have impossible := law.2
  change 0 = 3 at impossible
  cases impossible

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨(), Matrix.diagonal ![1, 2, 3], 1, ?_⟩
  change toeplitzNumber (Matrix.diagonal ![1, 2, 3]) ≠ toeplitzNumber 1
  rw [invertible_witness.2, count_one]
  decide

def evidence : Registration arena (type_of% @_root_.ToeplitzAllRanksThree.invertible_witness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.ToeplitzAllRanksThree.invertible_witness, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.ToeplitzAllRanksThree.invertible_witness) (Realization readoutSignature) Unit Unit where
  unitName := `ToeplitzAllRanksThree.invertible_witness.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree.InvertibleWitness.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ A => toeplitzNumber A) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InvertibleWitness

namespace SingularWitness

abbrev readoutSignature : Signature :=
  numberSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ A => toeplitzNumber A) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := (Matrix.diagonal (![0, 1, 2] : Fin 3 → ℂ)).rank = 2 ∧
    ¬ IsUnit (Matrix.diagonal (![0, 1, 2] : Fin 3 → ℂ)) ∧
    O.readout () () (Matrix.diagonal ![0, 1, 2]) = 3

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have impossible := law.2.2
  change 0 = 3 at impossible
  cases impossible

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨(), Matrix.diagonal ![1, 2, 3], 1, ?_⟩
  change toeplitzNumber (Matrix.diagonal ![1, 2, 3]) ≠ toeplitzNumber 1
  rw [invertible_witness.2, count_one]
  decide

def evidence : Registration arena (type_of% @_root_.ToeplitzAllRanksThree.rank_two_witness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.ToeplitzAllRanksThree.rank_two_witness, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.ToeplitzAllRanksThree.rank_two_witness) (Realization readoutSignature) Unit Unit where
  unitName := `ToeplitzAllRanksThree.rank_two_witness.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree.SingularWitness.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ A => toeplitzNumber A) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SingularWitness

namespace Sharp

abbrev readoutSignature : Signature :=
  numberSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ A => toeplitzNumber A) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := IsGreatest (Set.range (O.readout () ())) 3 ∧
    IsGreatest (toeplitzNumber '' {A : Mat3 | IsUnit A}) 3 ∧
    IsGreatest (toeplitzNumber '' {A : Mat3 | ¬ IsUnit A}) 3

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨A, impossible⟩ := law.1.1
  change 0 = 3 at impossible
  cases impossible

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨(), Matrix.diagonal ![1, 2, 3], 1, ?_⟩
  change toeplitzNumber (Matrix.diagonal ![1, 2, 3]) ≠ toeplitzNumber 1
  rw [invertible_witness.2, count_one]
  decide

def evidence : Registration arena (type_of% @_root_.ToeplitzAllRanksThree.sharp_factor_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.ToeplitzAllRanksThree.sharp_factor_count, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.ToeplitzAllRanksThree.sharp_factor_count) (Realization readoutSignature) Unit Unit where
  unitName := `ToeplitzAllRanksThree.sharp_factor_count.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree.Sharp.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ A => toeplitzNumber A) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sharp

end
end Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzAllRanksThree
