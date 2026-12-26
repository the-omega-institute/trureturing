import D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The low-half classifications observe the shift at an ordinary input assignment. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Parameters := Σ n : Nat, Term (Fin n)
private abbrev shiftSignature :=
  signature Parameters (fun p => Fin p.1 → Cell) (fun _ => Cell)

private def actual : Realization shiftSignature :=
  realize _ (fun _ p x => shift p.2 x) (fun e => nomatch e)

private def erased : Realization shiftSignature :=
  realize _ (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)

private theorem dependence : ObservationalDependence shiftSignature actual := by
  intro _
  refine ⟨⟨1, .var 0⟩, fun _ => (0, 0, 0), fun _ => (1, 1, 1), ?_⟩
  exact (by decide : ((0, 0, 0) : Cell) ≠ (1, 1, 1))

namespace Composition

private abbrev arena : Arena where
  signature := shiftSignature
  Law O := ∀ {n : Nat} (f : (Fin n → Cell) → Cell),
    (∃ t : Term (Fin n), CompOnly t ∧ ∀ x, O.readout () ⟨n, t⟩ x = f x) ↔
      (∃ b, ∀ x, f x = b) ∨
        ∃ i : Fin n, ∃ a b, ∀ x, f x = addCell (mulCell a (x i)) b

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  obtain ⟨_, _, h⟩ := (bad (n := 0) (fun _ => (1, 1, 1))).mpr
    (.inl ⟨(1, 1, 1), fun _ => rfl⟩)
  exact (by decide : ((0, 0, 0) : Cell) ≠ (1, 1, 1)) (h (fun _ => (0, 0, 0)))

def family : Registration arena (type_of% @comp_only_shift_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@comp_only_shift_iff, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@comp_only_shift_iff) (Realization shiftSignature) Unit Unit where
  unitName := .str ``comp_only_shift_iff "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shiftSignature (fun _ p x => shift p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Composition

namespace WithXor

private abbrev arena : Arena where
  signature := shiftSignature
  Law O := ∀ {n : Nat} (f : (Fin n → Cell) → Cell),
    (∃ t : Term (Fin n), ∀ x, O.readout () ⟨n, t⟩ x = f x) ↔
      ∃ a b, ∀ x, f x = affineSum a b x

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  let a : Fin 0 → Cell := fun _ => (0, 0, 0)
  let b : Cell := (1, 1, 1)
  obtain ⟨_, h⟩ := (bad (affineSum a b)).mpr ⟨a, b, fun _ => rfl⟩
  have eq := h a
  have hu : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
  simp only [affineSum, hu, Finset.fold_empty] at eq
  exact (by decide : ((0, 0, 0) : Cell) ≠ (1, 1, 1)) eq

def family : Registration arena (type_of% @xor_shift_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@xor_shift_iff, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@xor_shift_iff) (Realization shiftSignature) Unit Unit where
  unitName := .str ``xor_shift_iff "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shiftSignature (fun _ p x => shift p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WithXor

namespace Nand

private abbrev termSignature := signature Unit (fun _ => Term (Fin 2)) (fun _ => Cell)

private def actual : Realization termSignature :=
  realize _ (fun _ _ t => shift t ![cellCode.symm 21, cellCode.symm 21]) (fun e => nomatch e)

private def erased : Realization termSignature :=
  realize _ (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := termSignature
  Law O := ∀ t : Term (Fin 2),
    ¬ (cellCode (shift t ![cellCode.symm 0, cellCode.symm 0]) = 21 ∧
      cellCode (shift t ![cellCode.symm 0, cellCode.symm 21]) = 21 ∧
      cellCode (shift t ![cellCode.symm 21, cellCode.symm 0]) = 21 ∧
      cellCode (O.readout () () t) = 0)

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  exact bad (.literal (constant (1, 1, 1))) ⟨rfl, rfl, rfl, rfl⟩

private theorem dependence : ObservationalDependence termSignature actual := by
  intro _
  refine ⟨(), .literal (constant (0, 0, 0)), .literal (constant (1, 1, 1)), ?_⟩
  exact (by decide : ((0, 0, 0) : Cell) ≠ (1, 1, 1))

def family : Registration arena (type_of% no_data_nand) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨no_data_nand, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    no_data_nand (Realization termSignature) Unit Unit where
  unitName := .str ``no_data_nand "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize termSignature
    (fun _ _ t => shift t ![cellCode.symm 21, cellCode.symm 21]) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nand
end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift
