import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinTransferCertificates

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinTransferCertificates

open _root_.D5.S3.ConceptDynamics.InformationEscape
open scoped BigOperators

namespace ColumnAction

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinTransferCertificates

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations (Column)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers (C)

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ h : ℕ, Fin (3 ^ (h + 1)) → ℤ)
    (fun hv => Fin (3 ^ (hv.1 + 1))) (fun _ => ℤ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ hv j => hv.2 j)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (h : ℕ) (p : Column h) (v : Fin (3 ^ (h + 1)) → ℤ),
    (∑ j ∈ columnSuccessors h (code (h + 1) p), R.readout () ⟨h, v⟩ j) =
      (C h).mulVec (fun q => v (code (h + 1) q)) p

abbrev sourceScope := type_of% (@column_action)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := h 0 (fun _ => 0) (fun _ => 1)
  change (∑ _j ∈ columnSuccessors 0 (code 1 (fun _ => 0)), (0 : ℤ)) =
    (C 0).mulVec (fun _ => 1) (fun _ => 0) at eq
  simp only [Finset.sum_const_zero] at eq
  have nonzero : (C 0).mulVec (fun _ => 1) (fun _ => 0) ≠ 0 := by decide +kernel
  exact nonzero eq.symm

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨0, fun j => (j.val : ℤ)⟩, 0, 1, ?_⟩
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@column_action), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@column_action) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinTransferCertificates.column_action.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinTransferCertificates.ColumnAction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ hv j => hv.2 j)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinTransferCertificates
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ColumnAction

namespace WordAction

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinTransferCertificates

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers (Word wordTransfer)

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : Bool, Σ k : ℕ, Fin (3 ^ (k + 1)) → ℤ)
    (fun dkv => Fin (3 ^ (dkv.2.1 + 1))) (fun _ => ℤ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ dkv j => dkv.2.2 j)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (d : Bool) (k : ℕ) (p : Word k) (v : Fin (3 ^ (k + 1)) → ℤ),
    (∑ j ∈ wordSuccessors d k (code (k + 1) p.val), R.readout () ⟨d, k, v⟩ j) =
      (wordTransfer d k).mulVec (fun q => v (code (k + 1) q.val)) p

abbrev sourceScope := type_of% (@word_action)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  let p : Word 0 := ⟨fun _ => 0, by decide +kernel⟩
  have eq := h false 0 p (fun _ => 1)
  change (∑ _j ∈ wordSuccessors false 0 (code 1 p.val), (0 : ℤ)) =
    (wordTransfer false 0).mulVec (fun _ => 1) p at eq
  simp only [Finset.sum_const_zero] at eq
  have nonzero : (wordTransfer false 0).mulVec (fun _ => 1) p ≠ 0 := by decide +kernel
  exact nonzero eq.symm

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨false, 0, fun j => (j.val : ℤ)⟩, 0, 1, ?_⟩
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@word_action), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@word_action) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinTransferCertificates.word_action.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinTransferCertificates.WordAction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ dkv j => dkv.2.2 j)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinTransferCertificates
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordAction

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinTransferCertificates
