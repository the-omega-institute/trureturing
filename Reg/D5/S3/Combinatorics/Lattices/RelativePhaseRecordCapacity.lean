import D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

/-! Each law observes the cardinality of the actual finite record set in its
original scope. The intervention changes the cardinality observation on the
whole family, and the actual observation distinguishes realized record sets. -/

namespace Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity

open _root_.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset (ℕ × ℕ)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ s => s.card) (fun e => nomatch e)

private def constantReadout (value : ℕ) : Realization signature :=
  realize signature (fun _ _ _ => value) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), records 0 0 0, records 1 0 0, ?_⟩
  change (records 0 0 0).card ≠ (records 1 0 0).card
  rw [record_count, record_count]
  decide

def countArena : Arena where
  signature := signature
  Law R := ∀ a b c : ℕ,
    R.readout () () (records a b c) = 1 + a + b + c + a * b + a * c + b * c

private theorem count_rejected : ¬ countArena.Law (constantReadout 0) := by
  intro h
  have hzero := h 0 0 0
  norm_num [constantReadout, realize] at hzero

def countFamily : Registration countArena (type_of% @record_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨record_count, constantReadout 0, count_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    countArena.Law actual (constantReadout 0) count_rejected
  dependence := dependence

def countAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@record_count) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.countAuditUnit
  realizationName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundArena : Arena where
  signature := signature
  Law R := ∀ a b c : ℕ,
    R.readout () () (records a b c) ≤ 1 + (a + b + c) + (a + b + c) ^ 2 / 3

private theorem bound_rejected : ¬ boundArena.Law (constantReadout 2) := by
  intro h
  have hzero := h 0 0 0
  norm_num [constantReadout, realize] at hzero

def boundFamily : Registration boundArena (type_of% @balanced_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨balanced_bound, constantReadout 2, bound_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    boundArena.Law actual (constantReadout 2) bound_rejected
  dependence := dependence

def boundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@balanced_bound) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.boundAuditUnit
  realizationName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def residueZeroArena : Arena where
  signature := signature
  Law R := ∀ k : ℕ,
    R.readout () () (records k k k) = 1 + 3 * k + (3 * k) ^ 2 / 3

private theorem residueZero_rejected : ¬ residueZeroArena.Law (constantReadout 0) := by
  intro h
  have hzero := h 0
  norm_num [constantReadout, realize] at hzero

def residueZeroFamily : Registration residueZeroArena (type_of% @attain_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨attain_zero, constantReadout 0, residueZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    residueZeroArena.Law actual (constantReadout 0) residueZero_rejected
  dependence := dependence

def residueZeroAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@attain_zero) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.residueZeroAuditUnit
  realizationName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.residueZeroFamily
  realizationSource := none
  generated := false
  arena := .source ⟨residueZeroArena⟩
  objectArena := .source ⟨residueZeroArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source residueZeroArena ⟨residueZeroFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def residueOneArena : Arena where
  signature := signature
  Law R := ∀ k : ℕ,
    R.readout () () (records k k (k + 1)) = 1 + (3 * k + 1) + (3 * k + 1) ^ 2 / 3

private theorem residueOne_rejected : ¬ residueOneArena.Law (constantReadout 0) := by
  intro h
  have hzero := h 0
  norm_num [constantReadout, realize] at hzero

def residueOneFamily : Registration residueOneArena (type_of% @attain_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨attain_one, constantReadout 0, residueOne_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    residueOneArena.Law actual (constantReadout 0) residueOne_rejected
  dependence := dependence

def residueOneAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@attain_one) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.residueOneAuditUnit
  realizationName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.residueOneFamily
  realizationSource := none
  generated := false
  arena := .source ⟨residueOneArena⟩
  objectArena := .source ⟨residueOneArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source residueOneArena ⟨residueOneFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def residueTwoArena : Arena where
  signature := signature
  Law R := ∀ k : ℕ,
    R.readout () () (records k (k + 1) (k + 1)) = 1 + (3 * k + 2) + (3 * k + 2) ^ 2 / 3

private theorem residueTwo_rejected : ¬ residueTwoArena.Law (constantReadout 0) := by
  intro h
  have hzero := h 0
  norm_num [constantReadout, realize] at hzero

def residueTwoFamily : Registration residueTwoArena (type_of% @attain_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨attain_two, constantReadout 0, residueTwo_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    residueTwoArena.Law actual (constantReadout 0) residueTwo_rejected
  dependence := dependence

def residueTwoAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@attain_two) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.residueTwoAuditUnit
  realizationName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.residueTwoFamily
  realizationSource := none
  generated := false
  arena := .source ⟨residueTwoArena⟩
  objectArena := .source ⟨residueTwoArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source residueTwoArena ⟨residueTwoFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def existenceArena : Arena where
  signature := signature
  Law R := ∀ m : ℕ, ∃ a b c : ℕ, a + b + c = m ∧
    R.readout () () (records a b c) = 1 + m + m ^ 2 / 3

private theorem existence_rejected : ¬ existenceArena.Law (constantReadout 0) := by
  intro h
  obtain ⟨a, b, c, _, hzero⟩ := h 0
  norm_num [constantReadout, realize] at hzero

def existenceFamily : Registration existenceArena (type_of% @exists_attain) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_attain, constantReadout 0, existence_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    existenceArena.Law actual (constantReadout 0) existence_rejected
  dependence := dependence

def existenceAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@exists_attain) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.existenceAuditUnit
  realizationName := `Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity.existenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨existenceArena⟩
  objectArena := .source ⟨existenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source existenceArena ⟨existenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Lattices.RelativePhaseRecordCapacity
