import D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.SKSixState

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Rewriting.TypedSK (Ty Term HasType Derives)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance (Evidence Failure)
open _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance (accept accepted_iff_type)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

abbrev Decoder : Signature := ⟨Unit, fun _ => Tape, Unit, inferInstance, inferInstance,
  fun _ _ => Option (Except Failure Unit), Empty, inferInstance⟩

def actual : Realization Decoder :=
  realize Decoder (fun _ _ => observation) (fun e _ => e.elim)

private def erased : Realization Decoder :=
  ⟨fun _ _ _ => none, fun e _ => e.elim⟩

private abbrev atom : Ty := .atom 0

private theorem typedVar : HasType [atom] (.var 0) atom := .var rfl

private theorem aSubmission : ∃ e : Evidence, accept [atom] (.var 0) atom e = .ok () :=
  (accepted_iff_type _ _ _).mpr typedVar

private theorem depends : ObservationalDependence Decoder actual := by
  intro role
  cases role
  obtain ⟨e, good⟩ := aSubmission
  obtain ⟨_, accepted, _, _, readAccepted⟩ := run_witness ⟨[atom], .var 0, atom, e⟩
  obtain ⟨_, failed, _, _, readFailed⟩ := run_witness ⟨[atom], .var 0, atom, ⟨0, 0, .var 0⟩⟩
  have zero : accept [atom] (.var 0) atom ⟨0, 0, .var 0⟩ = .error (.checkRun .fuel) := rfl
  refine ⟨(), accepted, failed, ?_⟩
  intro same
  change observation accepted = observation failed at same
  rw [readAccepted, readFailed, good, zero] at same
  cases same

namespace First

abbrev arena : Arena where
  signature := Decoder
  Law R := FirstRunLaw (R.readout () ())

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let request : Request := ⟨[atom], .var 0, atom, ⟨0, 0, .var 0⟩⟩
  obtain ⟨n, tape, halt, _, read⟩ := run_witness request
  have hasResult : ∃ n, (run table n (initial request)).isSome = true :=
    ⟨n, by rw [halt]; rfl⟩
  obtain ⟨_, _, _, _, impossible⟩ :=
    law (initial request) (requestResult request) hasResult (run_correct request).1
      ⟨n, tape, halt, read⟩
  change none = some (requestResult request) at impossible
  cases impossible


theorem varies : Variation arena actual := ⟨@first_budget_at, erased, erased_fails⟩

theorem sensitive : Sensitivity arena actual := sensitivity arena.Law actual erased erased_fails

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := varies
  sensitivity := sensitive
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@first_budget_at) (Realization Decoder) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence.first_budget_at.audit
  realizationName := `Reg.SKSixState.First.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Decoder (fun _ _ => observation) (fun e _ => e.elim))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end First

namespace Submission

abbrev arena : Arena where
  signature := Decoder
  Law R := SubmissionLaw (R.readout () ())

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨e, yes⟩ := aSubmission
  obtain ⟨_, _, no⟩ := (law ⟨[atom], .var 0, atom, e⟩).mpr yes
  simp [erased] at no


theorem varies : Variation arena actual := ⟨@accepts_request_iff, erased, erased_fails⟩

theorem sensitive : Sensitivity arena actual := sensitivity arena.Law actual erased erased_fails

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := varies
  sensitivity := sensitive
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accepts_request_iff) (Realization Decoder) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence.accepts_request_iff.audit
  realizationName := `Reg.SKSixState.Submission.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Decoder (fun _ _ => observation) (fun e _ => e.elim))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Submission

namespace Typed

abbrev arena : Arena where
  signature := Decoder
  Law R := ∀ (Γ : List Ty) (t : Term) (a : Ty),
    HasSubmission (R.readout () ()) Γ t a ↔ HasType Γ t a

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, _, _, _, no⟩ := (law [atom] (.var 0) atom).mpr typedVar
  simp [erased] at no


theorem varies : Variation arena actual := ⟨@accepts_iff_type, erased, erased_fails⟩

theorem sensitive : Sensitivity arena actual := sensitivity arena.Law actual erased erased_fails

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := varies
  sensitivity := sensitive
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accepts_iff_type) (Realization Decoder) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence.accepts_iff_type.audit
  realizationName := `Reg.SKSixState.Typed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Decoder (fun _ _ => observation) (fun e _ => e.elim))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Typed

namespace Derivation

abbrev arena : Arena where
  signature := Decoder
  Law R := ∀ (Γ : List Ty) (a : Ty), Derives Γ a ↔
    CanSubmit (R.readout () ()) Γ a

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, _, _, _, _, no⟩ := (law [atom] atom).mp (.hyp (by simp))
  simp [erased] at no


theorem varies : Variation arena actual := ⟨@derives_iff_six_state, erased, erased_fails⟩

theorem sensitive : Sensitivity arena actual := sensitivity arena.Law actual erased erased_fails

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := varies
  sensitivity := sensitive
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@derives_iff_six_state) (Realization Decoder) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence.derives_iff_six_state.audit
  realizationName := `Reg.SKSixState.Derivation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Decoder (fun _ _ => observation) (fun e _ => e.elim))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Derivation

end
end Reg.SKSixState
