import D5.S0.Rewriting.TypedSKExecutableAcceptance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKExecutableAcceptance

open _root_.D5.S0.Rewriting.TypedSK (Ty Term HasType Derives)
open _root_.D5.S0.Rewriting.TypedSK.Normalization (advance step?)
open _root_.D5.S0.Computability
open _root_.D5.S0.Rewriting
open _root_.D5.S0.Rewriting.TypedSKCodec (Bits encodeInput encodeResult)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance (Evidence Failure ReadError Target readRun)
open _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private def context : List Ty := [.atom 0]

private theorem typed_var : HasType context (.var 0) (.atom 0) := .var rfl

private def emptyEvidence : Evidence := ⟨0, 0, .var 0⟩

private theorem approved_evidence :
    ∃ e, accept context (.var 0) (.atom 0) e = .ok () :=
  (accepted_iff_type context (.var 0) (.atom 0)).mpr typed_var

private theorem insufficient_evidence :
    accept context (.var 0) (.atom 0) emptyEvidence = .error (.checkRun .fuel) := rfl

namespace Halt

private abbrev readoutSignature : Signature :=
  signature (Σ states : Nat, Σ _ : Target states, Bits)
    (fun _ => Nat) (fun _ => Except ReadError (Bool × Bits))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => readRun p.2.1 fuel p.2.2) (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .error .fuel) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {states : Nat} (machine : Target states)
      (input : Bits) (fuel : Nat) (decision : Bool) (tape : Complexity.Tape),
    WordNetwork.run machine.program fuel (machine.initial input) =
      some (.inr (decision, WordNetwork.encodeTape tape)) →
    O.readout () ⟨states, machine, input⟩ fuel = .ok (decision, tape.output)

private theorem checkerHalt :
    ∃ fuel tape, WordNetwork.run checkingTarget.program fuel
      (checkingTarget.initial (encodeInput context (.var 0))) =
        some (.inr (true, WordNetwork.encodeTape tape)) := by
  obtain ⟨_, fuel, tape, _, _, _, halt, _, _⟩ :=
    TypedSKCheckNetwork.checker_network_total (encodeInput context (.var 0))
  rw [TypedSKCodec.checkInput_encodeInput] at halt
  exact ⟨fuel, tape, halt⟩

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨fuel, tape, halt⟩ := checkerHalt
  have impossible := law checkingTarget (encodeInput context (.var 0)) fuel true tape halt
  cases impossible

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨fuel, tape, halt⟩ := checkerHalt
  refine ⟨⟨4008, checkingTarget, encodeInput context (.var 0)⟩, 0, fuel, ?_⟩
  intro same
  have ready := read_halt checkingTarget (encodeInput context (.var 0)) fuel true tape halt
  have zero : readRun checkingTarget 0 (encodeInput context (.var 0)) = .error .fuel := rfl
  dsimp only [actual, realize] at same
  have impossible := zero.symm.trans (same.trans ready)
  cases impossible

def family : Registration arena (type_of% @read_halt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@read_halt, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@read_halt) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKExecutableAcceptance.read_halt.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKExecutableAcceptance.Halt.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p fuel => readRun p.2.1 fuel p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKExecutableAcceptance
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Halt

namespace Checking

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Ty, Term) (fun _ => Nat) (fun _ => Except ReadError (Bool × Bits))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => readRun checkingTarget fuel (encodeInput p.1 p.2)) (fun e => nomatch e)

private def replaced : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .error .fuel) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term) (a : Ty),
    (∃ fuel, O.readout () ⟨Γ, t⟩ fuel = .ok (true, encodeResult (.accepted a))) ↔ HasType Γ t a

private theorem replaced_fails : ¬ arena.Law replaced := by
  intro law
  obtain ⟨fuel, observed⟩ := (law context (.var 0) (.atom 0)).mpr typed_var
  cases observed

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨fuel, ready⟩ := (checker_replay context (.var 0) (.atom 0)).mpr typed_var
  refine ⟨⟨context, .var 0⟩, 0, fuel, ?_⟩
  intro same
  dsimp only [actual, realize] at same
  have zero : readRun checkingTarget 0 (encodeInput context (.var 0)) = .error .fuel := rfl
  have impossible := zero.symm.trans (same.trans ready)
  cases impossible

def family : Registration arena (type_of% @checker_replay) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checker_replay, replaced, replaced_fails⟩
  sensitivity := sensitivity arena.Law actual replaced replaced_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checker_replay) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKExecutableAcceptance.checker_replay.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKExecutableAcceptance.Checking.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p fuel => readRun checkingTarget fuel (encodeInput p.1 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKExecutableAcceptance
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Checking

namespace Sound

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Ty, Σ _ : Term, Ty) (fun _ => Evidence) (fun _ => Except Failure Unit)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p e => accept p.1 p.2.1 p.2.2 e) (fun e => nomatch e)

private def replaced : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .ok ()) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence),
    O.readout () ⟨Γ, t, a⟩ e = .ok () →
      HasType Γ t a ∧ HasType Γ e.normal a ∧ step? e.normal = none ∧
      ∃ (steps : Nat) (checkerTape normalTape : Complexity.Tape),
        advance steps t = some e.normal ∧
        WordNetwork.run TypedSKCheckNetwork.network e.checkingFuel
          (WordNetwork.initial TypedSKCheckNetwork.network (encodeInput Γ t)) =
            some (.inr (true, WordNetwork.encodeTape checkerTape)) ∧
        checkerTape.output = encodeResult (.accepted a) ∧
        WordNetwork.run TypedSKSharedLoop.network e.evaluationFuel
          (TypedSKSharedLoop.load (encodeInput Γ t)) =
            some (.inr (true, WordNetwork.encodeTape normalTape)) ∧
        normalTape.output = encodeInput Γ e.normal ∧
        TypedSKCodec.decodeInput normalTape.output = some (Γ, e.normal)

private theorem replaced_fails : ¬ arena.Law replaced := by
  intro law
  have impossible := (law [] (.var 0) (.atom 0) emptyEvidence rfl).1
  cases impossible with
  | var outOfScope => cases outOfScope

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨e, yes⟩ := approved_evidence
  refine ⟨⟨context, .var 0, .atom 0⟩, emptyEvidence, e, ?_⟩
  intro same
  dsimp only [actual, realize] at same
  have impossible := insufficient_evidence.symm.trans (same.trans yes)
  cases impossible

def family : Registration arena (type_of% @accept_sound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@accept_sound, replaced, replaced_fails⟩
  sensitivity := sensitivity arena.Law actual replaced replaced_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accept_sound) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKExecutableAcceptance.accept_sound.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKExecutableAcceptance.Sound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p e => accept p.1 p.2.1 p.2.2 e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKExecutableAcceptance
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sound

namespace Completeness

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Ty, Σ _ : Term, Ty) (fun _ => Evidence) (fun _ => Except Failure Unit)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p e => accept p.1 p.2.1 p.2.2 e) (fun e => nomatch e)

private def replaced : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .error .checkRejected) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term) (a : Ty),
    (∃ e, O.readout () ⟨Γ, t, a⟩ e = .ok ()) ↔ HasType Γ t a

private theorem replaced_fails : ¬ arena.Law replaced := by
  intro law
  obtain ⟨e, observed⟩ := (law context (.var 0) (.atom 0)).mpr typed_var
  cases observed

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨e, yes⟩ := approved_evidence
  refine ⟨⟨context, .var 0, .atom 0⟩, emptyEvidence, e, ?_⟩
  intro same
  dsimp only [actual, realize] at same
  have impossible := insufficient_evidence.symm.trans (same.trans yes)
  cases impossible

def family : Registration arena (type_of% @accepted_iff_type) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@accepted_iff_type, replaced, replaced_fails⟩
  sensitivity := sensitivity arena.Law actual replaced replaced_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accepted_iff_type) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKExecutableAcceptance.accepted_iff_type.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKExecutableAcceptance.Completeness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p e => accept p.1 p.2.1 p.2.2 e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKExecutableAcceptance
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Completeness

namespace Derivability

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Ty, Σ _ : Ty, Term) (fun _ => Evidence) (fun _ => Except Failure Unit)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p e => accept p.1 p.2.2 p.2.1 e) (fun e => nomatch e)

private def replaced : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .error .checkRejected) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (a : Ty),
    Derives Γ a ↔ ∃ t e, O.readout () ⟨Γ, a, t⟩ e = .ok ()

private theorem replaced_fails : ¬ arena.Law replaced := by
  intro law
  have derive : Derives context (.atom 0) := .hyp (by simp [context])
  obtain ⟨t, e, observed⟩ := (law context (.atom 0)).mp derive
  cases observed

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨e, yes⟩ := approved_evidence
  refine ⟨⟨context, .atom 0, .var 0⟩, emptyEvidence, e, ?_⟩
  intro same
  dsimp only [actual, realize] at same
  have impossible := insufficient_evidence.symm.trans (same.trans yes)
  cases impossible

def family : Registration arena (type_of% @derives_iff_acceptance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@derives_iff_acceptance, replaced, replaced_fails⟩
  sensitivity := sensitivity arena.Law actual replaced replaced_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@derives_iff_acceptance) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKExecutableAcceptance.derives_iff_acceptance.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKExecutableAcceptance.Derivability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p e => accept p.1 p.2.2 p.2.1 e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKExecutableAcceptance
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Derivability

end
end Reg.D5.S0.Rewriting.TypedSKExecutableAcceptance
