import D5.S0.Rewriting.TypedSKExecutableAcceptance
import D5.S0.Rewriting.TypedSKProofAcceptance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Register the generic replay laws using the two concrete SK targets. -/

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKProofAcceptance

open _root_.D5.S0.Rewriting.TypedSK (Ty Term HasType Derives)
open _root_.D5.S0.Rewriting.TypedSK.Normalization (step?)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

open _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance
  (checkingTarget normalizingTarget checker_replay)
open _root_.D5.S0.Rewriting.TypedSKCodec (encodeInput encodeResult)

open _root_.D5.S0.Computability
open _root_.D5.S0.Rewriting

private def word : List Bool :=
  [true, true, false, false, false, false, false, true, true, true, false, true, false, false]

private theorem stackHalt :
    (Complexity.StackMachine.runInput TypedSKSharedLoop.machine 186 word).map
      (fun out => (out.1, out.2 0)) = some (true, word) := by decide +kernel

private theorem concreteWitness : ExecutionContract checkingTarget normalizingTarget := by
  constructor
  · intro Γ t a fuel h
    exact (checker_replay Γ t a).mp ⟨fuel, h⟩
  · intro Γ t a h
    exact (checker_replay Γ t a).mpr h
  · intro Γ t a claimed fuel typed accepted
    obtain ⟨cf, checked⟩ := (checker_replay Γ t a).mpr typed
    let e : Evidence := ⟨cf, fuel, claimed⟩
    have ok := (replay_iff checkingTarget normalizingTarget Γ t a e).mpr ⟨checked, accepted⟩
    obtain ⟨_, _, stop, steps, _, _, path, _⟩ :=
      _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance.accept_sound Γ t a e ok
    exact ⟨steps, path, stop⟩
  · intro Γ t a claimed steps typed path normal
    obtain ⟨e, ok⟩ :=
      (_root_.D5.S0.Rewriting.TypedSKExecutableAcceptance.accepted_iff_type Γ t a).mpr typed
    obtain ⟨_, _, stop, n, _, _, ran, _⟩ :=
      _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance.accept_sound Γ t a e ok
    obtain ⟨_, _, _, _, _, _, _, _, unique, _⟩ := (TypedSKTerminal.terminal_run Γ t).2 a typed
    have same := (unique steps claimed path normal).trans (unique n e.normal ran stop).symm
    rw [same]
    exact ⟨e.evaluationFuel, ((replay_iff checkingTarget normalizingTarget Γ t a e).mp ok).2⟩

private def context : List Ty := [.atom 0]

private def emptyEvidence : Evidence := ⟨0, 0, .var 0⟩

private def submitted : Evidence :=
  ⟨Complexity.StackCompile.budget TypedSKCheckMachine.checker 14
      (TypedSKCheckMachine.stackBudget 14),
    TypedSKSharedLoop.budget word 186, .var 0⟩

private theorem checkerResult :
    ∃ tape : Complexity.Tape, WordNetwork.run TypedSKCheckNetwork.network submitted.checkingFuel
      (WordNetwork.initial TypedSKCheckNetwork.network word) =
        some (.inr (true, WordNetwork.encodeTape tape)) ∧
      tape.output = [true, false, false, false, false] := by
  obtain ⟨_, fuel, tape, _, _, bound, run, code, _⟩ :=
    TypedSKCheckNetwork.checker_network_total word
  have answer : TypedSKCodec.checkInput word = .accepted (.atom 0) := by
    change TypedSKCodec.checkInput (encodeInput context (.var 0)) = _
    rw [TypedSKCodec.checkInput_encodeInput]
    rfl
  rw [answer] at run code
  refine ⟨tape, ?_, code⟩
  rw [TypedSKCheckNetwork.network_run] at run ⊢
  let compiled := Complexity.StackCompile.compile TypedSKCheckMachine.checker
  cases first : Complexity.runInput compiled fuel word with
  | none => rw [first] at run; cases run
  | some out =>
    have kept : Complexity.runInput compiled submitted.checkingFuel word = some out :=
      Complexity.run_mono compiled bound (Complexity.initial compiled word) out first
    rw [kept]
    rw [first] at run
    exact run

private theorem normalizerResult :
    ∃ tape : Complexity.Tape, WordNetwork.run TypedSKSharedLoop.network submitted.evaluationFuel
      (TypedSKSharedLoop.load word) = some (.inr (true, WordNetwork.encodeTape tape)) ∧
      tape.output = word := by
  have result := stackHalt
  cases ran : Complexity.StackMachine.runInput TypedSKSharedLoop.machine 186 word with
  | none => rw [ran] at result; cases result
  | some out =>
    rw [ran] at result
    have same : (out.1, out.2 0) = (true, word) := Option.some.inj result
    obtain ⟨tape, halt, code⟩ := (TypedSKSharedLoop.loop_run submitted.evaluationFuel word).2
      186 out ran (Nat.le_refl _)
    rw [(Prod.mk.inj same).1] at halt
    exact ⟨tape, halt, code.trans (Prod.mk.inj same).2⟩

private theorem submittedOK :
    accept checkingTarget normalizingTarget context (.var 0) (.atom 0) submitted = .ok () := by
  apply (replay_iff checkingTarget normalizingTarget context (.var 0) (.atom 0) submitted).mpr
  constructor
  · obtain ⟨tape, halt, code⟩ := checkerResult
    unfold readRun
    change WordNetwork.run checkingTarget.program submitted.checkingFuel
      (checkingTarget.initial (encodeInput context (.var 0))) =
        some (.inr (true, WordNetwork.encodeTape tape)) at halt
    rw [halt]
    change ((match WordNetwork.decodeTape (WordNetwork.encodeTape tape) with
      | none => Except.error ReadError.unreadableTape
      | some t => Except.ok (true, t.output)) : Except ReadError (Bool × List Bool)) =
        Except.ok (true, [true, false, false, false, false])
    rw [WordNetwork.decode_encode_tape]
    change Except.ok (true, tape.output) = .ok (true, [true, false, false, false, false])
    rw [code]
  · obtain ⟨tape, halt, code⟩ := normalizerResult
    have home : normalizingTarget.initial (encodeInput context (.var 0)) =
        TypedSKSharedLoop.load word :=
      (TypedSKTerminal.terminal_run context (.var 0)).1.symm
    unfold readRun
    rw [home, show normalizingTarget.program = TypedSKSharedLoop.network from rfl, halt]
    change ((match WordNetwork.decodeTape (WordNetwork.encodeTape tape) with
      | none => Except.error ReadError.unreadableTape
      | some t => Except.ok (true, t.output)) : Except ReadError (Bool × List Bool)) =
        Except.ok (true, word)
    rw [WordNetwork.decode_encode_tape]
    change Except.ok (true, tape.output) = .ok (true, word)
    rw [code]

private theorem fixedSample :
    HasType context (.var 0) (.atom 0) ∧ HasType context submitted.normal (.atom 0) ∧
      step? submitted.normal = none := by
  have sound := _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance.accept_sound
    context (.var 0) (.atom 0) submitted submittedOK
  exact ⟨sound.1, sound.2.1, sound.2.2.1⟩

private theorem typedNormal :
    HasType context submitted.normal (.atom 0) ∧ step? submitted.normal = none :=
  (accept_sound concreteWitness context (.var 0) (.atom 0) submitted submittedOK).2

private theorem distinguishEvidence :
    ∃ e, accept checkingTarget normalizingTarget context (.var 0) (.atom 0) emptyEvidence ≠
      accept checkingTarget normalizingTarget context (.var 0) (.atom 0) e := by
  refine ⟨submitted, ?_⟩
  intro same
  have zero : accept checkingTarget normalizingTarget context (.var 0) (.atom 0)
      emptyEvidence = .error (.checkRun .fuel) := rfl
  have impossible := zero.symm.trans (same.trans submittedOK)
  cases impossible

private abbrev Parameters :=
  Σ k : Nat, Σ l : Nat, Σ _ : Target k, Σ _ : Target l, Σ _ : List Ty, Σ _ : Term, Ty

private abbrev readoutSignature : Signature :=
  signature Parameters (fun _ => Evidence) (fun _ => Except Failure Unit)

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 evidence)
    (fun e => nomatch e)

private def approvesAll : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .ok ()) (fun e => nomatch e)

private def rejectsAll : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .error .checkRejected) (fun e => nomatch e)

private theorem actualDepends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨e, differs⟩ := distinguishEvidence
  exact ⟨⟨_, _, checkingTarget, normalizingTarget, context, .var 0, .atom 0⟩,
    emptyEvidence, e, differs⟩

namespace Replay

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k l : Nat} (checker : Target k) (evaluator : Target l)
    (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence),
    O.readout () ⟨k, l, checker, evaluator, Γ, t, a⟩ e = .ok () ↔
      readRun checker e.checkingFuel (encodeInput Γ t) =
        .ok (true, encodeResult (.accepted a)) ∧
      readRun evaluator e.evaluationFuel (encodeInput Γ t) =
        .ok (true, encodeInput Γ e.normal)

private theorem rejectsAllFails : ¬ arena.Law rejectsAll := by
  intro law
  have reads := (replay_iff checkingTarget normalizingTarget context (.var 0) (.atom 0)
    submitted).mp submittedOK
  have impossible :=
    (law checkingTarget normalizingTarget context (.var 0) (.atom 0) submitted).mpr reads
  cases impossible

def family : Registration arena (type_of% @replay_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@replay_iff, rejectsAll, rejectsAllFails⟩
  sensitivity := sensitivity arena.Law actual rejectsAll rejectsAllFails
  dependence := actualDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replay_iff) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofAcceptance.replay_iff.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofAcceptance.Replay.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 evidence)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofAcceptance
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Replay

namespace Sound

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k l : Nat} {checker : Target k} {evaluator : Target l}
    (_valid : ExecutionContract checker evaluator) (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence),
    O.readout () ⟨k, l, checker, evaluator, Γ, t, a⟩ e = .ok () →
      HasType Γ t a ∧ HasType Γ e.normal a ∧ step? e.normal = none

private theorem approvesAllFails : ¬ arena.Law approvesAll := by
  intro law
  have impossible := (law concreteWitness [] (.var 0) (.atom 0) emptyEvidence rfl).1
  cases impossible with
  | var outOfScope => cases outOfScope

def family : Registration arena (type_of% @accept_sound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@accept_sound, approvesAll, approvesAllFails⟩
  sensitivity := sensitivity arena.Law actual approvesAll approvesAllFails
  dependence := actualDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accept_sound) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofAcceptance.accept_sound.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofAcceptance.Sound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 evidence)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofAcceptance
    definition := none
    coordinates := #[0, 1, 2, 3, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sound

namespace Completeness

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k l : Nat} {checker : Target k} {evaluator : Target l}
    (_valid : ExecutionContract checker evaluator) (Γ : List Ty) (t : Term) (a : Ty),
    (∃ e, O.readout () ⟨k, l, checker, evaluator, Γ, t, a⟩ e = .ok ()) ↔ HasType Γ t a

private theorem rejectsAllFails : ¬ arena.Law rejectsAll := by
  intro law
  obtain ⟨e, impossible⟩ := (law concreteWitness context (.var 0) (.atom 0)).mpr fixedSample.1
  cases impossible

def family : Registration arena (type_of% @accepted_iff_type) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@accepted_iff_type, rejectsAll, rejectsAllFails⟩
  sensitivity := sensitivity arena.Law actual rejectsAll rejectsAllFails
  dependence := actualDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accepted_iff_type) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofAcceptance.accepted_iff_type.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofAcceptance.Completeness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 evidence)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofAcceptance
    definition := none
    coordinates := #[0, 1, 2, 3, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Completeness

namespace Derivability

private abbrev Parameters :=
  Σ k : Nat, Σ l : Nat, Σ _ : Target k, Σ _ : Target l, Σ _ : List Ty, Σ _ : Ty, Term

private abbrev readoutSignature : Signature :=
  signature Parameters (fun _ => Evidence) (fun _ => Except Failure Unit)

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2 p.2.2.2.2.2.1 evidence)
    (fun e => nomatch e)

private def rejectsAll : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .error .checkRejected) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k l : Nat} {checker : Target k} {evaluator : Target l}
    (_valid : ExecutionContract checker evaluator) (Γ : List Ty) (a : Ty),
    Derives Γ a ↔ ∃ t e, O.readout () ⟨k, l, checker, evaluator, Γ, a, t⟩ e = .ok ()

private theorem rejectsAllFails : ¬ arena.Law rejectsAll := by
  intro law
  have derivation : Derives context (.atom 0) :=
    (TypedSK.derives_iff context (.atom 0)).mpr
      ⟨submitted.normal, (TypedSK.infer_iff _ _ _).mpr typedNormal.1⟩
  obtain ⟨t, e, impossible⟩ := (law concreteWitness context (.atom 0)).mp derivation
  cases impossible

private theorem actualDepends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨e, differs⟩ := distinguishEvidence
  exact ⟨⟨_, _, checkingTarget, normalizingTarget, context, .atom 0, .var 0⟩,
    emptyEvidence, e, differs⟩

def family : Registration arena (type_of% @derives_iff_acceptance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@derives_iff_acceptance, rejectsAll, rejectsAllFails⟩
  sensitivity := sensitivity arena.Law actual rejectsAll rejectsAllFails
  dependence := actualDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@derives_iff_acceptance) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofAcceptance.derives_iff_acceptance.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofAcceptance.Derivability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2 p.2.2.2.2.2.1 evidence)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofAcceptance
    definition := none
    coordinates := #[0, 1, 2, 3, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Derivability

namespace Uniqueness

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k l : Nat} (checker : Target k) (evaluator : Target l)
    (Γ : List Ty) (t : Term) (a a' : Ty) (e e' : Evidence),
    O.readout () ⟨k, l, checker, evaluator, Γ, t, a⟩ e = .ok () →
      accept checker evaluator Γ t a' e' = .ok () → a = a' ∧ e.normal = e'.normal

private theorem approvesAllFails : ¬ arena.Law approvesAll := by
  intro law
  let redex := Term.app (.app (.k (.atom 0) (.atom 0)) (.var 0)) (.var 0)
  let altered : Evidence := { submitted with normal := redex }
  have same : redex = submitted.normal :=
    (law checkingTarget normalizingTarget context (.var 0) (.atom 0) (.atom 0)
      altered submitted rfl submittedOK).2
  have reduces : step? redex = some (.var 0) := rfl
  rw [same, fixedSample.2.2] at reduces
  cases reduces

def family : Registration arena (type_of% @replay_conclusions_unique) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@replay_conclusions_unique, approvesAll, approvesAllFails⟩
  sensitivity := sensitivity arena.Law actual approvesAll approvesAllFails
  dependence := actualDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replay_conclusions_unique) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofAcceptance.replay_conclusions_unique.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofAcceptance.Uniqueness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p evidence =>
      accept p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 evidence)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofAcceptance
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Uniqueness

end
end Reg.D5.S0.Rewriting.TypedSKProofAcceptance
