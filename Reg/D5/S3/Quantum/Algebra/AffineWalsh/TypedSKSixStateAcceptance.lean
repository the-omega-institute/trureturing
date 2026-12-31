import D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Rewriting.TypedSKCodec (encodeInput encodeResult)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance (Failure readRun)
open _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance
  (accept accepted_iff_type checkingTarget normalizingTarget)
open _root_.D5.S0.Rewriting.TypedSKRunCode (compile)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
  (initialConfig word_halt_value readValue)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
open private failureCode fixedProgram computes from D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Nat.Partrec (Code)

noncomputable section

private def earlyRequest : Request := ⟨[.atom 0], .var 0, .atom 0, ⟨0, 0, .var 0⟩⟩

private theorem early_answer :
    accept earlyRequest.context earlyRequest.subject earlyRequest.declared earlyRequest.evidence =
      .error (.checkRun .fuel) := rfl

private theorem approved_request : ∃ r : Request,
    accept r.context r.subject r.declared r.evidence = .ok () := by
  have typed := (accepted_iff_type [.atom 0] (.var 0) (.atom 0)).mpr (.var rfl)
  obtain ⟨e, yes⟩ := typed
  exact ⟨⟨[.atom 0], .var 0, .atom 0, e⟩, yes⟩

namespace RequestFrame

private abbrev InputSignature := signature Unit (fun _ => Nat) (fun _ => Option Request)

private def actual : Realization InputSignature :=
  realize InputSignature (fun _ _ n => unpack n) (fun e => nomatch e)

private def erased : Realization InputSignature :=
  realize InputSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := InputSignature
  Law R := ∀ (n : Nat) (r : Request), R.readout () () n = some r ↔ n = pack r

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have wrong := (law (pack earlyRequest) earlyRequest).mpr rfl
  change none = some earlyRequest at wrong
  cases wrong

private theorem depends : ObservationalDependence InputSignature actual := by
  intro role
  cases role
  let later : Request := ⟨[.atom 0], .var 0, .atom 0, ⟨1, 0, .var 0⟩⟩
  refine ⟨(), pack earlyRequest, pack later, ?_⟩
  have atCode (n : Nat) (r : Request) (encoded : n = pack r) :
      actual.readout () () n = some r := (request_exact n r).mpr encoded
  intro same
  rw [atCode _ earlyRequest rfl, atCode _ later rfl] at same
  have budget := congrArg (fun r : Request => r.evidence.checkingFuel) (Option.some.inj same)
  cases budget

def family : Registration arena (type_of% @request_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@request_exact, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@request_exact) (Realization InputSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.request_exact.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.RequestFrame.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize InputSignature (fun _ _ n => unpack n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RequestFrame

private abbrev Decoder := signature Unit (fun _ => Tape) (fun _ => Option (Except Failure Unit))

private def actual : Realization Decoder :=
  realize Decoder (fun _ _ tape => observation tape) (fun e => nomatch e)

private def erased : Realization Decoder :=
  realize Decoder (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence Decoder actual := by
  intro role
  cases role
  obtain ⟨approved, yes⟩ := approved_request
  obtain ⟨_, earlyTape, _, _, earlyRead⟩ := run_witness earlyRequest
  obtain ⟨_, lateTape, _, _, lateRead⟩ := run_witness approved
  refine ⟨(), earlyTape, lateTape, ?_⟩
  change observation earlyTape ≠ observation lateTape
  rw [earlyRead, early_answer, lateRead, yes]
  intro same
  cases same

namespace RunCorrect

private abbrev arena : Arena where
  signature := Decoder
  Law R := ∀ (p : Code) (x : Nat) (value : Except Failure Unit),
    failureCode value ∈ p.eval x →
    (∀ n, CircuitTick.circuitRun n (initialConfig p x) = run table n (initialConfig p x)) ∧
    (∀ n d tape, run table n (initialConfig p x) = some (.inr (d, tape)) ∨
      CircuitTick.circuitRun n (initialConfig p x) = some (.inr (d, tape)) →
      d = true ∧ R.readout () () tape = some value)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨n, tape, halt, _, _⟩ := run_witness earlyRequest
  have wrong := ((law fixedProgram (pack earlyRequest) _ (computes earlyRequest)).2
    n true tape (.inl halt)).2
  change none = some _ at wrong
  cases wrong

def family : Registration arena (type_of% @run_correct_at) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_correct_at, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_correct_at) (Realization Decoder) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.run_correct_at.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.RunCorrect.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Decoder (fun _ _ tape => observation tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "body",
        "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunCorrect

namespace RunWitness

private abbrev arena : Arena where
  signature := Decoder
  Law R := ∀ (p : Code) (x : Nat) (value : Except Failure Unit),
    failureCode value ∈ p.eval x →
    ∃ n tape, run table n (initialConfig p x) = some (.inr (true, tape)) ∧
      CircuitTick.circuitRun n (initialConfig p x) = some (.inr (true, tape)) ∧
      R.readout () () tape = some value

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, _, _, _, wrong⟩ := law fixedProgram (pack earlyRequest) _ (computes earlyRequest)
  change none = some _ at wrong
  cases wrong

def family : Registration arena (type_of% @run_witness_at) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_witness_at, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_witness_at) (Realization Decoder) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.run_witness_at.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.RunWitness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Decoder (fun _ _ tape => observation tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunWitness

namespace ShortCircuit

private abbrev ProgramSignature := signature Code (fun _ => Nat) (fun _ => Part Nat)

private def actual : Realization ProgramSignature :=
  realize ProgramSignature (fun _ evaluation n => (programWithEvaluator evaluation).eval n)
    (fun e => nomatch e)

private def erased : Realization ProgramSignature :=
  realize ProgramSignature (fun _ _ _ => Part.none) (fun e => nomatch e)

private abbrev evaluator := compile normalizingTarget

private theorem actualObservation (r : Request) :
    ∃ t n, observation t = some (accept r.context r.subject r.declared r.evidence) ∧
      readValue t = some n ∧ n ∈ (programWithEvaluator evaluator).eval (pack r) := by
  obtain ⟨ticks, tape, halted, _, decoded⟩ := run_witness r
  obtain ⟨_, value, read, numeric, _⟩ :=
    (word_halt_value (programWithEvaluator evaluator) (pack r)).1
      ticks true tape (.inl halted)
  exact ⟨tape, value, decoded, read, numeric⟩

private abbrev arena : Arena where
  signature := ProgramSignature
  Law R := ∀ (r : Request) (replacement : Code),
    readRun checkingTarget r.evidence.checkingFuel (encodeInput r.context r.subject) ≠
        .ok (true, encodeResult (.accepted r.declared)) →
      R.readout () replacement (pack r) = (programWithEvaluator evaluator).eval (pack r)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have fails : readRun checkingTarget 0 (encodeInput [.atom 0] (.var 0)) ≠
      .ok (true, encodeResult (.accepted (.atom 0))) := by
    intro wrong
    change Except.error _ = Except.ok _ at wrong
    cases wrong
  have wrong := law earlyRequest .zero fails
  change Part.none = (programWithEvaluator evaluator).eval (pack earlyRequest) at wrong
  obtain ⟨_, _, _, _, computed⟩ := actualObservation earlyRequest
  rw [← wrong] at computed
  exact Part.notMem_none _ computed

private theorem depends : ObservationalDependence ProgramSignature actual := by
  intro role
  cases role
  obtain ⟨approved, yes⟩ := approved_request
  obtain ⟨t0, n0, obs0, read0, eval0⟩ := actualObservation earlyRequest
  obtain ⟨t1, n1, obs1, read1, eval1⟩ := actualObservation approved
  refine ⟨evaluator, pack earlyRequest, pack approved, ?_⟩
  intro same
  change (programWithEvaluator evaluator).eval (pack earlyRequest) =
    (programWithEvaluator evaluator).eval (pack approved) at same
  rw [same] at eval0
  rw [Part.mem_unique eval0 eval1] at read0
  unfold observation at obs0 obs1
  rw [read0, early_answer] at obs0
  rw [read1, yes] at obs1
  cases obs0.symm.trans obs1

def family : Registration arena (type_of% @check_short_circuit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@check_short_circuit, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@check_short_circuit) (Realization ProgramSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.check_short_circuit.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.ShortCircuit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ProgramSignature (fun _ evaluation n => (programWithEvaluator evaluation).eval n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ShortCircuit

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
