import D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout
open _root_.D5.S0.Rewriting.TypedSKCodec (Bits checkInput encodeResult Result)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance (ReadError readRun)
open _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance (checkingTarget)
open _root_.D5.S0.Rewriting.TypedSKValueCodec (RunResult packRun)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal (readValue)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Report := Option (Fault ⊕ (Bool × Tape))
private abbrev RunSignature := signature (Σ _ : Bits, Nat) (fun _ => Nat) (fun _ => Report)

private def tableActual : Realization RunSignature :=
  realize RunSignature (fun _ p fuel => run table fuel (initial p.1 p.2)) (fun e => nomatch e)

private def circuitActual : Realization RunSignature :=
  realize RunSignature (fun _ p fuel => CircuitTick.circuitRun fuel (initial p.1 p.2))
    (fun e => nomatch e)

private theorem table_depends : ObservationalDependence RunSignature tableActual := by
  intro role
  cases role
  obtain ⟨tape, stop, _, _⟩ := (first_budget_spec [] 0).2
  refine ⟨⟨[], 0⟩, 0, firstBudget [] 0, ?_⟩
  intro same
  change none = run table (firstBudget [] 0) (initial [] 0) at same
  rw [stop] at same
  cases same

namespace Agreement

private def noResult : Realization RunSignature :=
  realize RunSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := RunSignature
  Law R := ∀ (input : Bits) (sourceFuel outer : Nat),
    R.readout () ⟨input, sourceFuel⟩ outer = run table outer (initial input sourceFuel)

private theorem erased_fails : ¬ arena.Law noResult := by
  intro law
  obtain ⟨tape, stop, _, _⟩ := (first_budget_spec [] 0).2
  have wrong := law [] 0 (firstBudget [] 0)
  change none = run table (firstBudget [] 0) (initial [] 0) at wrong
  rw [stop] at wrong
  cases wrong

private theorem dependsOnFuel : ObservationalDependence RunSignature circuitActual := by
  intro role
  cases role
  obtain ⟨tape, _, stop, _⟩ := (first_budget_spec [] 0).2
  refine ⟨⟨[], 0⟩, 0, firstBudget [] 0, ?_⟩
  intro same
  change none = CircuitTick.circuitRun (firstBudget [] 0) (initial [] 0) at same
  rw [stop] at same
  cases same

def family : Registration arena (type_of% @circuit_eq_table) where
  actual := circuitActual
  bridge := Iff.rfl
  variation := ⟨@circuit_eq_table, noResult, erased_fails⟩
  sensitivity := sensitivity arena.Law circuitActual noResult erased_fails
  dependence := dependsOnFuel

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@circuit_eq_table) (Realization RunSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout.circuit_eq_table.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout.Agreement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RunSignature (fun _ p fuel => CircuitTick.circuitRun fuel (initial p.1 p.2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Agreement

namespace Readout

private def falseHalt : Realization RunSignature :=
  realize RunSignature (fun _ _ _ => some (.inr (false, ⟨[], []⟩))) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := RunSignature
  Law R := ∀ (input : Bits) (sourceFuel outer : Nat) (decision : Bool) (tape : Tape),
    (R.readout () ⟨input, sourceFuel⟩ outer = some (.inr (decision, tape)) ∨
      CircuitTick.circuitRun outer (initial input sourceFuel) = some (.inr (decision, tape))) →
    decision = true ∧ readValue tape = some (packRun (readRun checkingTarget sourceFuel input)) ∧
      decodeResult tape = some (readRun checkingTarget sourceFuel input)

private theorem erased_fails : ¬ arena.Law falseHalt := by
  intro law
  exact Bool.noConfusion (law [] 0 0 false ⟨[], []⟩ (.inl rfl)).1

private theorem dependsOnFuel : ObservationalDependence RunSignature tableActual := table_depends

def family : Registration arena (type_of% @halt_reads) where
  actual := tableActual
  bridge := Iff.rfl
  variation := ⟨@halt_reads, falseHalt, erased_fails⟩
  sensitivity := sensitivity arena.Law tableActual falseHalt erased_fails
  dependence := dependsOnFuel

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halt_reads) (Realization RunSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout.halt_reads.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout.Readout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RunSignature (fun _ p fuel => run table fuel (initial p.1 p.2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Readout

namespace FirstBudget

private def failed : Realization RunSignature :=
  realize RunSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := RunSignature
  Law R := ∀ (input : Bits) (sourceFuel : Nat),
    (∀ outer < firstBudget input sourceFuel, R.readout () ⟨input, sourceFuel⟩ outer = none) ∧
    ∃ tape, R.readout () ⟨input, sourceFuel⟩ (firstBudget input sourceFuel) =
        some (.inr (true, tape)) ∧
      CircuitTick.circuitRun (firstBudget input sourceFuel) (initial input sourceFuel) =
        some (.inr (true, tape)) ∧
      decodeResult tape = some (readRun checkingTarget sourceFuel input)

private theorem erased_fails : ¬ arena.Law failed := by
  intro law
  obtain ⟨tape, impossible, _⟩ := (law [] 0).2
  change none = some (Sum.inr (true, tape) : Fault ⊕ (Bool × Tape)) at impossible
  cases impossible

private theorem dependsOnFuel : ObservationalDependence RunSignature tableActual := table_depends

def family : Registration arena (type_of% @first_budget_spec) where
  actual := tableActual
  bridge := Iff.rfl
  variation := ⟨@first_budget_spec, failed, erased_fails⟩
  sensitivity := sensitivity arena.Law tableActual failed erased_fails
  dependence := dependsOnFuel

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@first_budget_spec) (Realization RunSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout.first_budget_spec.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout.FirstBudget.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RunSignature (fun _ p fuel => run table fuel (initial p.1 p.2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FirstBudget

namespace Total

private abbrev DecodeSignature := signature Unit (fun _ => Tape) (fun _ => Option RunResult)

private def actual : Realization DecodeSignature :=
  realize DecodeSignature (fun _ _ tape => decodeResult tape) (fun e => nomatch e)

private def failed : Realization DecodeSignature :=
  realize DecodeSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := DecodeSignature
  Law R := ∀ (input : Bits), ∃ sourceFuel tape,
    (let r := checkInput input
     let decision := match r with
        | .accepted _ => true
        | .malformed => false
        | .rejected => false
     R.readout () () tape = some (.ok (decision, encodeResult r))) ∧
    run table (firstBudget input sourceFuel) (initial input sourceFuel) =
      some (.inr (true, tape)) ∧
    CircuitTick.circuitRun (firstBudget input sourceFuel) (initial input sourceFuel) =
      some (.inr (true, tape))

private theorem erased_fails : ¬ arena.Law failed := by
  intro law
  obtain ⟨fuel, tape, impossible, _⟩ := law []
  simp [failed, realize] at impossible

private theorem depends : ObservationalDependence DecodeSignature actual := by
  intro role
  cases role
  obtain ⟨zero, _, _, readsZero⟩ := (first_budget_spec [] 0).2
  obtain ⟨fuel, value, readsValue, _⟩ := checker_total_readout []
  refine ⟨(), zero, value, ?_⟩
  intro same
  change decodeResult zero = decodeResult value at same
  rw [readsZero, readsValue] at same
  change some (Except.error ReadError.fuel : RunResult) =
    some (Except.ok (false, [false, false])) at same
  cases same

def family : Registration arena (type_of% @checker_total_readout) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checker_total_readout, failed, erased_fails⟩
  sensitivity := sensitivity arena.Law actual failed erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checker_total_readout) (Realization DecodeSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout.checker_total_readout.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout.Total.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DecodeSignature (fun _ _ tape => decodeResult tape)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Total

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout
