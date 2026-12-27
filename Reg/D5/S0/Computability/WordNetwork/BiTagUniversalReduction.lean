import D5.S0.Computability.WordNetwork.BiTagUniversalReduction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagUniversalReduction

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalReduction
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSource (PartrecCode)
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering (readNumbered)
open _root_.D5.S0.Computability.WordNetwork.BiTagTM0Ring (TapeLists)
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSource (query)
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering (alphabetIndex numberedInput)
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalClosure (closedLabels)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (Σ _ : PartrecCode, Nat) (fun _ => Nat) (fun _ => Option (TapeLists (Fin 1250)))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => execute fuel p.1 p.2) (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem computes_zero : (0 : Nat) ∈ Nat.Partrec.Code.eval .zero 0 := by
  change (0 : Nat) ∈ Part.some 0
  exact Part.mem_some 0

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨fuel, tape, halted, _⟩ := (source_value_iff .zero 0 0).mp computes_zero
  refine ⟨⟨.zero, 0⟩, 0, fuel, ?_⟩
  intro same
  change none = execute fuel .zero 0 at same
  rw [halted] at same
  cases same

namespace Value

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ (p : PartrecCode) (x value : Nat),
    value ∈ p.eval x ↔ ∃ fuel tape, R.readout () ⟨p, x⟩ fuel = some tape ∧ readNumbered tape = some value

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, impossible, _⟩ := (law .zero 0 0).mp computes_zero
  cases impossible

def family : Registration arena (type_of% @source_value_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_value_iff, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_value_iff) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction.source_value_iff.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalReduction.Value.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p fuel => execute fuel p.1 p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Value

namespace Terminates

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ (p : PartrecCode) (x : Nat),
    (p.eval x).Dom ↔ ∃ fuel tape, R.readout () ⟨p, x⟩ fuel = some tape

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  have defined : (Nat.Partrec.Code.eval .zero 0).Dom := Part.dom_iff_mem.mpr ⟨0, computes_zero⟩
  obtain ⟨_, _, impossible⟩ := (law .zero 0).mp defined
  cases impossible

def family : Registration arena (type_of% @source_terminates_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_terminates_iff, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_terminates_iff) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction.source_terminates_iff.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalReduction.Terminates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p fuel => execute fuel p.1 p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Terminates


private def fixedLabels := closedLabels
  _root_.D5.S0.Computability.WordNetwork.BiTagConcreteEvaln.concreteInterpreter

private def queryTape (p : PartrecCode) (x : Nat) : TapeLists (Fin 1250) :=
  TapeLists.load (alphabetIndex default) (numberedInput (query p x))


namespace Admitted

private abbrev decodeSignature : Signature :=
  signature Unit (fun _ => List Complexity.Symbol)
    (fun _ => Option (BiTagSource.Dataword sourceLetters (sourceControl + 2)))

private def readout : Realization decodeSignature :=
  realize decodeSignature (fun _ _ right => BiTagSource.decodeRight sourceLetters
    (sourceControl + 2) right) (fun e => nomatch e)

private def erased : Realization decodeSignature :=
  realize decodeSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem dependence : ObservationalDependence decodeSignature readout := by
  intro role
  cases role
  let translated := translate .zero 0
  let right := (BiTagInput.load translated).tape.right
  obtain ⟨output, observed⟩ : ∃ output,
      BiTagSource.decodeRight sourceLetters (sourceControl + 2) right = some output :=
    ⟨_, (translate_admitted .zero 0).2.2.2⟩
  refine ⟨(), [], right, ?_⟩
  intro same
  change none = BiTagSource.decodeRight sourceLetters (sourceControl + 2) right at same
  cases same.trans observed

private abbrev arena : Arena where
  signature := decodeSignature
  Law R := ∀ (p : PartrecCode) (x : Nat),
    2 ≤ sourceControl + 2 ∧ (translate p x).afterTag ≠ [] ∧
    BiTagSource.loadInitial (translate p x) = some (BiTagInput.load (translate p x)) ∧
    R.readout () () (BiTagInput.load (translate p x)).tape.right =
      some ([], (BiTagTM0Ring.load (alphabetIndex default) fixedLabels.numberedStart
        (numberedInput (query p x))).state,
        (BiTagTM0Ring.load (alphabetIndex default) fixedLabels.numberedStart
          (numberedInput (query p x))).ring)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have impossible := (law .zero 0).2.2.2
  cases impossible

def family : Registration arena (type_of% @translate_admitted) where
  actual := readout
  bridge := Iff.rfl
  variation := ⟨@translate_admitted, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law readout erased replacement_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@translate_admitted) (Realization decodeSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction.translate_admitted.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalReduction.Admitted.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize decodeSignature (fun _ _ right => BiTagSource.decodeRight sourceLetters
    (sourceControl + 2) right) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Admitted

namespace RawHalt

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ (p : PartrecCode) (x fuel : Nat)
    (word : BiTagClockwise.TagWord sourceLetters (sourceControl + 2))
    (raw : BiTagClockwise.runSource BiTagSource.sourceStep fuel (translate p x) = some word),
    ∃ output value, R.readout () ⟨p, x⟩ fuel = some output ∧ readNumbered output = some value

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨fuel, tape, halted, _⟩ := (source_value_iff .zero 0 0).mp computes_zero
  cases observed : BiTagClockwise.runSource BiTagSource.sourceStep fuel (translate .zero 0) with
  | none => simp only [execute, observed, Option.bind_none, reduceCtorEq] at halted
  | some word =>
    obtain ⟨_, _, impossible, _⟩ := law .zero 0 fuel word observed
    cases impossible

def family : Registration arena (type_of% @source_halt_yields_value) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_halt_yields_value, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_halt_yields_value) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction.source_halt_yields_value.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalReduction.RawHalt.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p fuel => execute fuel p.1 p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RawHalt

namespace Counted

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ (p : PartrecCode) (x steps : Nat)
    (out : TapeLists (Fin 1250))
    (ran : BiTagTM0Ring.NativeHalt (alphabetIndex default) fixedLabels.numberedMachine steps
      fixedLabels.numberedStart (queryTape p x) out),
    let cells := (queryTape p x).cells
    let turns := steps * (2 * (cells + steps + 2) + 1) + 1
    ∃ fuel, fuel ≤ turns * (cells + turns + 4) + 1 ∧ R.readout () ⟨p, x⟩ fuel = some out

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨steps, _, tape, natRun, _, _, _⟩ := source_value_within_budget .zero 0 0 computes_zero
  obtain ⟨_, _, impossible⟩ := law .zero 0 steps tape natRun
  cases impossible

def family : Registration arena (type_of% @source_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_budget, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_budget) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction.source_budget.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalReduction.Counted.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p fuel => execute fuel p.1 p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Counted

namespace Bounded

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ (p : PartrecCode) (x value : Nat)
    (computed : value ∈ p.eval x),
    let cells := (queryTape p x).cells
    ∃ steps fuel tape,
      BiTagTM0Ring.NativeHalt (alphabetIndex default) fixedLabels.numberedMachine steps
        fixedLabels.numberedStart (queryTape p x) tape ∧
      (let turns := steps * (2 * (cells + steps + 2) + 1) + 1
       fuel ≤ turns * (cells + turns + 4) + 1) ∧
      R.readout () ⟨p, x⟩ fuel = some tape ∧ readNumbered tape = some value

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, _, _, _, impossible, _⟩ := law .zero 0 0 computes_zero
  cases impossible

def family : Registration arena (type_of% @source_value_within_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_value_within_budget, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_value_within_budget) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction.source_value_within_budget.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalReduction.Bounded.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p fuel => execute fuel p.1 p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalReduction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bounded

end
end Reg.D5.S0.Computability.WordNetwork.BiTagUniversalReduction
