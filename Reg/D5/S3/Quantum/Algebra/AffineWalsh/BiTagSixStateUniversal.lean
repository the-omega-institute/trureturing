import D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSource (PartrecCode)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private theorem zero_mem : (0 : Nat) ∈ Nat.Partrec.Code.eval .zero 0 := by
  change (0 : Nat) ∈ Part.some 0
  exact Part.mem_some 0

private theorem one_mem : (1 : Nat) ∈ Nat.Partrec.Code.eval .succ 0 := by
  change (1 : Nat) ∈ Part.some 1
  exact Part.mem_some 1

private abbrev valueSignature : Signature :=
  signature Unit (fun _ => Tape) (fun _ => Option Nat)

private def valueReadout : Realization valueSignature :=
  realize valueSignature (fun _ _ tape => readValue tape) (fun e => nomatch e)

private def erasedValue : Realization valueSignature :=
  realize valueSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem value_depends : ObservationalDependence valueSignature valueReadout := by
  intro role
  cases role
  obtain ⟨_, zeroTape, _, zeroRead⟩ := (word_value_iff .zero 0 0).mp zero_mem
  obtain ⟨_, oneTape, _, oneRead⟩ := (word_value_iff .succ 0 1).mp one_mem
  refine ⟨(), zeroTape, oneTape, ?_⟩
  intro same
  change readValue zeroTape = readValue oneTape at same
  rw [zeroRead, oneRead] at same
  cases same

private abbrev runSignature : Signature :=
  signature (Σ _ : PartrecCode, Nat) (fun _ => Nat) (fun _ => Option (Fault ⊕ (Bool × Tape)))

private def runReadout : Realization runSignature :=
  realize runSignature (fun _ p ticks => run (compile biTagReference (by decide))
    ticks (initialConfig p.1 p.2)) (fun e => nomatch e)

private def erasedRun : Realization runSignature :=
  realize runSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem run_depends : ObservationalDependence runSignature runReadout := by
  intro role
  cases role
  obtain ⟨ticks, tape, halted, _⟩ := (word_value_iff .zero 0 0).mp zero_mem
  refine ⟨⟨.zero, 0⟩, 0, ticks, ?_⟩
  intro same
  change none = run (compile biTagReference (by decide)) ticks (initialConfig .zero 0) at same
  rw [halted] at same
  cases same

namespace TableValue

private abbrev arena : Arena where
  signature := valueSignature
  Law R := ∀ (p : PartrecCode) (x value : Nat),
    value ∈ p.eval x ↔ ∃ ticks tape, run (compile biTagReference (by decide))
      ticks (initialConfig p x) = some (.inr (true, tape)) ∧ R.readout () () tape = some value

private theorem replacement_fails : ¬ arena.Law erasedValue := by
  intro law
  obtain ⟨_, _, _, impossible⟩ := (law .zero 0 0).mp zero_mem
  cases impossible

def family : Registration arena (type_of% @word_value_iff) where
  actual := valueReadout
  bridge := Iff.rfl
  variation := ⟨@word_value_iff, erasedValue, replacement_fails⟩
  sensitivity := sensitivity arena.Law valueReadout erasedValue replacement_fails
  dependence := value_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_value_iff) (Realization valueSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal.word_value_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal.TableValue.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize valueSignature (fun _ _ tape => readValue tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TableValue

namespace ReturnedTape

private abbrev arena : Arena where
  signature := valueSignature
  Law R := ∀ (p : PartrecCode) (x ticks : Nat) (decision : Bool) (tape : Tape)
    (ran : run (compile biTagReference (by decide)) ticks (initialConfig p x) =
      some (.inr (decision, tape))),
    decision = true ∧ ∃ value, value ∈ p.eval x ∧ R.readout () () tape = some value

private theorem replacement_fails : ¬ arena.Law erasedValue := by
  intro law
  obtain ⟨ticks, tape, halted, _⟩ := (word_value_iff .zero 0 0).mp zero_mem
  obtain ⟨_, _, _, impossible⟩ := law .zero 0 ticks true tape halted
  cases impossible

def family : Registration arena (type_of% @word_halt_value) where
  actual := valueReadout
  bridge := Iff.rfl
  variation := ⟨@word_halt_value, erasedValue, replacement_fails⟩
  sensitivity := sensitivity arena.Law valueReadout erasedValue replacement_fails
  dependence := value_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_halt_value) (Realization valueSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal.word_halt_value.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal.ReturnedTape.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize valueSignature (fun _ _ tape => readValue tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReturnedTape

namespace Termination

private abbrev arena : Arena where
  signature := runSignature
  Law R := ∀ (p : PartrecCode) (x : Nat),
    (p.eval x).Dom ↔ ∃ ticks decision tape, R.readout () ⟨p, x⟩ ticks =
      some (.inr (decision, tape))

private theorem replacement_fails : ¬ arena.Law erasedRun := by
  intro law
  have defined : (Nat.Partrec.Code.eval .zero 0).Dom := Part.dom_iff_mem.mpr ⟨0, zero_mem⟩
  obtain ⟨_, _, _, impossible⟩ := (law .zero 0).mp defined
  cases impossible

def family : Registration arena (type_of% @word_terminates_iff) where
  actual := runReadout
  bridge := Iff.rfl
  variation := ⟨@word_terminates_iff, erasedRun, replacement_fails⟩
  sensitivity := sensitivity arena.Law runReadout erasedRun replacement_fails
  dependence := run_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_terminates_iff) (Realization runSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal.word_terminates_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal.Termination.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize runSignature (fun _ p ticks => run (compile biTagReference (by decide))
    ticks (initialConfig p.1 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Termination

namespace CircuitValue

private abbrev arena : Arena where
  signature := valueSignature
  Law R := ∀ (p : PartrecCode) (x value : Nat),
    value ∈ p.eval x ↔ ∃ ticks tape, CircuitTick.circuitRun ticks (initialConfig p x) =
      some (.inr (true, tape)) ∧ R.readout () () tape = some value

private theorem replacement_fails : ¬ arena.Law erasedValue := by
  intro law
  obtain ⟨_, _, _, impossible⟩ := (law .zero 0 0).mp zero_mem
  cases impossible

def family : Registration arena (type_of% @circuit_value_iff) where
  actual := valueReadout
  bridge := Iff.rfl
  variation := ⟨@circuit_value_iff, erasedValue, replacement_fails⟩
  sensitivity := sensitivity arena.Law valueReadout erasedValue replacement_fails
  dependence := value_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@circuit_value_iff) (Realization valueSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal.circuit_value_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal.CircuitValue.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize valueSignature (fun _ _ tape => readValue tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CircuitValue

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
