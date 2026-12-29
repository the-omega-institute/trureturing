import D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal

open _root_.D5.S0.Computability.WordNetwork
open BiTagClockwise (runSource)
open BiTagSource (sourceStep)
open BiTagUniversalNumbering (readNumbered)
open BiTagUniversalReduction (translate execute sourceLetters sourceControl)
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
  obtain ⟨_, zeroTape, _, zeroRead⟩ := ((word_halt_value .zero 0).2.1 0).mp zero_mem
  obtain ⟨_, oneTape, _, oneRead⟩ := ((word_halt_value .succ 0).2.1 1).mp one_mem
  refine ⟨(), zeroTape, oneTape, ?_⟩
  intro same
  change readValue zeroTape = readValue oneTape at same
  rw [zeroRead, oneRead] at same
  cases same

namespace ReturnedTape

private abbrev arena : Arena where
  signature := valueSignature
  Law R := ∀ (p : PartrecCode) (x : Nat),
    (∀ (ticks : Nat) (decision : Bool) (tape : Tape),
      (run (compile biTagReference (by decide)) ticks (initialConfig p x) =
          some (.inr (decision, tape)) ∨
        CircuitTick.circuitRun ticks (initialConfig p x) = some (.inr (decision, tape))) →
      decision = true ∧ ∃ value, R.readout () () tape = some value ∧ value ∈ p.eval x ∧
        ∃ b tag letters out, 0 < b ∧ b ≤ ticks ∧
          BiTagTerminalReadout.decodeWords sourceLetters (sourceControl + 2) tape =
            some (tag, letters) ∧ readNumbered out = some value ∧
          ∀ k, (k < b → runSource sourceStep k (translate p x) = none ∧
            execute k p x = none) ∧
            (b ≤ k → runSource sourceStep k (translate p x) = some ([], tag, letters) ∧
              execute k p x = some out)) ∧
    (∀ value, value ∈ p.eval x ↔
      ∃ ticks tape, run (compile biTagReference (by decide)) ticks (initialConfig p x) =
        some (.inr (true, tape)) ∧ readValue tape = some value) ∧
    ((p.eval x).Dom ↔ ∃ ticks decision tape,
      run (compile biTagReference (by decide)) ticks (initialConfig p x) =
        some (.inr (decision, tape))) ∧
    (∀ ticks, CircuitTick.circuitRun ticks (initialConfig p x) =
      run (compile biTagReference (by decide)) ticks (initialConfig p x)) ∧
    (∀ value, value ∈ p.eval x ↔
      ∃ ticks tape, CircuitTick.circuitRun ticks (initialConfig p x) =
        some (.inr (true, tape)) ∧ readValue tape = some value)

private theorem replacement_fails : ¬ arena.Law erasedValue := by
  intro law
  obtain ⟨ticks, tape, halted, _⟩ := ((word_halt_value .zero 0).2.1 0).mp zero_mem
  obtain ⟨_, _, impossible, _⟩ := (law .zero 0).1 ticks true tape (.inl halted)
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
      path := #["body", "body", "fn", "arg", "body", "body", "body", "body",
        "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReturnedTape

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
