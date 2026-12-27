import D5.S0.Computability.WordNetwork.BiTagPhaseTerminal
import Reg.Support.BiTagPhase.PhaseReadouts
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

open PhaseReadouts

namespace SynchronizedTerminalHalts

private abbrev arena : Arena where
  signature := runSignature
  Law R := ∀ {q h : Nat} (p : Input q h) (c : Configuration)
    (tags : 2 ≤ h) (atHead : p.beforeTag = [])
    (terminal : p.tag.val + 1 = h) (sync : Synchronized p c),
    ∃ fuel tape earlier spacers padding, R.readout () c fuel = some (true, tape) ∧
      tape.right = (.blank :: b :: b :: (earlier ++ [sep, sep] ++
        List.replicate (8 * q * (h + 1) + 5 + 2 * spacers) b ++ [sep] ++
        p.afterTag.flatMap aData ++ [b, b, b])) ++ List.replicate padding .blank

private theorem absent_fails : ¬ arena.Law runAbsent := by
  intro law
  obtain ⟨_, tape, _, _, _, impossible, _⟩ := law terminalInput (load terminalInput)
    (by decide) rfl rfl (load_synchronized terminalInput)
  change (none : Option (Bool × Complexity.Tape)) = some (true, tape) at impossible
  cases impossible

def family : Registration arena (type_of% @synchronized_terminal_halts) where
  actual := runActual
  bridge := Iff.rfl
  variation := ⟨@synchronized_terminal_halts, runAbsent, absent_fails⟩
  sensitivity := sensitivity arena.Law runActual runAbsent absent_fails
  dependence := runDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@synchronized_terminal_halts) (Realization runSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.synchronized_terminal_halts.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.SynchronizedTerminalHalts.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize runSignature
    (fun _ c fuel => Complexity.run biTagReference fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseTerminal
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SynchronizedTerminalHalts

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
