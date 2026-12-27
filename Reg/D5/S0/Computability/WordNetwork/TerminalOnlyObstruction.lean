import D5.S0.Computability.WordNetwork.TerminalOnlyObstruction
import Reg.Support.BiTagPhase.PhaseReadouts
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.TerminalOnlyObstruction

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.TerminalOnlyObstruction (afterMoves run_after_moves)
open _root_.Reg.D5.S0.Computability.WordNetwork.BiTagPhases.PhaseReadouts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

noncomputable section

namespace RunAfterMoves

private abbrev arena : Arena where
  signature := runSignature
  Law R := ∀ {n : Nat} {c next : Complexity.Config biTagReference} (fuel : Nat)
    (h : afterMoves n c = some next),
    R.readout () c (n + fuel) = Complexity.run biTagReference fuel next

private theorem absent_fails : ¬ arena.Law runAbsent := by
  intro law
  have impossible : (none : Option (Bool × Complexity.Tape)) = some (true, ⟨[], []⟩) :=
    law (n := 0) (c := halted) (next := halted) 1 rfl
  cases impossible

def family : Registration arena (type_of% @run_after_moves) where
  actual := runActual
  bridge := Iff.rfl
  variation := ⟨@run_after_moves, runAbsent, absent_fails⟩
  sensitivity := sensitivity arena.Law runActual runAbsent absent_fails
  dependence := runDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_after_moves) (Realization runSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.TerminalOnlyObstruction.run_after_moves.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.TerminalOnlyObstruction.RunAfterMoves.family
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
    owner := `D5.S0.Computability.WordNetwork.TerminalOnlyObstruction
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunAfterMoves

end
end Reg.D5.S0.Computability.WordNetwork.TerminalOnlyObstruction
