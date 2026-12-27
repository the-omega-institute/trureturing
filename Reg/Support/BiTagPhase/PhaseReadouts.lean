import D5.S0.Computability.WordNetwork.TerminalOnlyObstruction
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.TerminalOnlyObstruction (afterMoves)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature)

noncomputable section

namespace PhaseReadouts

def halted : Complexity.Config biTagReference := ⟨5, ⟨[], []⟩⟩

private def inputAtTag (tag : Fin 2) : Input 1 2 :=
  ⟨fun _ _ => .one 0 1, [], tag, [0], Or.inr (by simp), 0⟩

def workingInput : Input 1 2 := inputAtTag 0

def terminalInput : Input 1 2 := inputAtTag 1

abbrev runSignature : Signature :=
  signature (Complexity.Config biTagReference) (fun _ => Nat) (fun _ => Option (Bool × Complexity.Tape))

def runActual : Realization runSignature :=
  realize runSignature (fun _ c fuel => Complexity.run biTagReference fuel c) (fun e => nomatch e)

def runAbsent : Realization runSignature :=
  realize runSignature (fun _ _ _ => none) (fun e => nomatch e)

theorem runDepends : ObservationalDependence runSignature runActual := by
  intro role
  cases role
  refine ⟨halted, 0, 1, ?_⟩
  intro same
  change (none : Option (Bool × Complexity.Tape)) = some (true, ⟨[], []⟩) at same
  cases same

abbrev moveSignature : Signature :=
  signature (Complexity.Config biTagReference) (fun _ => Nat) (fun _ => Option (Complexity.Config biTagReference))

def moveActual : Realization moveSignature :=
  realize moveSignature (fun _ c fuel => afterMoves fuel c) (fun e => nomatch e)

def moveAbsent : Realization moveSignature :=
  realize moveSignature (fun _ _ _ => none) (fun e => nomatch e)

theorem moveDepends : ObservationalDependence moveSignature moveActual := by
  intro role
  cases role
  refine ⟨halted, 0, 1, ?_⟩
  intro same
  change (some halted : Option (Complexity.Config biTagReference)) = none at same
  cases same

end PhaseReadouts

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
