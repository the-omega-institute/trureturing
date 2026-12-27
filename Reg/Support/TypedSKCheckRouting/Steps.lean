import D5.S0.Rewriting.TypedSKCheckRouting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKCheckMachine

open _root_.Complexity
open _root_.D5.S0.Rewriting.TypedSK (Ty)
open _root_.D5.S0.Rewriting.TypedSKCheckMachine
open _root_.D5.S0.Rewriting.TypedSKStackCompile (typePrefix)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

theorem zeroLabel {a b : Label} {r s : Registers} (trace : Walk a r 0 b s) :
    a = b := by
  cases trace
  rfl

theorem zeroFrame {a b : Label} {r s : Registers} (trace : Walk a r 0 b s) :
    r = s := by
  cases trace
  rfl

theorem walkEndpoint {q a b : Label} {r s t : Registers} {time : Nat}
    (one : Walk q r time a s) (two : Walk q r time b t) : a = b := by
  induction one generalizing b t with
  | same =>
    cases two
    rfl
  | next step _ ih =>
    cases two with
    | next other rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (step.symm.trans other))
      exact ih rest

private theorem codeChanges :
    virtualProgram.code (phaseEntry .header) ≠ virtualProgram.code (phaseEntry .k) := by
  intro same
  let isPop : StackProgram.Op Stacks Label → Bool
    | .pop _ _ _ _ => true
    | _ => false
  have different : isPop (virtualProgram.code (phaseEntry .header)) ≠
      isPop (virtualProgram.code (phaseEntry .k)) := by decide +kernel
  exact different (congrArg isPop same)

namespace RoutedNext

abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Label) (fun _ => StackProgram.Op Stacks Label)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ q => virtualProgram.code q) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .goto (phaseEntry .header)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {L : Type} (body : StackProgram.Program Stacks L)
    (address : L → Fin (states + 1)) (onHalt : Bool → StackProgram.Op Stacks (Fin (states + 1)))
    (atCode : ∀ q, O.readout () () (address q) = StackProgram.mapOp address onHalt (body.code q)),
  ∀ q r next r', StackProgram.step body q r = .inr (next, r') →
    StackProgram.step virtualProgram (address q) r = .inr (address next, r')

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  let body : StackProgram.Program Stacks Unit := ⟨(), fun _ => .goto ()⟩
  let address : Unit → Label := fun _ => phaseEntry .header
  let r := frame [] [] []
  have loop : StackProgram.step virtualProgram (phaseEntry .header) r =
      .inr (phaseEntry .header, r) :=
    law body address (fun _ => .goto (phaseEntry .header)) (fun _ => rfl) () r () r rfl
  have path : Walk (phaseEntry .header) r 1 (phaseEntry .header) r :=
    .next loop (.same _ _)
  exact (by decide +kernel : phaseEntry .header ≠ phaseEntry .result)
    (walkEndpoint path (header_at_end [] []))

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), phaseEntry .header, phaseEntry .k, ?_⟩
  intro same
  exact codeChanges same

def family : Registration arena (type_of% @routed_next) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@routed_next, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

end RoutedNext

namespace RoutedWalk

abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Label) (fun _ => StackProgram.Op Stacks Label)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ q => virtualProgram.code q) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .goto (phaseEntry .header)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {L : Type} (body : StackProgram.Program Stacks L) (address : L → Label)
    (after : Bool → Label)
    (atCode : ∀ q, O.readout () () (address q) =
      StackProgram.mapOp address (fun b => .goto (after b)) (body.code q))
    {q : L} {r out : Registers} {time : Nat} {decision : Bool}
    (ran : StackProgram.Exec body q r time (decision, out)),
  Walk (address q) r time (after decision) out

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  let body := StackProgram.stop Stacks false
  let address : Unit → Label := fun _ => phaseEntry .header
  let r := frame [] [] []
  have ran : StackProgram.Exec body () r 1 (false, r) := .halt rfl
  have path : Walk (phaseEntry .header) r 1 (phaseEntry .header) r :=
    law body address (fun _ => phaseEntry .header) (fun _ => rfl) ran
  exact (by decide +kernel : phaseEntry .header ≠ phaseEntry .result)
    (walkEndpoint path (header_at_end [] []))

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), phaseEntry .header, phaseEntry .k, ?_⟩
  intro same
  exact codeChanges same

def family : Registration arena (type_of% @routed_walk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@routed_walk, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

end RoutedWalk

namespace HeaderWalk

abbrev readoutSignature : Signature :=
  signature (Σ _ : Bool, Bool) (fun _ => Bool) (fun _ => Label)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p c => phaseEntry (headerTarget p.1 p.2 c)) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => phaseEntry .header) (fun e => nomatch e)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (a b c : Bool) (input context types : List Bool),
    Walk (phaseEntry .header) (frame (a :: b :: c :: input) context types) 3
      (O.readout () ⟨a, b⟩ c) (frame input context types)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have same := walkEndpoint (law false false false [] [] [])
    (header_walk false false false [] [] [])
  change phaseEntry .header = phaseEntry .atom at same
  exact (by decide +kernel : phaseEntry .header ≠ phaseEntry .atom) same

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨false, false⟩, false, true, ?_⟩
  change phaseEntry .atom ≠ phaseEntry .arrow
  decide +kernel

def family : Registration arena (type_of% @header_walk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@header_walk, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

end HeaderWalk

namespace ApplicationWalk

abbrev readoutSignature : Signature :=
  signature Ty (fun _ => Ty) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ fn argument => applyCost fn argument) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (fn argument : Ty) (input context stack : List Bool),
    let start := frame input context (typePrefix argument ++ (typePrefix fn ++ stack))
    let budget := O.readout () fn argument
    match fn with
    | .atom _ => ∃ time out, time ≤ budget ∧ Walk (phaseEntry .app) start time (phaseEntry .rejected) out
    | .arr a b =>
      if a = argument then
        ∃ time, time ≤ budget ∧ Walk (phaseEntry .app) start time (phaseEntry .header)
          (frame input context (typePrefix b ++ stack))
      else ∃ time out, time ≤ budget ∧ Walk (phaseEntry .app) start time (phaseEntry .rejected) out

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨time, _, bound, path⟩ := law (.atom 0) (.atom 0) [] [] []
  change time ≤ 0 at bound
  have zero := Nat.eq_zero_of_le_zero bound
  subst time
  exact (by decide +kernel : phaseEntry .app ≠ phaseEntry .rejected) (zeroLabel path)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨.atom 0, .atom 0, .atom 1, ?_⟩
  change applyCost (.atom 0) (.atom 0) ≠ applyCost (.atom 0) (.atom 1)
  decide +kernel

def family : Registration arena (type_of% @application_walk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@application_walk, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

end ApplicationWalk

end
end Reg.D5.S0.Rewriting.TypedSKCheckMachine
