import D5.S0.Rewriting.TypedSKCheckRouting
import Reg.Support.TypedSKCheckRouting.Steps
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKCheckMachine

open _root_.Complexity
open _root_.D5.S0.Rewriting.TypedSK (Ty)
open _root_.D5.S0.Rewriting.TypedSKCodec (Token putToken tyTokens contextTokens)
open _root_.D5.S0.Rewriting.TypedSKCheckMachine
open _root_.D5.S0.Rewriting.TypedSKStackCompile (typePrefix contextBits)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace PacketAppend

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Token, List Token)
    (fun _ => List Bool) (fun _ => List Bool)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p tail => packets (p.1 ++ p.2) tail) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (left right : List Token) (tail : List Bool),
    O.readout () ⟨left, right⟩ tail = packets left (packets right tail)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law [] [] [true]
  change ([] : List Bool) = [true] at bad
  cases bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], []⟩, [], [true], ?_⟩
  intro same
  change ([] : List Bool) = [true] at same
  cases same

def family : Registration arena (type_of% @packet_append) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@packet_append, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@packet_append) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.packet_append.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.PacketAppend.family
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
    (fun _ p tail => packets (p.1 ++ p.2) tail) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PacketAppend

namespace UnaryAtomPacket

private abbrev readoutSignature : Signature :=
  signature Nat
    (fun _ => List Bool) (fun _ => List Bool)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ name tail => putToken (.atom name) tail) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (name : Nat) (tail : List Bool),
    O.readout () name tail = false :: false :: false :: (List.replicate name true ++ false :: tail)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 0 []
  change ([] : List Bool) = [false, false, false, false] at bad
  cases bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨0, [], [true], ?_⟩
  intro same
  change [false, false, false, false] = [false, false, false, false, true] at same
  cases same

def family : Registration arena (type_of% @unary_atom_packet) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unary_atom_packet, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unary_atom_packet) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.unary_atom_packet.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.UnaryAtomPacket.family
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
    (fun _ name tail => putToken (.atom name) tail) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnaryAtomPacket

namespace CompiledOperation

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Nat)
    (fun p => StackProgram.Op p.1 (Fin (p.2 + 1)))
    (fun p => StackMachine.Instruction p.1 p.2)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p op => StackProgram.compileOp (.fin p.2) op) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .halt false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k n : Nat} {left right : StackProgram.Op k (Fin (n + 1))}
    (h : O.readout () ⟨k, n⟩ left = StackProgram.compileOp (.fin n) right),
  left = right

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (k := 0) (n := 0) (left := .halt true) (right := .halt false) rfl
  cases bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨0, 0⟩, .halt false, .halt true, ?_⟩
  intro same
  change StackMachine.Instruction.halt false = StackMachine.Instruction.halt true at same
  cases same

def family : Registration arena (type_of% @op_eq_of_compiled_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@op_eq_of_compiled_eq, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@op_eq_of_compiled_eq) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.op_eq_of_compiled_eq.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.CompiledOperation.family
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
    (fun _ p op => StackProgram.compileOp (.fin p.2) op) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CompiledOperation

namespace ProgramRun

private abbrev readoutSignature : Signature :=
  signature (Σ m : StackMachine.Machine, Σ _ : Fin (m.states + 1), StackMachine.Registers m.stacks)
    (fun _ => Nat) (fun p => Option (Bool × StackMachine.Registers p.1.stacks))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run (asProgram p.1) fuel p.2.1 p.2.2) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (m : StackMachine.Machine) (fuel : Nat)
    (q : Fin (m.states + 1)) (r : StackMachine.Registers m.stacks),
  O.readout () ⟨m, q, r⟩ fuel = StackMachine.run m fuel ⟨q, r⟩

private def haltMachine : StackMachine.Machine :=
  ⟨0, 0, 0, fun _ => .halt true⟩

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law haltMachine 1 0 (fun _ => [])
  change (none : Option (Bool × StackMachine.Registers 0)) = some (true, fun _ => []) at bad
  cases bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨haltMachine, 0, fun _ => []⟩, 0, 1, ?_⟩
  intro same
  change (none : Option (Bool × StackMachine.Registers 0)) = some (true, fun _ => []) at same
  cases same

def family : Registration arena (type_of% @asProgram_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@asProgram_run, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@asProgram_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.asProgram_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.ProgramRun.family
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
    (fun _ p fuel => StackProgram.run (asProgram p.1) fuel p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProgramRun


namespace TypeWalk

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Ty) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ ty => typeReadCost ty) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (ty : Ty) (input context types : List Bool),
    ∃ time, time ≤ O.readout () () ty ∧
      Walk (phaseEntry .header) (frame (packets (tyTokens ty) input) context types)
        time (phaseEntry .header) (frame input context (typePrefix ty ++ types))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨time, bound, trace⟩ := law (.atom 0) [] [] []
  change time ≤ 0 at bound
  have zero := Nat.eq_zero_of_le_zero bound
  subst time
  have same := congrFun (zeroFrame trace) 0
  change [false, false, false, false] = [] at same
  cases same

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), .atom 0, .atom 1, ?_⟩
  change typeReadCost (.atom 0) ≠ typeReadCost (.atom 1)
  decide +kernel

def family : Registration arena (type_of% @type_walk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@type_walk, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@type_walk) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.type_walk.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.TypeWalk.family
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
    (fun _ _ ty => typeReadCost ty) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TypeWalk

namespace ContextWalk

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => List Ty) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ Γ => contextReadCost Γ) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (input : List Bool),
    ∃ time, time ≤ O.readout () () Γ ∧
      Walk (phaseEntry .header) (frame (packets (contextTokens Γ) input) [] [])
        time (phaseEntry .header) (frame input (contextBits Γ) [])

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨time, bound, trace⟩ := law [] []
  change time ≤ 0 at bound
  have zero := Nat.eq_zero_of_le_zero bound
  subst time
  have same := congrFun (zeroFrame trace) 0
  change [true, true, false] = [] at same
  cases same

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), [], [.atom 0], ?_⟩
  change contextReadCost [] ≠ contextReadCost [.atom 0]
  decide +kernel

def family : Registration arena (type_of% @context_walk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@context_walk, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@context_walk) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.context_walk.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.ContextWalk.family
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
    (fun _ _ Γ => contextReadCost Γ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContextWalk

namespace VariableHit

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Nat) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ before n => 2 * before.length + 5 * (contextBits before).length + 9 * n + 13) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (before : List Ty) (ty : Ty) (after : List Ty) (input types : List Bool),
    let Γ := before ++ ty :: after
    ∃ time, time ≤ O.readout () before (typePrefix ty).length ∧ Walk (phaseEntry .variable)
      (frame (List.replicate before.length true ++ false :: input) (contextBits Γ) types) time
      (phaseEntry .header) (frame input (contextBits Γ) (typePrefix ty ++ types))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨time, bound, trace⟩ := law [] (.atom 0) [] [] []
  change time ≤ 0 at bound
  have zero := Nat.eq_zero_of_le_zero bound
  subst time
  exact (by decide +kernel : phaseEntry .variable ≠ phaseEntry .header) (zeroLabel trace)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], 0, 1, ?_⟩
  decide +kernel

def family : Registration arena (type_of% @variable_hit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@variable_hit, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@variable_hit) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.variable_hit.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.VariableHit.family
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
    (fun _ before n => 2 * before.length + 5 * (contextBits before).length + 9 * n + 13) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VariableHit

namespace VariableMiss

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Nat) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ extra => 2 * (Γ.length + extra) + 3 * (contextBits Γ).length + 6) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (extra : Nat) (input types : List Bool),
    ∃ time r, time ≤ O.readout () Γ extra ∧
      Walk (phaseEntry .variable)
        (frame (List.replicate (Γ.length + extra) true ++ false :: input) (contextBits Γ) types)
        time (phaseEntry .rejected) r

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨time, _, bound, trace⟩ := law [] 0 [] []
  change time ≤ 0 at bound
  have zero := Nat.eq_zero_of_le_zero bound
  subst time
  exact (by decide +kernel : phaseEntry .variable ≠ phaseEntry .rejected) (zeroLabel trace)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], 0, 1, ?_⟩
  decide +kernel

def family : Registration arena (type_of% @variable_miss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@variable_miss, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@variable_miss) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.variable_miss.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.VariableMiss.family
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
    (fun _ Γ extra => 2 * (Γ.length + extra) + 3 * (contextBits Γ).length + 6) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VariableMiss

namespace WalkLink

private abbrev readoutSignature : Signature :=
  signature Nat (fun _ => Nat) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p q => p + q) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {a b c : Label} {r s t : Registers} {p q : Nat}
    (first : Walk a r p b s) (second : Walk b s q c t),
  Walk a r (O.readout () p q) c t

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  let q := phaseEntry .header
  let r := frame [] [] []
  have still : Walk q r 0 q r := .same _ _
  have contrary : Walk q r 1 q r := law still still
  have same := walkEndpoint contrary (header_at_end [] [])
  exact (by decide +kernel : phaseEntry .header ≠ phaseEntry .result) same

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨0, 0, 1, ?_⟩
  decide +kernel

def family : Registration arena (type_of% @Walk.link) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Walk.link, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Walk.link) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.Walk.link.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.WalkLink.family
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
    (fun _ p q => p + q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WalkLink

namespace HeaderEnd

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Phase) (fun _ => Label)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ phase => phaseEntry phase) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => phaseEntry .header) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (context types : List Bool),
    Walk (phaseEntry .header) (frame [] context types) 1
      (O.readout () () .result) (frame [] context types)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have same := walkEndpoint (law [] []) (header_at_end [] [])
  exact (by decide +kernel : phaseEntry .header ≠ phaseEntry .result) same

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), .header, .result, ?_⟩
  change phaseEntry .header ≠ phaseEntry .result
  decide +kernel

def family : Registration arena (type_of% @header_at_end) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@header_at_end, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@header_at_end) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.header_at_end.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.HeaderEnd.family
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
    (fun _ _ phase => phaseEntry phase) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HeaderEnd

namespace RoutedNext

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@routed_next) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.routed_next.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.RoutedNext.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ q => virtualProgram.code q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RoutedNext

namespace RoutedWalk

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@routed_walk) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.routed_walk.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.RoutedWalk.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ q => virtualProgram.code q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RoutedWalk

namespace HeaderWalk

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@header_walk) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.header_walk.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.HeaderWalk.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p c => phaseEntry (headerTarget p.1 p.2 c)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HeaderWalk

namespace ApplicationWalk

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@application_walk) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.application_walk.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.ApplicationWalk.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ fn argument => applyCost fn argument) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckRouting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ApplicationWalk

end
end Reg.D5.S0.Rewriting.TypedSKCheckMachine
