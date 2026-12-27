import D5.S0.Rewriting.TypedSKStackStorage
import Reg.D5.S0.Rewriting.TypedSKStackCompile
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound readouts of the actual compiler, finite stack operations and
their exact running-time bounds. -/

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKStackCompile

open _root_.Complexity
open _root_.D5.S0.Computability
open _root_.D5.S0.Rewriting.TypedSK (Ty)
open _root_.D5.S0.Rewriting.TypedSKCodec (Token encodeResult putToken putTokens tyTokens)
open _root_.D5.S0.Rewriting.TypedSKStackCompile
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace TypeSegment

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Ty, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run typeSegmentProgram fuel typeSegmentProgram.start
      (segmentSlots (typePrefix p.1 ++ p.2.1) p.2.2 []))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨.atom 0, [], []⟩, 0, ((2 + prefixCost (.atom 0)) + 1), ?_⟩
  intro same
  have done := typeSegment_run (.atom 0) [] []
  change (none : Option (Bool × StackMachine.Registers 2)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (ty : Ty) (rest saved : List Bool),
      O.readout () ⟨ty, rest, saved⟩ ((2 + prefixCost ty) + 1) =
        some (true, segmentSlots rest ((typePrefix ty).reverse ++ saved) [])

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (.atom 0) [] []
  change (none : Option (Bool × StackMachine.Registers 2)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @typeSegment_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@typeSegment_run, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeSegment_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeSegment_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.TypeSegment.family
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
    (fun _ p fuel => StackProgram.run typeSegmentProgram fuel typeSegmentProgram.start
      (segmentSlots (typePrefix p.1 ++ p.2.1) p.2.2 [])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TypeSegment

namespace DelimitedTypeSegment

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Ty, Σ _ : List Bool, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run delimitedTypeSegment fuel delimitedTypeSegment.start
      (segmentSlots (typePrefix p.1 ++ p.2.1) p.2.2.1 (false :: p.2.2.2)))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨.atom 0, [], [], []⟩, 0, (2 + prefixCost (.atom 0) + 1), ?_⟩
  intro same
  have done := delimitedTypeSegment_run (.atom 0) [] [] []
  change (none : Option (Bool × StackMachine.Registers 2)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (ty : Ty) (rest saved pending : List Bool),
      O.readout () ⟨ty, rest, saved, pending⟩ (2 + prefixCost ty + 1) =
        some (true, segmentSlots rest ((typePrefix ty).reverse ++ saved) pending)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (.atom 0) [] [] []
  change (none : Option (Bool × StackMachine.Registers 2)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @delimitedTypeSegment_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@delimitedTypeSegment_run, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@delimitedTypeSegment_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.delimitedTypeSegment_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.DelimitedTypeSegment.family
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
    (fun _ p fuel => StackProgram.run delimitedTypeSegment fuel delimitedTypeSegment.start
      (segmentSlots (typePrefix p.1 ++ p.2.1) p.2.2.1 (false :: p.2.2.2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DelimitedTypeSegment

namespace FrameIndexHit

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List (List Bool), Σ _ : List Bool, Σ _ : List Bool, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 3))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run frameIndexProgram fuel frameIndexProgram.start
      (indexSlots (p.1.flatMap frameBits ++ (frameBits p.2.1 ++ p.2.2.1))
        (List.replicate p.1.length true) p.2.2.2.1 p.2.2.2.2))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], [], [], [], []⟩, 0, (4 + skippedFrameCost []), ?_⟩
  intro same
  have done := frameIndex_hit [] [] [] [] []
  change (none : Option (Bool × StackMachine.Registers 3)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (earlier : List (List Bool)) (payload rest saved output : List Bool),
      O.readout () ⟨earlier, payload, rest, saved, output⟩
          (4 * payload.length + 4 + skippedFrameCost earlier) =
        some (true, indexSlots rest [] ((earlier.flatMap frameBits).reverse ++ saved)
          ((frameBits payload).reverse ++ output))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law [] [] [] [] []
  change (none : Option (Bool × StackMachine.Registers 3)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameIndex_hit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameIndex_hit, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameIndex_hit) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameIndex_hit.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameIndexHit.family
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
    (fun _ p fuel => StackProgram.run frameIndexProgram fuel frameIndexProgram.start
      (indexSlots (p.1.flatMap frameBits ++ (frameBits p.2.1 ++ p.2.2.1))
        (List.replicate p.1.length true) p.2.2.2.1 p.2.2.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameIndexHit

namespace FrameIndexMiss

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List (List Bool), Σ _ : Nat, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 3))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run frameIndexProgram fuel frameIndexProgram.start
      (indexSlots (p.1.flatMap frameBits) (List.replicate (p.1.length + p.2.1) true)
        p.2.2.1 p.2.2.2))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], 0, [], []⟩, 0, (3 + skippedFrameCost []), ?_⟩
  intro same
  obtain ⟨result, done⟩ := frameIndex_miss [] 0 [] []
  change (none : Option (Bool × StackMachine.Registers 3)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (frames : List (List Bool)) (extra : Nat) (saved output : List Bool),
      ∃ registers,
        O.readout () ⟨frames, extra, saved, output⟩ (3 + skippedFrameCost frames) =
          some (false, registers)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨result, bad⟩ := law [] 0 [] []
  change (none : Option (Bool × StackMachine.Registers 3)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameIndex_miss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameIndex_miss, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameIndex_miss) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameIndex_miss.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameIndexMiss.family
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
    (fun _ p fuel => StackProgram.run frameIndexProgram fuel frameIndexProgram.start
      (indexSlots (p.1.flatMap frameBits) (List.replicate (p.1.length + p.2.1) true)
        p.2.2.1 p.2.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameIndexMiss

namespace ResultExecution

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (ty : Ty),
      ∃ steps, steps ≤ O.readout () () (emitTime ty + 2 * (putTokens (tyTokens ty)).length) ∧
        StackProgram.Exec typeResultProgram typeResultProgram.start
          (segmentSlots (typePrefix ty) [] []) steps
          (true, segmentSlots (encodeResult (.accepted ty)) [] [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, bound, run⟩ := law (.atom 0)
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @typeResult_exec) where
  actual := costActual 7
  bridge := Iff.rfl
  variation := ⟨@typeResult_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 7) costErased replacement_fails
  dependence := costDepends 7
    (emitTime (.atom 0) + 2 * (putTokens (tyTokens (.atom 0))).length)
    (emitTime (.atom 1) + 2 * (putTokens (tyTokens (.atom 1))).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeResult_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeResult_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ResultExecution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 7) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResultExecution

namespace ContextBinding

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (ty : Ty) (Γ : List Ty),
      ∃ time, time ≤ O.readout () () (5 * (typePrefix ty).length) ∧
        StackProgram.Exec contextBindProgram contextBindProgram.start
          (segmentSlots (typePrefix ty) (contextBits Γ) []) time
          (true, segmentSlots [] (contextBits (ty :: Γ)) [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, bound, run⟩ := law (.atom 0) []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @contextBind_exec) where
  actual := costActual 5
  bridge := Iff.rfl
  variation := ⟨@contextBind_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 5) costErased replacement_fails
  dependence := costDepends 5
    (5 * (typePrefix (.atom 0)).length) (5 * (typePrefix (.atom 1)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contextBind_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.contextBind_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ContextBinding.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 5) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContextBinding

namespace ContextVariableHit

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (earlier : List Ty) (ty : Ty)
      (later : List Ty) (stack : List Bool),
      let Γ := earlier ++ ty :: later
      ∃ time, time ≤ O.readout () () (5 * (contextBits earlier).length + 9 * (typePrefix ty).length) ∧
        StackProgram.Exec contextVariableProgram contextVariableProgram.start
          (indexSlots (contextBits Γ) (List.replicate earlier.length true ++ false :: stack) [] [])
          time (true, indexSlots (contextBits Γ) (typePrefix ty ++ stack) [] [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, bound, run⟩ := law [] (.atom 0) [] []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @contextVariable_hit) where
  actual := costActual 10
  bridge := Iff.rfl
  variation := ⟨@contextVariable_hit, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 10) costErased replacement_fails
  dependence := costDepends 10
    (5 * (contextBits []).length + 9 * (typePrefix (.atom 0)).length)
    (5 * (contextBits []).length + 9 * (typePrefix (.atom 1)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contextVariable_hit) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.contextVariable_hit.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ContextVariableHit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 10) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContextVariableHit

namespace ContextVariableMiss

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (Γ : List Ty) (extra : Nat) (stack : List Bool),
      ∃ time result, time ≤ O.readout () () (3 * (contextBits Γ).length) ∧
        StackProgram.Exec contextVariableProgram contextVariableProgram.start
          (indexSlots (contextBits Γ) (List.replicate (Γ.length + extra) true ++ false :: stack) [] [])
          time (false, result)

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, result, bound, run⟩ := law [] 0 []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @contextVariable_miss) where
  actual := costActual 3
  bridge := Iff.rfl
  variation := ⟨@contextVariable_miss, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 3) costErased replacement_fails
  dependence := costDepends 3
    (3 * (contextBits []).length) (3 * (contextBits [.atom 0]).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contextVariable_miss) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.contextVariable_miss.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ContextVariableMiss.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContextVariableMiss

namespace TokenFold

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => List Token) (fun _ => List Bool)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ tokens => putTokens tokens) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ tokens : List Token, O.readout () () tokens = tokens.foldr putToken []

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law [.arrow]
  change ([] : List Bool) = [false, false, true] at bad
  cases bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), [], [.arrow], ?_⟩
  intro same
  change ([] : List Bool) = [false, false, true] at same
  cases same

def family : Registration arena (type_of% @putTokens_eq_foldr) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@putTokens_eq_foldr, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@putTokens_eq_foldr) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.putTokens_eq_foldr.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.TokenFold.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ tokens => putTokens tokens) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TokenFold

end
end Reg.D5.S0.Rewriting.TypedSKStackCompile

namespace Reg.D5.S0.Rewriting.TypedSKCheckMachine

open _root_.D5.S0.Rewriting.TypedSKCodec (putToken)
open _root_.D5.S0.Rewriting.TypedSKCheckMachine (unary_atom_packet unary_variable_packet)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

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
    owner := `D5.S0.Rewriting.TypedSKStackStorage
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

namespace UnaryVariablePacket

private abbrev readoutSignature : Signature :=
  signature Nat
    (fun _ => List Bool) (fun _ => List Bool)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ name tail => putToken (.var name) tail) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (name : Nat) (tail : List Bool),
    O.readout () name tail = false :: true :: false :: (List.replicate name true ++ false :: tail)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 0 []
  change ([] : List Bool) = [false, true, false, false] at bad
  cases bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨0, [], [true], ?_⟩
  intro same
  change [false, true, false, false] = [false, true, false, false, true] at same
  cases same

def family : Registration arena (type_of% @unary_variable_packet) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unary_variable_packet, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unary_variable_packet) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.unary_variable_packet.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.UnaryVariablePacket.family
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
    (fun _ name tail => putToken (.var name) tail) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackStorage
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

end UnaryVariablePacket

end
end Reg.D5.S0.Rewriting.TypedSKCheckMachine
