import D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registrations for the two-stream private tape controller. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel (Lane)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine (Affine constant)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality (axisPair)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

namespace Tick

private abbrev reading : Signature := signature (Fin 6) (fun _ => Tape) (fun _ => Lane)

private def actual : Realization reading :=
  realize reading (fun _ q t => step (initialLane q t)) (fun e => nomatch e)

private def idle : Realization reading :=
  realize reading (fun _ q t => initialLane q t) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∀ (q : Fin 6) (t : Tape), t.scan.val < 4 →
    Matches (initialLane q t) (tick reference ⟨Fin.castLE (by decide) q, t⟩)
      (O.readout () q t)

private def empty : Tape := ⟨[], []⟩

private def explicitBlank : Tape := ⟨[], [0]⟩

private theorem idle_fails : ¬ arena.Law idle := by
  intro law
  have h := law 5 empty (by decide)
  change initialLane 5 empty =
    { initialLane 5 empty with terminal := some (.inr true) } at h
  have bad := congrArg Lane.terminal h
  change (none : Option (Fault ⊕ Bool)) = some (.inr true) at bad
  cases bad

private theorem actual_depends : ObservationalDependence reading actual := by
  intro role
  cases role
  refine ⟨5, empty, explicitBlank, ?_⟩
  have a := step_matches_tick 5 empty (by decide)
  have b := step_matches_tick 5 explicitBlank (by decide)
  change step (initialLane 5 empty) =
    { initialLane 5 empty with terminal := some (.inr true) } at a
  change step (initialLane 5 explicitBlank) =
    { initialLane 5 explicitBlank with terminal := some (.inr true) } at b
  simp only [actual, realize]
  rw [a, b]
  intro eq
  have diff := congrArg (fun lane : Lane => lane.tape.right) eq
  change ([] : List Word) = [0] at diff
  cases diff

private theorem lawBridge : (type_of% @step_matches_tick) ↔ arena.Law actual := by
  simp only [actual, realize, Fin.castLE]

def family : Registration arena (type_of% @step_matches_tick) where
  actual := actual
  bridge := lawBridge
  variation := ⟨lawBridge.mp @step_matches_tick, idle, idle_fails⟩
  sensitivity := sensitivity arena.Law actual idle idle_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@step_matches_tick) (Realization reading) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback.step_matches_tick.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback.Tick.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading (fun _ q t => step (initialLane q t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tick

namespace FaultPriority

private abbrev Digits := Fin 4 × Fin 4
private abbrev Parameters := Σ _ : Digits, Digits
private abbrev reading : Signature := signature Parameters (fun _ => Digits) (fun _ => Fin 4)

private def actual : Realization reading :=
  realize reading (fun _ p op => faultDigit p.1 p.2 op) (fun e => nomatch e)

private def cleared : Realization reading :=
  realize reading (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∀ (current next opcode : Digits), O.readout () ⟨current, next⟩ opcode =
    if ¬ validState current then 1 else if ¬ validAction next opcode then 2 else 0

private theorem cleared_fails : ¬ arena.Law cleared := by
  intro law
  have h : (0 : Fin 4) = 1 := law (2, 0) (0, 0) (0, 0)
  exact (by decide : (0 : Fin 4) ≠ 1) h

private theorem actual_depends : ObservationalDependence reading actual := by
  intro role
  cases role
  refine ⟨⟨(0, 0), (0, 0)⟩, (0, 0), (3, 2), ?_⟩
  have ok : faultDigit (0, 0) (0, 0) (0, 0) = 0 := action_fault_priority _ _ _
  have bad : faultDigit (0, 0) (0, 0) (3, 2) = 2 := action_fault_priority _ _ _
  simp only [actual, realize]
  rw [ok, bad]
  decide

def family : Registration arena (type_of% @action_fault_priority) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@action_fault_priority, cleared, cleared_fails⟩
  sensitivity := sensitivity arena.Law actual cleared cleared_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@action_fault_priority) (Realization reading) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback.action_fault_priority.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback.FaultPriority.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading (fun _ p op => faultDigit p.1 p.2 op) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FaultPriority

namespace BareInput

private abbrev reading : Signature :=
  signature Unit (fun _ => Tape) (fun _ => Bool → Affine)

private def actual : Realization reading :=
  realize reading (fun _ _ t => bareInputs t) (fun e => nomatch e)

private def rawFault (t : Tape) : Bool := reportsSymbolFault (tick reference ⟨0, t⟩)

private def exposed : Realization reading :=
  realize reading (fun _ _ t _ => constant (if rawFault t then (1, 0, 0) else (0, 0, 0)))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ¬ ∃ observe : (Bool → Affine) → Bool, ∀ t : Tape,
    observe (O.readout () () t) = rawFault t

private theorem exposed_fails : ¬ arena.Law exposed := by
  intro hidden
  apply hidden
  refine ⟨fun words => decide ((axisPair 0 (words true)).2 = 1), fun t => ?_⟩
  change decide ((axisPair 0
    (constant (if rawFault t then (1, 0, 0) else (0, 0, 0)))).2 = 1) = rawFault t
  cases rawFault t <;> rfl

private theorem actual_depends : ObservationalDependence reading actual := by
  intro role
  cases role
  refine ⟨(), ⟨[], [0]⟩, ⟨[], [1]⟩, ?_⟩
  intro eq
  have bad := congrArg (fun words : Bool → Affine => (axisPair 0 (words true)).2) eq
  exact (by decide : (0 : Fin 4) ≠ 1) bad

def family : Registration arena (type_of% @bare_scan_no_fault_readout) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bare_scan_no_fault_readout, exposed, exposed_fails⟩
  sensitivity := sensitivity arena.Law actual exposed exposed_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bare_scan_no_fault_readout) (Realization reading) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback.bare_scan_no_fault_readout.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback.BareInput.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading (fun _ _ t => bareInputs t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BareInput

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeFeedback
