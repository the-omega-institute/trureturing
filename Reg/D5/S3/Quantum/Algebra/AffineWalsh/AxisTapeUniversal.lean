import D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for the private six-state execution. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel (Lane)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private def empty : Tape := ⟨[], []⟩
private def explicitBlank : Tape := ⟨[], [0]⟩
private def qFive (t : Tape) : Config := ⟨5, t⟩
private def laneFive (t : Tape) : Lane := AxisTapeFeedback.initialLane 5 t

private theorem empty_valid : (qFive empty).Valid 6 :=
  ⟨by decide, by simp [qFive, empty, Tape.Valid]⟩

private theorem explicit_valid : (qFive explicitBlank).Valid 6 := by
  refine ⟨by decide, ?_⟩
  change explicitBlank.Valid
  simp [explicitBlank, Tape.Valid]

private theorem aligned_five (t : Tape) : Aligned (qFive t) (laneFive t) :=
  ⟨5, rfl, rfl⟩

namespace Prefix

private abbrev reading : Signature := signature Unit (fun _ => Lane) (fun _ => Nat)

private def actual : Realization reading :=
  realize reading (fun _ _ after => after.tape.size) (fun e => nomatch e)

private def extraCell : Realization reading :=
  realize reading (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∀ (n : Nat) (c last : Config) (lane : Lane),
    c.Valid 6 → Aligned c lane → Advances AxisTapeFeedback.reference n c last →
    ∃ after : Lane, LaneAdvances n lane after ∧ Aligned last after ∧ last.Valid 6 ∧
      O.readout () () after ≤ lane.tape.size + n + (if lane.tape.size = 0 ∧ n ≠ 0 then 1 else 0)

private theorem extra_cell_fails : ¬ arena.Law extraCell := by
  intro law
  obtain ⟨_, _, _, _, budget⟩ :=
    law 0 (qFive empty) (qFive empty) (laneFive empty) empty_valid
      (aligned_five empty) (.zero _)
  exact (by decide : ¬ 1 ≤ (0 : Nat)) budget

private theorem depends : ObservationalDependence reading actual := by
  intro role
  cases role
  exact ⟨(), laneFive empty, laneFive explicitBlank, by decide⟩

def family : Registration arena (type_of% @advance_lane_aligned) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@advance_lane_aligned, extraCell, extra_cell_fails⟩
  sensitivity := sensitivity arena.Law actual extraCell extra_cell_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@advance_lane_aligned) (Realization reading) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal.advance_lane_aligned.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal.Prefix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading (fun _ _ after => after.tape.size) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Prefix

namespace Run

private abbrev Parameters := Σ _ : Nat, Config
private abbrev Result := Option (Fault ⊕ (Bool × Tape))

private abbrev reading : Signature :=
  signature Parameters (fun _ => Lane) (fun _ => Result)

private def actual : Realization reading :=
  realize reading (fun _ p lane => runLane p.1 lane) (fun e => nomatch e)

private def exhausted : Realization reading :=
  realize reading (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∀ (fuel : Nat) (c : Config) (lane : Lane), c.Valid 6 → Aligned c lane →
    O.readout () ⟨fuel, c⟩ lane = run AxisTapeFeedback.reference fuel c

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  have impossible := law 1 (qFive empty) (laneFive empty) empty_valid (aligned_five empty)
  change (none : Result) = some (.inr (true, empty)) at impossible
  cases impossible

private theorem depends : ObservationalDependence reading actual := by
  intro role
  cases role
  refine ⟨⟨1, qFive empty⟩, laneFive empty, laneFive explicitBlank, ?_⟩
  have implicitHalt : runLane 1 (laneFive empty) = some (.inr (true, empty)) :=
    run_lane_eq_run 1 _ _ empty_valid (aligned_five empty)
  have explicitHalt : runLane 1 (laneFive explicitBlank) = some (.inr (true, explicitBlank)) :=
    run_lane_eq_run 1 _ _ explicit_valid (aligned_five explicitBlank)
  simp only [actual, realize, implicitHalt, explicitHalt]
  intro same
  have words := congrArg Tape.right (congrArg Prod.snd (Sum.inr.inj (Option.some.inj same)))
  change ([] : List Word) = [0] at words
  cases words

def family : Registration arena (type_of% @run_lane_eq_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_lane_eq_run, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_lane_eq_run) (Realization reading) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal.run_lane_eq_run.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal.Run.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading (fun _ p lane => runLane p.1 lane) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Run

namespace Loaded

open BiTagUniversalSource (PartrecCode)

private abbrev Parameters := Σ _ : PartrecCode, Nat
private abbrev Result := Option (Fault ⊕ (Bool × Tape))

private abbrev reading : Signature :=
  signature Parameters (fun _ => Nat) (fun _ => Result)

private def actual : Realization reading :=
  realize reading (fun _ p ticks => runLane ticks (initialLane p.1 p.2)) (fun e => nomatch e)

private def exhausted : Realization reading :=
  realize reading (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∀ (p : PartrecCode) (x : Nat),
    (∀ (ticks : Nat) (b : Bool) (t : Tape),
      runLane ticks (initialLane p x) = some (.inr (b, t)) →
      b = true ∧ ∃ v, BiTagSixStateUniversal.readValue t = some v ∧ v ∈ p.eval x) ∧
    (∀ v, v ∈ p.eval x ↔ ∃ ticks t,
      runLane ticks (initialLane p x) = some (.inr (true, t)) ∧
      BiTagSixStateUniversal.readValue t = some v) ∧
    (¬ (p.eval x).Dom ↔ ∀ ticks, O.readout () ⟨p, x⟩ ticks = none)

private theorem zero_value : 0 ∈ Nat.Partrec.Code.zero.eval 0 :=
  Part.mem_some 0

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  have diverges := (law .zero 0).2.2.mpr (fun _ => rfl)
  exact diverges (Part.dom_iff_mem.mpr ⟨0, zero_value⟩)

private theorem depends : ObservationalDependence reading actual := by
  intro role
  cases role
  obtain ⟨ticks, tape, halts, _⟩ := ((loaded_values_and_divergence .zero 0).2.1 0).mp zero_value
  refine ⟨⟨.zero, 0⟩, 0, ticks, ?_⟩
  simp only [actual, realize, halts, runLane]
  intro impossible
  cases impossible

def family : Registration arena (type_of% @loaded_values_and_divergence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@loaded_values_and_divergence, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@loaded_values_and_divergence) (Realization reading) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal.loaded_values_and_divergence.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal.Loaded.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading
    (fun _ p ticks => runLane ticks (initialLane p.1 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Loaded

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeUniversal
