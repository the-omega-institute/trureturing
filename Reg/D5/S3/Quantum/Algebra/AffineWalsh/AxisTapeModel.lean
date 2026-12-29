import D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel

open _root_.D5.S0.Computability.WordNetwork (Tape Word)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality (axisPair)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine (affineCode)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private def laneZero : Lane := ⟨(0, 0), ⟨[], []⟩, none⟩
private def laneOne : Lane := ⟨(0, 1), ⟨[], []⟩, none⟩
private def wires : Controller := fun _ => .variable false

private theorem lanes_differ : laneZero ≠ laneOne := by
  intro h
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg (fun l : Lane => l.control.2) h)

namespace Agreement

private abbrev Parameters := Σ _ : Controller, Σ _ : Nat, Fin 3

private abbrev reading : Signature :=
  signature Parameters (fun _ => State) (fun _ => Lane)

private def actual : Realization reading :=
  realize reading (fun _ p a => run p.1 p.2.1 a p.2.2) (fun e => nomatch e)

private def replacement : Realization reading :=
  realize reading (fun _ _ _ => laneZero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∀ (p : Controller) (fuel : Nat) (a b : State) (i : Fin 3),
    a i = b i → O.readout () ⟨p, ⟨fuel, i⟩⟩ a = run p fuel b i

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro h
  exact lanes_differ (h wires 0 (fun _ => laneOne) (fun _ => laneOne) 0 rfl)

private theorem depends : ObservationalDependence reading actual := by
  intro i
  cases i
  exact ⟨⟨wires, ⟨0, 0⟩⟩, fun _ => laneZero, fun _ => laneOne, lanes_differ⟩

def family : Registration arena (type_of% @run_axis_congr) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_axis_congr, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual replacement replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_axis_congr) (Realization reading) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel.run_axis_congr.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel.Agreement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading (fun _ p a => run p.1 p.2.1 a p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Agreement

namespace Codec

private abbrev Parameters := Σ _ : Controller, Σ _ : Nat, Σ _ : State, Fin 3

private abbrev reading : Signature :=
  signature Parameters (fun _ => Fin 16) (fun _ => Fin 4 × Fin 4)

private def actual : Realization reading :=
  realize reading
    (fun _ p n =>
      (run p.1 p.2.1 (loadRegister p.2.2.1 (AxisRecoding.raw n)) p.2.2.2).control)
    (fun e => nomatch e)

private def replacement : Realization reading :=
  realize reading (fun _ p n => axisPair p.2.2.2 (affineCode.symm (AxisRecoding.encode n)))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∀ (p : Controller) (fuel : Nat) (base : State),
    (¬ ∀ (n : Fin 16) (i : Fin 3), O.readout () ⟨p, ⟨fuel, ⟨base, i⟩⟩⟩ n =
      axisPair i (affineCode.symm (AxisRecoding.encode n))) ∧
    (¬ ∀ (n : Fin 16) (i : Fin 3),
      (run p fuel (loadRegister base (AxisRecoding.encode n)) i).control =
        axisPair i (affineCode.symm (AxisRecoding.raw n)))

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro h
  exact (h wires 0 (fun _ => laneZero)).1 (fun _ _ => rfl)

private theorem depends : ObservationalDependence reading actual := by
  intro i
  cases i
  refine ⟨⟨wires, ⟨0, ⟨fun _ => laneZero, 0⟩⟩⟩, 0, 1, ?_⟩
  change ((0, 0) : Fin 4 × Fin 4) ≠ (0, 1)
  decide

def family : Registration arena (type_of% @run_codec_requires_crossing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_codec_requires_crossing, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual replacement replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_codec_requires_crossing) (Realization reading) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel.run_codec_requires_crossing.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel.Codec.family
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
    (fun _ p n =>
      (run p.1 p.2.1 (loadRegister p.2.2.1 (AxisRecoding.raw n)) p.2.2.2).control)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Codec

namespace SharedHead

private abbrev reading : Signature := signature Unit (fun _ => Tape) (fun _ => Option Word)

private def actual : Realization reading :=
  realize reading (fun _ _ t => sharedScan 0 t) (fun e => nomatch e)

private def replacement : Realization reading :=
  realize reading (fun _ _ t => sharedScan 1 t) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∃ t : Tape, O.readout () () t ≠ sharedScan 1 t

private theorem replacement_fails : ¬ arena.Law replacement := by
  rintro ⟨_, h⟩
  exact h rfl

private theorem depends : ObservationalDependence reading actual := by
  intro i
  cases i
  exact ⟨(), ⟨[], []⟩, ⟨[1], []⟩, by decide⟩

def family : Registration arena (type_of% @shared_head_breaks_locality) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shared_head_breaks_locality, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual replacement replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shared_head_breaks_locality) (Realization reading) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel.shared_head_breaks_locality.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel.SharedHead.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading (fun _ _ t => sharedScan 0 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SharedHead

namespace StopClock

private abbrev Parameters := Σ _ : Controller, State

private abbrev reading : Signature :=
  signature Parameters (fun _ => State) (fun _ => Option Word)

private def actual : Realization reading :=
  realize reading (fun _ p a => sampleAtDriverTrue p.1 2 a) (fun e => nomatch e)

/-- Use the comparator run's sampling tick for both readings. -/
private def replacement : Realization reading :=
  realize reading
    (fun _ p a => (firstDriverTrue p.1 2 p.2).map (fun tick => (run p.1 tick a 1).tape.scan))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := reading
  Law O := ∃ p : Controller, Legal p ∧ ∃ a b : State,
    a 1 = b 1 ∧
    (∀ i, (a i).terminal = none ∧ (b i).terminal = none) ∧
    (∀ i, (a i).tape.Valid ∧ (b i).tape.Valid) ∧
    firstDriverTrue p 2 a = some 1 ∧ firstDriverTrue p 2 b = some 2 ∧
    (∀ tick, run p tick a 1 = run p tick b 1) ∧
    O.readout () ⟨p, b⟩ a ≠ sampleAtDriverTrue p 2 b

private theorem replacement_fails : ¬ arena.Law replacement := by
  rintro ⟨p, _, a, b, _, _, _, _, _, common, differs⟩
  apply differs
  change (firstDriverTrue p 2 b).map (fun tick => (run p tick a 1).tape.scan) =
    (firstDriverTrue p 2 b).map (fun tick => (run p tick b 1).tape.scan)
  have scans : (fun tick => (run p tick a 1).tape.scan) =
      (fun tick => (run p tick b 1).tape.scan) :=
    funext fun tick => congrArg (fun lane : Lane => lane.tape.scan) (common tick)
  rw [scans]

private theorem depends : ObservationalDependence reading actual := by
  intro role
  cases role
  obtain ⟨p, _, a, b, _, _, _, _, _, _, differs⟩ := other_axis_stop_breaks_sampling_locality
  exact ⟨⟨p, b⟩, a, b, differs⟩

def family : Registration arena (type_of% @other_axis_stop_breaks_sampling_locality) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@other_axis_stop_breaks_sampling_locality, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual replacement replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@other_axis_stop_breaks_sampling_locality) (Realization reading) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel.other_axis_stop_breaks_sampling_locality.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel.StopClock.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reading (fun _ p a => sampleAtDriverTrue p.1 2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StopClock

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTapeModel
