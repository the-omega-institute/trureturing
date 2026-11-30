import Reg.D5.S3.Observer.Hilbert.NymanPhaseEnclosure
import D5.S3.Observer.Hilbert.NymanAllBasePhase

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanAllBasePhase

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanPowerSymbol
open _root_.D5.S3.Observer.Hilbert.NymanAllBasePhase
open Reg.D5.S3.Observer.Hilbert.NymanPhaseEnclosure
open LeanInformationAudit Real Set

open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance

private abbrev minimizingPhaseSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ → ℝ)

private def minimizingPhaseActual : Realization minimizingPhaseSignature :=
  realize minimizingPhaseSignature (fun _ _ p => symbol p) (fun e => nomatch e)

private def constantPhase : Realization minimizingPhaseSignature :=
  realize minimizingPhaseSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def minimizingPhaseArena : Arena where
  signature := minimizingPhaseSignature
  Law R := ∀ p : ℕ, 2 ≤ p →
    (∀ θ ∈ Icc (0 : ℝ) (2 * π), θ ≠ π → R.readout () () p π < R.readout () () p θ) ∧
    IsGreatest {m : ℝ | ∀ N (c : EuclideanSpace ℂ (Fin N)), SupportsPower p N c →
      m * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤ ‖synthesis N c‖ ^ 2}
      (R.readout () () p π)

private theorem constantPhase_rejected : ¬ minimizingPhaseArena.Law constantPhase := by
  intro h
  exact (lt_irrefl (0 : ℝ)) ((h 2 le_rfl).1 0 ⟨le_rfl, by positivity⟩ Real.pi_pos.ne)

private theorem minimizingPhaseDependence :
    ObservationalDependence minimizingPhaseSignature minimizingPhaseActual := by
  intro _
  refine ⟨(), 4, 16384, ?_⟩
  intro h
  exact phase_readout_variation (congrFun h π)

def minimizingPhaseFamily :
    Registration minimizingPhaseArena (type_of% @power_synthesis_sharp_at_pi_all_bases) where
  actual := minimizingPhaseActual
  bridge := Iff.rfl
  variation := ⟨@power_synthesis_sharp_at_pi_all_bases, constantPhase, constantPhase_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    minimizingPhaseArena.Law minimizingPhaseActual constantPhase constantPhase_rejected
  dependence := minimizingPhaseDependence

def minimizingPhaseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@power_synthesis_sharp_at_pi_all_bases) (Realization minimizingPhaseSignature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanAllBasePhase.power_synthesis_sharp_at_pi_all_bases.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanAllBasePhase.minimizingPhaseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨minimizingPhaseArena⟩
  objectArena := .source ⟨minimizingPhaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimizingPhaseArena ⟨minimizingPhaseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize minimizingPhaseSignature (fun _ _ p => symbol p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanAllBasePhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanAllBasePhase
