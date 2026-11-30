import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanPhaseEnclosure
import Mathlib.Analysis.Real.Pi.Bounds

/-! Source-bound readout of the power symbol at its alternating phase. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanPhaseEnclosure

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanPhaseEnclosure
open _root_.D5.S3.Observer.Hilbert.NymanPowerSymbol
open LeanInformationAudit Real Set

private theorem phase_readout_variation : symbol 4 Real.pi ≠ symbol 16384 Real.pi := by
  let B := Real.log (2 * Real.pi) - Real.eulerMascheroniConstant
  have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hlog2
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hB0 : 0 ≤ B := by
    have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 4)
      (show (4 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    dsimp [B]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hB7 : B ≤ 7 := by
    have hpi := Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity)
    dsimp [B]
    linarith [Real.pi_lt_four, Real.one_half_lt_eulerMascheroniConstant]
  have hloglarge : Real.log 16384 ≤ 14 := by
    rw [show (16384 : ℝ) = 2 ^ (14 : ℕ) by norm_num, Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h2 ⊢
    linarith
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsLarge : Real.sqrt 16384 = 128 := by
    rw [show (16384 : ℝ) = 128 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsmall := (Set.mem_Icc.mp (symbol_pi_closed_enclosure 4 (by decide))).2
  have hlarge := (Set.mem_Icc.mp (symbol_pi_closed_enclosure 16384 (by decide))).1
  norm_num only [Nat.cast_ofNat, hs4, hsLarge] at hsmall hlarge
  dsimp only [B] at hB0 hB7
  exact ne_of_lt (by linarith : symbol 4 Real.pi < symbol 16384 Real.pi)

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily LeanInformationAudit

private abbrev phaseSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private noncomputable def phaseActual : Realization phaseSignature :=
  realize phaseSignature (fun _ _ p => symbol p Real.pi) (fun e => nomatch e)

private noncomputable def phaseCenter (p : ℕ) : ℝ :=
  let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
  let B := Real.log (2 * Real.pi) - Real.eulerMascheroniConstant
  (B - r) / (1 + r) - r * Real.log p / (1 + r) ^ 2

private noncomputable def phaseLower (p : ℕ) : ℝ :=
  let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
  phaseCenter p - 5 * r ^ 3 / (12 * (1 - r ^ 6))

private noncomputable def phaseRejected : Realization phaseSignature :=
  realize phaseSignature (fun _ _ p => phaseLower p - 1) (fun e => nomatch e)

private def phaseArena : Arena where
  signature := phaseSignature
  Law R := ∀ p : ℕ, 2 ≤ p →
    let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
    let B := Real.log (2 * Real.pi) - Real.eulerMascheroniConstant
    let M := (B - r) / (1 + r) - r * Real.log p / (1 + r) ^ 2
    R.readout () () p ∈ Set.Icc
      (M - 5 * r ^ 3 / (12 * (1 - r ^ 6)))
      (M + 5 * r ^ 6 / (12 * (1 - r ^ 6)))

private theorem phaseRejected_law : ¬ phaseArena.Law phaseRejected := by
  intro h
  have hbad := (Set.mem_Icc.mp (h 2 le_rfl)).1
  change phaseLower 2 ≤ phaseLower 2 - 1 at hbad
  linarith

private theorem phaseDependence : ObservationalDependence phaseSignature phaseActual := by
  intro _
  exact ⟨(), 4, 16384, phase_readout_variation⟩

noncomputable def phaseFamily : Registration phaseArena (type_of% @symbol_pi_closed_enclosure) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@symbol_pi_closed_enclosure, phaseRejected, phaseRejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    phaseArena.Law phaseActual phaseRejected phaseRejected_law
  dependence := phaseDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@symbol_pi_closed_enclosure) (Realization phaseSignature) Unit Unit where
  unitName :=
    `D5.S3.Observer.Hilbert.NymanPhaseEnclosure.symbol_pi_closed_enclosure.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanPhaseEnclosure.phaseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨phaseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ _ p => symbol p Real.pi) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanPhaseEnclosure
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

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
  unitName := `D5.S3.Observer.Hilbert.NymanPhaseEnclosure.power_synthesis_sharp_at_pi_all_bases.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanPhaseEnclosure.minimizingPhaseFamily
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
    owner := `D5.S3.Observer.Hilbert.NymanPhaseEnclosure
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

end Reg.D5.S3.Observer.Hilbert.NymanPhaseEnclosure
