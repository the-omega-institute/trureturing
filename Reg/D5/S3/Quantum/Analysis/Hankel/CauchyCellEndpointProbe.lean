import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe
import Reg.Support.SingleDependentReadout

/-! Observe the signed alias field at two phases of the same unit cell. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell
open _root_.Reg.Support LeanInformationAudit

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe

set_option autoImplicit false

noncomputable section

abbrev phaseSignature : Signature :=
  SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => TraceClass (Cell 1))

def phaseActual : Realization phaseSignature :=
  realize phaseSignature (fun _ b φ => equalCellOscillation b φ) (fun e => nomatch e)

def phaseZero : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev phaseArena : Arena where
  signature := phaseSignature
  Law R := ∀ {b φ : ℝ}, 0 < b → R.readout () b φ ≠ 0

private theorem no_zero_phase_law : ¬ phaseArena.Law phaseZero := by
  intro h
  exact h (b := 1) (φ := 0) (by norm_num) rfl

theorem phase_one_ne_two :
    aliasMass (2 * Real.pi) 1 1 ≠ aliasMass (2 * Real.pi) 1 2 := by
  have hb : 0 < (1 : ℝ) := zero_lt_one
  have hφ₁ : (1 : ℝ) ∈ Set.Ioc 0 (2 * Real.pi) :=
    ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩
  have hφ₂ : (2 : ℝ) ∈ Set.Ioc 0 (2 * Real.pi) :=
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  rw [aliasMass_eq_geometric hb hφ₁, aliasMass_eq_geometric hb hφ₂]
  simp only [div_one]
  have hD : 0 < 1 - Real.exp (-(2 * Real.pi)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  exact ne_of_gt (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num))
      (by positivity : 0 < 2 * Real.pi)) hD)

theorem phase_dependence : ObservationalDependence phaseSignature phaseActual := by
  intro r
  cases r
  refine ⟨1, 1, 2, ?_⟩
  change equalCellOscillation 1 1 ≠ equalCellOscillation 1 2
  intro h
  have ht := congrArg (TraceClass.tracePairing 1) h
  have hb : 0 < (1 : ℝ) := zero_lt_one
  rw [trace_equalCellOscillation_eq hb 1, trace_equalCellOscillation_eq hb 2] at ht
  have hz := congrArg (fun z : ℂ => z + 1) ht
  simp only [sub_add_cancel] at hz
  exact phase_one_ne_two (Complex.ofReal_injective hz)

def phaseFamily : Registration phaseArena (type_of% @equalCellOscillation_ne_zero) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@equalCellOscillation_ne_zero, phaseZero, no_zero_phase_law⟩
  sensitivity := SingleDependentReadout.sensitivity
    phaseArena.Law phaseActual phaseZero no_zero_phase_law
  dependence := phase_dependence

def phaseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equalCellOscillation_ne_zero) (Realization phaseSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.equalCellOscillation_ne_zero.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe.phaseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨phaseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ b φ => equalCellOscillation b φ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe
