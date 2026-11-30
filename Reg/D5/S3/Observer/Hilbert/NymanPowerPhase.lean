import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanPowerHalfline
import D5.S3.Observer.Hilbert.NymanPowerSymbol
import D5.S3.Observer.Hilbert.NymanPowerPhase
import Mathlib.Tactic.NormNum

/-! Audit of the synthesis energy at the unique minimizing phase for sufficiently large integer bases. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanPowerPhase

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open _root_.D5.S3.Observer.Hilbert.NymanPowerHalfline
open _root_.D5.S3.Observer.Hilbert.NymanPowerSymbol
open _root_.D5.S3.Observer.Hilbert.NymanPowerPhase
open LeanInformationAudit Set Filter
open scoped BigOperators Topology

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ N c => ‖synthesis N c‖ ^ 2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ p : ℕ, 289 ≤ p →
    (∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), θ ≠ Real.pi → symbol p Real.pi < symbol p θ) ∧
    IsGreatest {m : ℝ | ∀ N (c : EuclideanSpace ℂ (Fin N)), SupportsPower p N c →
      m * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤ R.readout () N c}
      (symbol p Real.pi)

private def unitVector : EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 (fun _ => 1)

private theorem unit_support : SupportsPower 289 1 unitVector := by
  intro i _
  refine ⟨0, ?_⟩
  fin_cases i
  rfl

private theorem unit_coefficient_energy :
    (∑ i : Fin 1, ‖unitVector i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) = 1 := by
  norm_num [unitVector, Fin.sum_univ_one]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hgreat := (power_synthesis_sharp_at_pi 289 (by decide)).2
  have hbase : (1 / 182 : ℝ) ≤ symbol 289 Real.pi := hgreat.2
    (fun N c hs => power_synthesis_lower (N := N) (p := 289) (by decide) c hs)
  have hle := (h 289 (by decide)).2.1 1 unitVector unit_support
  change symbol 289 Real.pi * (∑ i : Fin 1, ‖unitVector i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤ 0 at hle
  rw [unit_coefficient_energy, mul_one] at hle
  linarith

private theorem observed_difference : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, unitVector, ?_⟩
  change ‖synthesis 1 (0 : EuclideanSpace ℂ (Fin 1))‖ ^ 2 ≠ ‖synthesis 1 unitVector‖ ^ 2
  have hle := power_synthesis_lower (N := 1) (p := 289) (by decide) unitVector unit_support
  rw [unit_coefficient_energy, mul_one] at hle
  simpa using ne_of_lt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 182) hle)

def family : Registration arena (type_of% @power_synthesis_sharp_at_pi) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@power_synthesis_sharp_at_pi, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@power_synthesis_sharp_at_pi) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanPowerPhase.power_synthesis_sharp_at_pi.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanPowerPhase.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => ‖synthesis N c‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanPowerPhase
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg", "body",
        "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanPowerPhase
