import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanPowerHalfline
import D5.S3.Observer.Hilbert.NymanPowerSymbol
import Mathlib.Tactic.NormNum

/-! Audit of the synthesis energy in the sharp power-supported bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanPowerSymbol

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open _root_.D5.S3.Observer.Hilbert.NymanPowerHalfline
open _root_.D5.S3.Observer.Hilbert.NymanPowerSymbol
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
  Law R := ∀ p : ℕ, 2 ≤ p →
    (∀ θ : ℝ, Summable (fun k : ℕ =>
      ‖powerCoeff p (k + 1) * Real.cos ((k + 1 : ℕ) * θ)‖)) ∧
    TendstoUniformly
      (fun N θ => ∑ k ∈ Finset.range N, powerCoeff p (k + 1) * Real.cos ((k + 1 : ℕ) * θ))
      (fun θ => ∑' k : ℕ, powerCoeff p (k + 1) * Real.cos ((k + 1 : ℕ) * θ)) atTop ∧
    ∃ θ ∈ Icc 0 (2 * Real.pi), IsMinOn (symbol p) (Icc 0 (2 * Real.pi)) θ ∧
      IsGreatest {m : ℝ | ∀ N (c : EuclideanSpace ℂ (Fin N)), SupportsPower p N c →
        m * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤ R.readout () N c}
        (symbol p θ)

private def unitVector : EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 (fun _ => 1)

private theorem unit_support : SupportsPower 2 1 unitVector := by
  intro i _
  refine ⟨0, ?_⟩
  fin_cases i
  rfl

private theorem unit_coefficient_energy :
    (∑ i : Fin 1, ‖unitVector i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) = 1 := by
  norm_num [unitVector, Fin.sum_univ_one]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨θ, hθ, _, hN⟩ := (h 2 (by decide)).2.2
  obtain ⟨θ₀, _, hmin, hA⟩ := (power_synthesis_sharp 2 (by decide)).2.2
  have hpos : 0 < symbol 2 θ := by
    have hbase : (1 / 182 : ℝ) ≤ symbol 2 θ₀ :=
      hA.2 fun N c hs => power_synthesis_lower (N := N) (p := 2) (by decide) c hs
    exact (by norm_num : (0 : ℝ) < 1 / 182).trans_le (hbase.trans (hmin hθ))
  have hle := hN.1 1 unitVector unit_support
  change symbol 2 θ * (∑ i : Fin 1, ‖unitVector i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤ 0 at hle
  rw [unit_coefficient_energy, mul_one] at hle
  exact (not_le_of_gt hpos) hle

private theorem observed_difference : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, unitVector, ?_⟩
  change ‖synthesis 1 (0 : EuclideanSpace ℂ (Fin 1))‖ ^ 2 ≠ ‖synthesis 1 unitVector‖ ^ 2
  have hle := power_synthesis_lower (N := 1) (p := 2) (by decide) unitVector unit_support
  rw [unit_coefficient_energy, mul_one] at hle
  simpa using ne_of_lt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 182) hle)

def family : Registration arena (type_of% @power_synthesis_sharp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@power_synthesis_sharp, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@power_synthesis_sharp) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanPowerSymbol.power_synthesis_sharp.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanPowerSymbol.family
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
    owner := `D5.S3.Observer.Hilbert.NymanPowerSymbol
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body", "arg", "arg",
        "fn", "arg", "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanPowerSymbol
