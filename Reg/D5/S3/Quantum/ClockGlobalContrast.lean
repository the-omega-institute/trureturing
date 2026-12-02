import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.ClockGlobalContrast
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Source registration of the squared contrast at a prescribed period. -/

namespace Reg.D5.S3.Quantum.ClockGlobalContrast

open _root_.D5.S3.Quantum.ClockGlobalContrast
open _root_.D5.S3.Quantum.ClockPeriodReduction (returnPhase)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Σ _ : Fintype ι, DecidableEq ι)
    (fun p => Matrix p.1 p.1 ℂ) (fun _ => ℝ)

def actual : Realization signature.{u} :=
  realize signature (fun _ p Q =>
    letI : Fintype p.1 := p.2.1
    letI : DecidableEq p.1 := p.2.2
    (Q ^ 2).trace.re) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [ft : Fintype ι] [de : DecidableEq ι]
    (e : ι → ℝ) (T : ℝ) (_hT : 0 < T),
    IsGreatest {x : ℝ | ∃ Q : Matrix ι ι ℂ,
      Admissible e T Q ∧ R.readout () ⟨ι, ft, de⟩ Q = x}
      (optimalContrast e T)

private abbrev ResonantIndex := ULift.{u} (Fin 2)

private def resonantEnergy (i : ResonantIndex.{u}) : ℝ := i.down.val

/-- The two distinct angular energies have equal return phase at a positive period.
The constant readout fails the attainment clause at that period. -/
private theorem rejected_at_resonance :
    returnPhase resonantEnergy.{u} (2 * Real.pi) (⟨0⟩ : ResonantIndex.{u}) =
      returnPhase resonantEnergy.{u} (2 * Real.pi) (⟨1⟩ : ResonantIndex.{u}) ∧
    ¬ IsGreatest {x : ℝ | ∃ Q : Matrix (ResonantIndex.{u}) (ResonantIndex.{u}) ℂ,
      Admissible resonantEnergy.{u} (2 * Real.pi) Q ∧ (-1 : ℝ) = x}
      (optimalContrast resonantEnergy.{u} (2 * Real.pi)) := by
  constructor
  · have hzero : resonantEnergy (⟨0⟩ : ResonantIndex.{u}) = 0 := by
      change ((0 : ℕ) : ℝ) = 0
      simp
    have hone : resonantEnergy (⟨1⟩ : ResonantIndex.{u}) = 1 := by
      change ((1 : ℕ) : ℝ) = 1
      simp
    simp only [returnPhase, hzero, hone, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zero, zero_mul, mul_one, Complex.exp_zero]
    rw [show (-Complex.I) * (2 * (Real.pi : ℂ)) = -(2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  · intro h
    obtain ⟨_, _, hReadout⟩ := h.1
    have hNonnegative : 0 ≤ optimalContrast resonantEnergy.{u} (2 * Real.pi) := by
      unfold optimalContrast
      exact Finset.sum_nonneg fun _ _ => by positivity
    exact (not_le_of_gt (by norm_num : (-1 : ℝ) < 0)) (hNonnegative.trans_eq hReadout.symm)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact (rejected_at_resonance.{u}).2 (h resonantEnergy.{u} (2 * Real.pi) (by positivity))

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ResonantIndex.{u}, inferInstance, inferInstance⟩, 0, 1, ?_⟩
  change ((0 : Matrix (ResonantIndex.{u}) (ResonantIndex.{u}) ℂ) ^ 2).trace.re ≠
    ((1 : Matrix (ResonantIndex.{u}) (ResonantIndex.{u}) ℂ) ^ 2).trace.re
  norm_num [Matrix.trace_one, Fintype.card_ulift]

def family : Registration arena.{u} (type_of% @isGreatest_trace_sq.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨isGreatest_trace_sq, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isGreatest_trace_sq.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `D5.S3.Quantum.ClockGlobalContrast.isGreatest_trace_sq.information_unit
  realizationName := `Reg.D5.S3.Quantum.ClockGlobalContrast.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p Q =>
    letI : Fintype p.1 := p.2.1
    letI : DecidableEq p.1 := p.2.2
    (Q ^ 2).trace.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.ClockGlobalContrast
    definition := none
    -- The reader captures the Fintype and DecidableEq dictionaries used by the readout.
    coordinates := #[0]
    readouts := #[{
      -- Telescope, IsGreatest set, predicate, witness, right conjunct, left side of equality.
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms family
#print axioms registration

end
end Reg.D5.S3.Quantum.ClockGlobalContrast
