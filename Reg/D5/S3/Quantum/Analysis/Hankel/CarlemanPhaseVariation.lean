import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CarlemanPhaseVariation
import Reg.Support.SingleDependentReadout

/-! Observe the accumulated alias variation as the partition grows. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel
open _root_.Reg.Support
open LeanInformationAudit Set Real
open scoped ENNReal

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CarlemanPhaseVariation

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  SingleDependentReadout.signature (Σ _ : ℝ, ℕ → ℝ) (fun _ => ℕ) (fun _ => ℝ≥0∞)

def actual : Realization signature :=
  realize signature (fun _ p n => phasePartitionScalarVariation p.1 p.2 n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∞) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (ell : ℝ) (t : ℕ → ℝ) (n : ℕ) (_ht : MonotoneOn t (Iic n))
    (_hspan : t n ≤ t 0 + 2 * π),
    R.readout () ⟨ell, t⟩ n ≤ ENNReal.ofReal (1 / 2) ∧
      ((ell = 0 ∨ t n < t 0 + 2 * π) → R.readout () ⟨ell, t⟩ n < ENNReal.ofReal (1 / 2))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 1 (fun _ => 0) 0 (monotone_const.monotoneOn _) (by
    show (0 : ℝ) ≤ 0 + 2 * π
    positivity)
  exact (not_le_of_gt (ENNReal.ofReal_lt_top : ENNReal.ofReal (1 / 2) < ∞)) hbad.1

private theorem phasePartitionScalarVariation_count_witness :
    phasePartitionScalarVariation 1 (fun j => (j : ℝ)) 0 ≠
      phasePartitionScalarVariation 1 (fun j => (j : ℝ)) 1 := by
  have hspec : carlemanSpectrum 1 < carlemanSpectrum 0 := by
    unfold carlemanSpectrum
    simp only [mul_one, mul_zero, cosh_zero, one_pow]
    have hcosh := one_lt_cosh.mpr pi_ne_zero
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hp : 0 < edist (carlemanSpectrum 1) (carlemanSpectrum 0) := by
    exact pos_iff_ne_zero.mpr fun hz => hspec.ne (edist_eq_zero.mp hz)
  let f (j : ℤ) : ℝ≥0∞ := ∑ k ∈ Finset.range 1,
    edist (carlemanSpectrum ((((k + 1 : ℕ) : ℝ) + 2 * π * j) / 1))
      (carlemanSpectrum ((((k : ℕ) : ℝ) + 2 * π * j) / 1))
  have hz : f 0 = edist (carlemanSpectrum 1) (carlemanSpectrum 0) := by
    simp only [f, Finset.sum_range_one, Int.cast_zero, mul_zero, add_zero, Nat.zero_add,
      Nat.cast_one, Nat.cast_zero, div_one]
  have hle : edist (carlemanSpectrum 1) (carlemanSpectrum 0) ≤
      phasePartitionScalarVariation 1 (fun j => (j : ℝ)) 1 := by
    change _ ≤ ∑' j, f j
    rw [← hz]
    exact ENNReal.le_tsum 0
  have hcount0 : phasePartitionScalarVariation 1 (fun j => (j : ℝ)) 0 = 0 := by
    simp only [phasePartitionScalarVariation, Finset.range_zero, Finset.sum_empty, tsum_zero]
  rw [hcount0]
  exact (hp.trans_le hle).ne

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, fun j => (j : ℝ)⟩, 0, 1, ?_⟩
  exact phasePartitionScalarVariation_count_witness

def family : Registration arena (type_of% @carlemanSpectrum_phasePartitionVariation_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨carlemanSpectrum_phasePartitionVariation_le, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@carlemanSpectrum_phasePartitionVariation_le) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.carlemanSpectrum_phasePartitionVariation_le.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CarlemanPhaseVariation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => phasePartitionScalarVariation p.1 p.2 n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CarlemanPhaseVariation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.Hankel.CarlemanPhaseVariation
