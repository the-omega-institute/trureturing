import D5.S3.Weil.Mertens.IntegratedExplicit.PrimeCounts.PrimeCountingSecants
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open Set MeasureTheory Real Filter LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit
open scoped Topology

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PrimeCounts.PrimeCountingSecants

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ => Nat.primeCounting) (fun e => nomatch e)

def quadratic : Realization signature :=
  realize signature (fun _ _ n => n ^ 2) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    let count := R.readout () ()
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(count ⌊x⌋₊ : ℝ) - (∫ t in (2 : ℝ)..x, 1 / log t)| ≤
      C * x ^ (3 / 4 : ℝ)

private theorem quadratic_rejected : ¬ arena.Law quadratic := by
  rintro ⟨C, hC, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 4)
  have hn₂ : (2 : ℝ) ≤ n := by linarith
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hi : (∫ t in (2 : ℝ)..(n : ℝ), 1 / log t) ≤ 2 * (n : ℝ) := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / log t) (uIcc 2 (n : ℝ)) := by
      intro t ht
      rw [uIcc_of_le hn₂] at ht
      have ht₀ : t ≠ 0 := by linarith [ht.1]
      have hl := (Real.log_pos (show 1 < t by linarith [ht.1])).ne'
      fun_prop
    calc
      _ ≤ ∫ _t in (2 : ℝ)..(n : ℝ), (2 : ℝ) := by
        apply intervalIntegral.integral_mono_on hn₂ hcont.intervalIntegrable intervalIntegrable_const
        intro t ht
        have hl : (1 / 2 : ℝ) < log t :=
          (show (1 / 2 : ℝ) < log 2 by linarith [Real.log_two_gt_d9]).trans_le
            (Real.log_le_log (by norm_num) ht.1)
        exact (div_le_iff₀ (by linarith)).2 (by linarith)
      _ ≤ _ := by simp [intervalIntegral.integral_const, smul_eq_mul]; linarith
  have hp : (n : ℝ) ^ (3 / 4 : ℝ) ≤ n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by linarith)
        (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hb := h n hn₂
  change |((⌊(n : ℝ)⌋₊ ^ 2 : ℕ) : ℝ) - _| ≤ _ at hb
  rw [Nat.floor_natCast, Nat.cast_pow] at hb
  have hd := (le_abs_self ((n : ℝ)^2 - (∫ t in (2 : ℝ)..(n : ℝ), 1 / log t))).trans hb
  have hh := mul_le_mul_of_nonneg_left hp hC
  nlinarith only [hi, hd, hh, mul_pos (show (0 : ℝ) < n by linarith)
    (show 0 < (n : ℝ) - (C + 2) by linarith)]

def evidence : Registration arena (type_of% @primeCounting_sub_logIntegral_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨primeCounting_sub_logIntegral_bound, quadratic, quadratic_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual quadratic quadratic_rejected
  dependence := by
    intro role
    cases role
    change ∃ (_ : Unit) (x y : ℕ), Nat.primeCounting x ≠ Nat.primeCounting y
    exact ⟨(), 1, 2, by decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@primeCounting_sub_logIntegral_bound) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Mertens.IntegratedExplicit.primeCounting_sub_logIntegral_bound.__information_unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PrimeCounts.PrimeCountingSecants.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Nat.primeCounting) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PrimeCounts.PrimeCountingSecants
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PrimeCounts.PrimeCountingSecants
