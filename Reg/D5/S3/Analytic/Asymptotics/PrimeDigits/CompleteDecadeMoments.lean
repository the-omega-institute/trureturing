import D5.S3.Analytic.Asymptotics.PrimeDigits.CompleteDecadeMoments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Hyman

namespace Reg.D5.S3.Analytic.Asymptotics.PrimeDigits.CompleteDecadeMoments

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ p => weight p.1 p.2) (fun e => nomatch e)

def zeroWeight : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    let count := R.readout () ()
    ∀ {d : ℕ}, 1 ≤ d → d ≤ 9 → ∀ k : ℕ,
      (∫ t in Ico (1 : ℝ) ((10 : ℝ)^k), count (d, t) - 1 / 9) = 0 ∧
      (∫ t in Ico (1 : ℝ) ((10 : ℝ)^k), (count (d, t) - 1 / 9) * Real.log t) =
        ((10 : ℝ)^k - 1) * centeredLogCoefficient d

private theorem zero_rejected : ¬ arena.Law zeroWeight := by
  intro h
  have hm := (h (d := 1) (by decide) (by decide) 1).1
  change (∫ _t in Ico (1 : ℝ) (10^1), (0 : ℝ) - 1 / 9) = 0 at hm
  norm_num [MeasureTheory.integral_const, Real.volume_Ico] at hm

private theorem weight_depends : weight 1 (1 : ℝ) ≠ weight 1 2 := by
  have hu : (1 : ℝ) ∈ digitSet 1 := mem_iUnion.mpr ⟨0, by norm_num [cell]⟩
  have hv : (2 : ℝ) ∉ digitSet 1 := by
    intro hd
    obtain ⟨j, hj⟩ := mem_iUnion.mp hd
    have hdec := cell_subset_decade (d := 1) (by decide) (by decide) j hj
    have hj0 : j = 0 := by
      rcases lt_trichotomy j 0 with h | h | h
      · have hb : (10 : ℝ) ^ (j+1) ≤ (10 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num only [zpow_zero, zpow_one] at hb
        linarith [hdec.2]
      · exact h
      · have hb : (10 : ℝ) ^ (1 : ℤ) ≤ (10 : ℝ) ^ j :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num only [zpow_zero, zpow_one] at hb
        linarith [hdec.1]
    rw [hj0] at hj
    norm_num [cell] at hj
  simp [weight, hu, hv]

def evidence : Registration arena (type_of% @centered_complete_decade_log_moment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨centered_complete_decade_log_moment, zeroWeight, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroWeight zero_rejected
  dependence := by
    intro role
    cases role
    change ∃ (_ : Unit) (x y : ℕ × ℝ), weight x.1 x.2 ≠ weight y.1 y.2
    exact ⟨(), (1, 1), (1, 2), weight_depends⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centered_complete_decade_log_moment) (Realization signature) Unit Unit where
  unitName :=
    `Hyman.centered_complete_decade_log_moment.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.PrimeDigits.CompleteDecadeMoments.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => weight p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.PrimeDigits.CompleteDecadeMoments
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
end Reg.D5.S3.Analytic.Asymptotics.PrimeDigits.CompleteDecadeMoments
