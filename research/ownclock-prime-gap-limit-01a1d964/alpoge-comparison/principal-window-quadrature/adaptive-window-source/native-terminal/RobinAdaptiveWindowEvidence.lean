import D5.S3.Weil.Mertens.RobinAdaptiveWindow
import D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow

open Filter Real Set
open scoped Topology
open D5.S3.Weil.Mertens.RobinAdaptiveWindow
open D5.S3.Weil.Mertens.RobinWeightedRamp (R u)
open D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow
open D5.S3.Weil.ZeroSum (IsNontrivialZero)

noncomputable section

def finiteRamp (B x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n *
    max (u x / u (n : ℝ) - 1) 0) -
    u x * (log (log x) + eulerMascheroniConstant) + x

theorem arithmetic_chord_sum_eq {A B : ℝ} (hA : exp 1 ≤ A) (hAB : A ≤ B) :
    windowChordSumFrom (finiteRamp B) A B = windowChordSum A B := by
  apply windowChordSumFrom_eq ((exp_pos 1).trans_le hA) hAB
  intro x hx
  exact (sample_value_eq_sum hA hAB hx).symm

theorem rh_of_frequently_small_arithmetic_chord_windows {α b : ℝ} (hα : 0 < α)
    (hstrip : ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.re ≤ 1 - α) (hb : 1 < b)
    (hsamples : ∀ η : ℝ, 0 < η → ∃ᶠ Y : ℝ in atTop,
      windowChordSumFrom (finiteRamp (Y ^ b)) Y (Y ^ b) ≤ Y ^ η) :
    RiemannHypothesis := by
  apply rh_of_frequently_small_weighted_negative_mass_of_actual_strip hα hstrip hb
  apply frequently_small_weightedNegativeMass_of_frequently_small_windowChordSum hb.le
  intro η hη
  refine ((hsamples η hη).and_eventually (eventually_ge_atTop (exp 1))).mono ?_
  rintro Y ⟨hsmall, hY⟩
  have hY1 : 1 ≤ Y := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hY
  simpa only [arithmetic_chord_sum_eq hY (Real.self_le_rpow_of_one_le hY1 hb.le)] using hsmall

example {A : ℝ} (hA : exp 1 ≤ A) :
    windowChordSumFrom (finiteRamp A) A A = 0 ∧ samplePoints A A = {A} := by
  have h := degenerate_window A ((exp_pos 1).trans_le hA)
  exact ⟨(arithmetic_chord_sum_eq hA le_rfl).trans h.2.1, h.2.2⟩

example {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {j : ℕ}
    (hj : j + 1 < blockCount A B) :
    meshPoint A B j (cellCount A B j) = meshPoint A B (j + 1) 0 :=
  (meshPoint_spec hA hAB (Nat.lt_of_succ_lt hj)).2.2.1.trans
    (meshPoint_spec hA hAB hj).2.1.symm

example : blockCount 3 7 = 2 ∧ blockEnd 3 7 1 = 6 ∧ blockEnd 3 7 2 = 7 := by
  have hcount : blockCount 3 7 = 2 := by
    unfold blockCount
    apply (Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)).2
    constructor
    · apply (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 7 / 3)).2
      norm_num
    · apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 7 / 3)).2
      norm_num
  exact ⟨hcount, by norm_num [blockEnd], by norm_num [blockEnd]⟩

example : blockCount 3 6 = 1 := by
  unfold blockCount
  rw [show (6 : ℝ) / 3 = 2 by norm_num, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

set_option pp.fullNames true
#check @blockCount
#print axioms blockCount
#check @blockEnd
#print axioms blockEnd
#check @stepBound
#print axioms stepBound
#check @cellCount
#print axioms cellCount
#check @meshPoint
#print axioms meshPoint
#check @samplePoints
#print axioms samplePoints
#check @windowChordSum
#print axioms windowChordSum
#check @geometricConstant
#print axioms geometricConstant
#check @blockCount_le
#print axioms blockCount_le
#check @blockEnd_succ
#print axioms blockEnd_succ
#check @meshPoint_spec
#print axioms meshPoint_spec
#check @degenerate_window
#print axioms degenerate_window
#check @meshPoint_mem_samplePoints
#print axioms meshPoint_mem_samplePoints
#check @samplePoints_card
#print axioms samplePoints_card
#check @window_sampling
#print axioms window_sampling
#check @samplePoints_subset
#print axioms samplePoints_subset
#check @sample_value_eq_sum
#print axioms sample_value_eq_sum
#check @windowChordSumFrom
#print axioms windowChordSumFrom
#check @windowChordSumFrom_eq
#print axioms windowChordSumFrom_eq
#check @power_window_sampling
#print axioms power_window_sampling
#check @frequently_small_weightedNegativeMass_of_frequently_small_windowChordSum
#print axioms frequently_small_weightedNegativeMass_of_frequently_small_windowChordSum
#check @arithmetic_chord_sum_eq
#print axioms arithmetic_chord_sum_eq
#check @rh_of_frequently_small_arithmetic_chord_windows
#print axioms rh_of_frequently_small_arithmetic_chord_windows
#check @samplePoints_card_le_log
#print axioms samplePoints_card_le_log
