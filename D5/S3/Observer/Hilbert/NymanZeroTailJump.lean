/- GID: D5/S3/Observer/Hilbert/NymanZeroTailJump
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanZeroTailJump
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: The zero-tail reciprocal staircase controls complete divisor jumps. -/

import D5.S3.Observer.Hilbert.NymanGramLower
import Mathlib.Order.SuccPred.IntervalSucc

/-! The balanced reciprocal staircase gives a complete jump-energy estimate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanZeroTailJump

private theorem adjacentSquare (j : ℝ) (hj : 1 < j) (a b : ℂ) :
    2 * (‖a‖ ^ 2 / (j * (j + 1)) + ‖b‖ ^ 2 / (j * (j - 1))) -
      ‖a - b‖ ^ 2 / j ^ 2 =
    ‖((j - 1 : ℝ) : ℂ) * a + ((j + 1 : ℝ) : ℂ) * b‖ ^ 2 /
      (j ^ 2 * (j ^ 2 - 1)) := by
  have hj0 : j ≠ 0 := by linarith
  have hj1 : j - 1 ≠ 0 := by linarith
  have hjp : j + 1 ≠ 0 := by linarith
  rw [show j ^ 2 - 1 = (j - 1) * (j + 1) by ring]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hj0, hj1, hjp]
  ring

private noncomputable def cellWeight (B : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖B n‖ ^ 2 / ((n : ℝ) * ((n : ℝ) + 1))

private noncomputable def jumpWeight (B : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖B (n + 1) - B n‖ ^ 2 / ((n : ℝ) + 1) ^ 2

private theorem jumpWeight_le (B : ℕ → ℂ) (hB : B 0 = 0) (n : ℕ) :
    jumpWeight B n ≤ 2 * (cellWeight B (n + 1) + cellWeight B n) := by
  cases n with
  | zero =>
    simp [jumpWeight, cellWeight, hB]
    linarith
  | succ n =>
    have hj : 1 < ((n + 1 : ℕ) : ℝ) + 1 := by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hid := adjacentSquare (((n + 1 : ℕ) : ℝ) + 1) hj (B (n + 1 + 1)) (B (n + 1))
    have hd : 0 ≤ ‖((((n + 1 : ℕ) : ℝ) + 1 - 1 : ℝ) : ℂ) * B (n + 1 + 1) +
        ((((n + 1 : ℕ) : ℝ) + 1 + 1 : ℝ) : ℂ) * B (n + 1)‖ ^ 2 /
        ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 - 1)) := by
      refine div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ?_)
      nlinarith
    push_cast at hid hd
    simp only [add_sub_cancel_right] at hid hd
    rw [mul_comm (↑n + 1 + 1 : ℝ) (↑n + 1)] at hid
    simp only [jumpWeight, cellWeight, Nat.cast_add, Nat.cast_one]
    linarith only [hid, hd]

open Finset in
private theorem jumpWeight_tsum_le (B : ℕ → ℂ) (hB : B 0 = 0) (hE : Summable (cellWeight B)) :
    Summable (jumpWeight B) ∧ (∑' n, jumpWeight B n) ≤ 4 * ∑' n, cellWeight B n := by
  have hshift : Summable fun n => cellWeight B (n + 1) := (summable_nat_add_iff 1).2 hE
  have hzero : cellWeight B 0 = 0 := by simp [cellWeight]
  have hts : (∑' n, cellWeight B (n + 1)) = ∑' n, cellWeight B n := by
    have h := hE.sum_add_tsum_nat_add 1
    simpa [hzero] using h
  constructor
  · exact (hshift.add hE).mul_left 2 |>.of_nonneg_of_le
      (fun n => by unfold jumpWeight; positivity) (jumpWeight_le B hB)
  · have hdom := (hshift.add hE).mul_left 2
    have hnonneg : ∀ n, 0 ≤ jumpWeight B n := fun n => by unfold jumpWeight; positivity
    have hjump := hdom.of_nonneg_of_le hnonneg (jumpWeight_le B hB)
    calc
      (∑' n, jumpWeight B n) ≤ ∑' n, 2 * (cellWeight B (n + 1) + cellWeight B n) :=
        hjump.tsum_le_tsum (jumpWeight_le B hB) hdom
      _ = 4 * ∑' n, cellWeight B n := by rw [tsum_mul_left, hshift.tsum_add hE, hts]; ring

open Set MeasureTheory
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective (floorMoment cell_identity)
open D5.S3.Observer.Hilbert.NymanTailCentering (tailMoment)
open D5.S3.Observer.Hilbert.NymanGramLower (energy reciprocalSynthesis reciprocal_energy)

private def cellInterval (n : ℕ) : Set ℝ := Ioo (n : ℝ) ((n : ℝ) + 1)
private theorem inv_square_cell_integral (m : ℕ) (hm : 0 < m) :
    (∫ u : ℝ in cellInterval m, 1 / u ^ 2) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  unfold cellInterval
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hder : ∀ u ∈ uIcc (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt (fun x : ℝ => -x⁻¹) (1 / u ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : 0 < u := hmR.trans_le hu.1
    convert (hasDerivAt_inv hu0.ne').neg using 1
    simp [one_div]
  have hcont : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (uIcc (m : ℝ) ((m : ℝ) + 1)) := by
    apply continuousOn_const.div (continuous_id.pow 2).continuousOn
    intro x hx
    rw [uIcc_of_le hle] at hx
    exact pow_ne_zero 2 (hmR.trans_le hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (hcont.intervalIntegrable)]
  field_simp
  ring

private theorem zero_tail_cell_energy (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (hzero : tailMoment N c = 0) (m : ℕ) (hm : 0 < m) :
    (∫ u : ℝ in cellInterval m, energy N c u) = cellWeight (floorMoment N c) m := by
  have heq : EqOn (fun u : ℝ => energy N c u)
      (fun u : ℝ => ‖floorMoment N c m‖ ^ 2 * (1 / u ^ 2)) (cellInterval m) := by
    intro u hu
    have hu0 : 0 < u := lt_of_le_of_lt (Nat.cast_nonneg m) hu.1
    have hf := cell_identity N c m (x := u⁻¹) (by simpa using hu.1.le)
      (by simpa using hu.2)
    rw [hzero, zero_div, zero_sub] at hf
    unfold energy reciprocalSynthesis
    dsimp only
    rw [hf, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0,
      div_pow, div_eq_mul_inv, one_div]
  rw [setIntegral_congr_fun (show MeasurableSet (cellInterval m) from measurableSet_Ioo) heq,
    integral_const_mul, inv_square_cell_integral m hm]
  simp [cellWeight, div_eq_mul_inv]

private theorem floorMoment_zero (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    floorMoment N c 0 = 0 := by
  simp [floorMoment]

private theorem zero_tail_cell_zero (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (hzero : tailMoment N c = 0) :
    (∫ u : ℝ in cellInterval 0, energy N c u) = 0 := by
  have heq : EqOn (energy N c) (fun _ : ℝ => (0 : ℝ)) (cellInterval 0) := by
    intro u hu
    have hf := cell_identity N c 0 (x := u⁻¹) (by simpa using hu.1.le)
      (by simpa using hu.2)
    rw [hzero, zero_div, floorMoment_zero, sub_zero] at hf
    unfold energy reciprocalSynthesis
    rw [hf]
    simp
  rw [setIntegral_congr_fun
    (show MeasurableSet (cellInterval 0) from measurableSet_Ioo) heq]
  simp

private theorem zero_tail_staircase_energy (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (hzero : tailMoment N c = 0) :
    HasSum (cellWeight (floorMoment N c)) (‖synthesis N c‖ ^ 2) := by
  let cells (m : ℕ) := Ioc (m : ℝ) ((m : ℝ) + 1)
  have hf : Monotone (fun m : ℕ => (m : ℝ)) := Nat.mono_cast
  have hunbounded : ¬ BddAbove (range fun m : ℕ => (m : ℝ)) := by
    rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact (not_lt_of_ge (hb (mem_range_self n))) hn
  have hcover : (⋃ m, cells m) = Ioi (0 : ℝ) := by
    simpa only [cells, Nat.succ_eq_succ, Nat.succ_eq_add_one, Nat.cast_add,
      Nat.cast_one, Nat.bot_eq_zero, Nat.cast_zero] using
      (iUnion_Ioc_map_succ_eq_Ioi
        (f := fun m : ℕ => (m : ℝ)) (fun m => by
          simpa only [Nat.bot_eq_zero, Nat.cast_zero] using
            (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))) hunbounded)
  have hdisjoint : Pairwise (fun i j => Disjoint (cells i) (cells j)) := by
    simpa only [cells, Function.onFun, Nat.succ_eq_succ, Nat.succ_eq_add_one, Nat.cast_add,
      Nat.cast_one] using
      hf.pairwise_disjoint_on_Ioc_succ
  have hrec := reciprocal_energy N c
  have hint : IntegrableOn (energy N c) (⋃ m, cells m) := by
    rw [hcover]
    exact hrec.1
  have hs := hasSum_integral_iUnion (s := cells) (fun m => measurableSet_Ioc) hdisjoint hint
  rw [hcover, hrec.2] at hs
  convert hs using 1
  funext m
  rw [show (∫ u : ℝ in cells m, energy N c u) =
      ∫ u : ℝ in cellInterval m, energy N c u from integral_Ioc_eq_integral_Ioo]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cellWeight, zero_tail_cell_zero N c hzero]
  · exact (zero_tail_cell_energy N c hzero m hm).symm

private theorem floorMoment_sub_floorMoment (N : ℕ)
    (c : EuclideanSpace ℂ (Fin N)) (j : ℕ) :
    floorMoment N c (j + 1) - floorMoment N c j =
      ∑ i : Fin N, if i.val + 1 ∣ j + 1 then c i else 0 := by
  classical
  rw [floorMoment, floorMoment, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val + 1 ∣ j + 1
  · rw [ite_eq_left h, Nat.succ_div_of_dvd h, Nat.cast_add, Nat.cast_one]
    ring
  · rw [ite_eq_right h, Nat.succ_div_of_not_dvd h, sub_self]

/-- The squared norm of the divisor jump at index `j + 1`, weighted by `(j + 1)⁻²`. -/
noncomputable def divisorJumpEnergy (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (j : ℕ) : ℝ :=
  ‖∑ i : Fin N, if i.val + 1 ∣ j + 1 then c i else 0‖ ^ 2 / ((j : ℝ) + 1) ^ 2

/-- A zero reciprocal moment bounds the complete divisor-jump energy by four
times the squared synthesis norm on the positive half-line. -/
theorem zero_tail_jump_energy (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (hzero : tailMoment N c = 0) :
    Summable (divisorJumpEnergy N c) ∧
      (∑' j, divisorJumpEnergy N c j) ≤ 4 * ‖synthesis N c‖ ^ 2 := by
  have hE := zero_tail_staircase_energy N c hzero
  have hs := jumpWeight_tsum_le (floorMoment N c) (floorMoment_zero N c) hE.summable
  have hfun : jumpWeight (floorMoment N c) = divisorJumpEnergy N c := by
    funext j
    simp only [jumpWeight, divisorJumpEnergy, floorMoment_sub_floorMoment]
  rwa [hfun, hE.tsum_eq] at hs

open D5.S3.Observer.Hilbert.NymanGramLower
  (weightedJumps weightedCoefficients weighted_recovery_norm_le)

/-- For a zero-tail residual, the weighted coefficient energy is bounded by
four times the squared harmonic sum times the actual synthesis energy. -/
theorem zero_tail_weighted_gram_lower (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (hzero : tailMoment N c = 0) :
    (∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2) ≤
      4 * (harmonic N : ℝ) ^ 2 * ‖synthesis N c‖ ^ 2 := by
  have hjump := zero_tail_jump_energy N c hzero
  have hterm (i : Fin N) : ‖weightedJumps c i‖ ^ 2 = divisorJumpEnergy N c i.val := by
    change ‖(floorMoment N c (i.val + 1) - floorMoment N c i.val) /
      ((i.val + 1 : ℕ) : ℂ)‖ ^ 2 = _
    rw [norm_div, Complex.norm_natCast, div_pow, Nat.cast_add, Nat.cast_one,
      floorMoment_sub_floorMoment, divisorJumpEnergy]
  have hprefix : ‖weightedJumps c‖ ^ 2 ≤ ∑' j, divisorJumpEnergy N c j := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range]
    exact hjump.1.sum_le_tsum _ (fun j _ => by unfold divisorJumpEnergy; positivity)
  have hnorm : ‖weightedJumps c‖ ≤ 2 * ‖synthesis N c‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hprefix.trans hjump.2
  have hH : 0 ≤ (harmonic N : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_nonneg fun i _ => by positivity
  have h := (weighted_recovery_norm_le c).trans (mul_le_mul_of_nonneg_left hnorm hH)
  calc
    _ = ‖weightedCoefficients c‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
    _ ≤ ((harmonic N : ℝ) * (2 * ‖synthesis N c‖)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    _ = _ := by ring

end D5.S3.Observer.Hilbert.NymanZeroTailJump
