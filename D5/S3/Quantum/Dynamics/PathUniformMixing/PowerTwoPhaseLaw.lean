/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: []
   utility: none
   digest: A positive finite cyclic law realizes all stretched power-of-two path moments. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Discrete sampling of Kang, arXiv:2609.14463v1, (S10) and Propositions S22–S23.
The ramp is sampled at 2πx/m. For even q its coefficients and the Fourier frequencies
are integers, so one 2π period suffices for the difference moments. -/

open scoped BigOperators ComplexConjugate
open Finset

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.PowerTwoPhaseLaw

noncomputable section

local notation "root" => ZMod.stdAddChar

private theorem root_norm {m : ℕ} [NeZero m] (x : ZMod m) : ‖root x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem root_conj {m : ℕ} [NeZero m] (x : ZMod m) : conj (root x) = root (-x) := by
  have h : root x * root (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hc : root x * conj (root x) = 1 := by
    rw [Complex.mul_conj', root_norm]; norm_num
  have hn : root x ≠ 0 := by
    intro hz
    simp [hz] at hc
  exact mul_left_cancel₀ hn (hc.trans h.symm)

private def wave {m : ℕ} [NeZero m] (d x : ZMod m) : ℝ := (root (d * x)).re

private def zeroMode {m : ℕ} (d : ZMod m) : ℝ := if d = 0 then 1 else 0

private theorem wave_expect {m : ℕ} [NeZero m] (d : ZMod m) :
    (𝔼 x, wave d x) = zeroMode d := by
  by_cases hd : d = 0
  · simp [hd, wave, zeroMode]
  · rw [Fintype.expect_eq_sum_div_card]
    have hs : (∑ x, root (d * x)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hd)
    have hr := congrArg Complex.re hs
    simp only [Complex.re_sum, Complex.zero_re] at hr
    rw [show (∑ x, wave d x) = 0 from hr]
    simp [zeroMode, hd]

private theorem wave_mul {m : ℕ} [NeZero m] (d e x : ZMod m) :
    wave d x * wave e x = (wave (d + e) x + wave (d - e) x) / 2 := by
  unfold wave
  rw [add_mul, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, ← root_conj (e * x)]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private def density {m : ℕ} [NeZero m] (g : ℕ) (c : ℝ) (x : ZMod m) : ℝ :=
  1 - (2 * c) * ∑ j ∈ Icc 1 g, wave ((2 * j : ℕ) : ZMod m) x

private theorem density_expect_mul {m : ℕ} [NeZero m] (g : ℕ) (c : ℝ) (d : ZMod m) :
    (𝔼 x, density g c x * wave d x) =
      zeroMode d - c * ∑ j ∈ Icc 1 g,
        (zeroMode (((2 * j : ℕ) : ZMod m) + d) +
          zeroMode (((2 * j : ℕ) : ZMod m) - d)) := by
  simp only [density, sub_mul, one_mul, mul_assoc, Finset.sum_mul,
    Finset.expect_sub_distrib]
  simp only [← Finset.mul_expect, Finset.expect_sum_comm, wave_expect]
  simp_rw [wave_mul, ← Finset.expect_div, Finset.expect_add_distrib, wave_expect]
  rw [← Finset.sum_div]
  ring

def weight {m : ℕ} [NeZero m] (g : ℕ) (c : ℝ) (x : ZMod m) : ℝ :=
  density g c x / m

private theorem weighted_wave {m : ℕ} [NeZero m] (g : ℕ) (c : ℝ) (d : ZMod m) :
    (∑ x, weight g c x * wave d x) =
      zeroMode d - c * ∑ j ∈ Icc 1 g,
        (zeroMode (((2 * j : ℕ) : ZMod m) + d) +
          zeroMode (((2 * j : ℕ) : ZMod m) - d)) := by
  rw [← density_expect_mul, Fintype.expect_eq_sum_div_card, ZMod.card, Finset.sum_div]
  exact Finset.sum_congr rfl (fun x _ => by unfold weight; ring)

def coefficient (q : ℕ) {n : ℕ} (r : Fin n) : ℤ :=
  (q / 2 : ℕ) - (r.val + 1 : ℤ)

def sampleAngle {m : ℕ} (x : ZMod m) : ℝ := 2 * Real.pi * x.val / m

def phase {m : ℕ} (q : ℕ) {n : ℕ} (x : ZMod m) (r : Fin n) : ℝ :=
  coefficient q r * sampleAngle x

private theorem wave_intCast {m : ℕ} [NeZero m] (d : ℤ) (x : ZMod m) :
    wave (d : ZMod m) x = Real.cos (d * sampleAngle x) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [wave, ← Int.cast_natCast x.val, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((d * (x.val : ℤ) : ℤ) : ℂ) / (m : ℂ)) =
      ((d * sampleAngle x : ℝ) : ℂ) * Complex.I by unfold sampleAngle; push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

private theorem cosine_gap {m : ℕ} [NeZero m] (q : ℕ) {n : ℕ}
    (x : ZMod m) (r s : Fin n) :
    Real.cos (phase q x r - phase q x s) = wave (((s.val : ℤ) - r.val : ℤ) : ZMod m) x := by
  rw [wave_intCast]
  congr 1
  unfold phase coefficient
  push_cast
  ring

private def countHits {m : ℕ} (g : ℕ) (d : ZMod m) : ℕ :=
  ∑ j ∈ Icc 1 g, ((if ((2 * j : ℕ) : ZMod m) + d = 0 then 1 else 0) +
    (if ((2 * j : ℕ) : ZMod m) - d = 0 then 1 else 0))

private theorem weighted_wave_count {m : ℕ} [NeZero m] (g : ℕ) (c : ℝ) (d : ZMod m) :
    (∑ x, weight g c x * wave d x) = zeroMode d - c * countHits g d := by
  rw [weighted_wave]
  congr 2
  unfold countHits
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  unfold zeroMode
  split_ifs <;> norm_num

private theorem cast_zero_iff {m : ℕ} {d : ℤ}
    (hlo : -(m : ℤ) < d) (hhi : d < m) : (d : ZMod m) = 0 ↔ d = 0 := by
  constructor
  · intro hd
    have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd d m).mp hd
    by_cases h : 0 ≤ d
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h hhi hm
    · have hneg := Int.eq_zero_of_dvd_of_nonneg_of_lt (m := -d) (n := (m : ℤ))
        (by omega) (by omega) (Int.dvd_neg.mpr hm)
      omega
  · rintro rfl
    simp

private theorem hits_of_bounded_int {m g : ℕ} (hm : 4 * g < m) (d : ℤ)
    (hlo : -(2 * (g : ℤ)) ≤ d) (hhi : d ≤ 2 * (g : ℤ)) :
    countHits g (d : ZMod m) = if d = 0 then 0 else if d % 2 = 0 then 1 else 0 := by
  have hcast (j : ℕ) (hj : j ∈ Icc 1 g) :
      (((2 * j : ℕ) : ZMod m) + (d : ZMod m) = 0 ↔ 2 * (j : ℤ) + d = 0) ∧
      (((2 * j : ℕ) : ZMod m) - (d : ZMod m) = 0 ↔ 2 * (j : ℤ) - d = 0) := by
    rcases mem_Icc.mp hj with ⟨hj1, hjg⟩
    constructor
    · simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Nat.cast_mul, Nat.cast_ofNat] using
        (cast_zero_iff (m := m) (d := 2 * (j : ℤ) + d) (by omega) (by omega))
    · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Nat.cast_mul, Nat.cast_ofNat] using
        (cast_zero_iff (m := m) (d := 2 * (j : ℤ) - d) (by omega) (by omega))
  unfold countHits
  by_cases hd : d = 0
  · rw [ite_eq_left hd]
    apply Finset.sum_eq_zero
    intro j hj
    have hj1 := (mem_Icc.mp hj).1
    simp only [(hcast j hj).1, (hcast j hj).2]
    split_ifs <;> omega
  rw [ite_eq_right hd]
  by_cases he : d % 2 = 0
  · rw [ite_eq_left he]
    let j := ((if 0 ≤ d then d else -d).toNat) / 2
    have hj : j ∈ Icc 1 g := by
      unfold j
      split <;> (apply mem_Icc.mpr; omega)
    have hsign : d = 2 * (j : ℤ) ∨ d = -(2 * (j : ℤ)) := by
      unfold j
      split <;> omega
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp only [(hcast j hj).1, (hcast j hj).2]
      split_ifs <;> omega
    · intro k hk hkj
      simp only [(hcast k hk).1, (hcast k hk).2]
      split_ifs <;> omega
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [(hcast j hj).1, (hcast j hj).2]
    split_ifs <;> omega

private theorem weight_mass {m g : ℕ} [NeZero m] (hm : 4 * g < m) (c : ℝ) :
    (∑ x : ZMod m, weight g c x) = 1 := by
  have h := weighted_wave_count (m := m) g c 0
  rw [show (0 : ZMod m) = ((0 : ℤ) : ZMod m) by simp,
    hits_of_bounded_int hm 0 (by omega) (by omega)] at h
  simpa [wave, zeroMode] using h

private theorem weight_pos {m g n : ℕ} [NeZero m] (hg : 2 * g = n - 1)
    (hn : 1 < n) {stretch : ℝ} (hstretchOne : 1 < stretch) (hstretchUpper : stretch < (n : ℝ) / ((n : ℝ) - 1))
    (x : ZMod m) : 0 < weight g (stretch / n) x := by
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
  have hgR : 2 * (g : ℝ) = (n : ℝ) - 1 := by
    have h : 2 * g + 1 = n := by omega
    have hR : 2 * (g : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h
    linarith
  have hs : (∑ j ∈ Icc 1 g, wave ((2 * j : ℕ) : ZMod m) x) ≤ (g : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Icc 1 g, (1 : ℝ) := Finset.sum_le_sum (fun j _ => by
        unfold wave
        exact (Complex.re_le_norm _).trans_eq (root_norm _))
      _ = _ := by simp
  have hscale : 0 ≤ 2 * (stretch / (n : ℝ)) := by positivity
  have hb := mul_le_mul_of_nonneg_left hs hscale
  have hstretchMul := (lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mp hstretchUpper
  have hbound : 2 * (stretch / (n : ℝ)) * (g : ℝ) < 1 := by
    rw [show 2 * (stretch / (n : ℝ)) * (g : ℝ) = (stretch * (2 * g)) / (n : ℝ) by ring, hgR]
    exact (div_lt_one (by linarith : 0 < (n : ℝ))).mpr hstretchMul
  unfold weight
  apply div_pos _ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))
  unfold density
  linarith

private theorem moments_of_odd_size {m n g : ℕ} [NeZero m] (hg : 2 * g + 1 = n)
    (hm : 4 * g < m) (q : ℕ) (stretch : ℝ) (r s : Fin n) :
    (∑ x : ZMod m, weight g (stretch / n) x * Real.cos (phase q x r - phase q x s)) =
      if r = s then 1 else stretch * targetMoment r s := by
  let d : ℤ := (s.val : ℤ) - r.val
  have hlo : -(2 * (g : ℤ)) ≤ d := by have := r.isLt; have := s.isLt; dsimp [d]; omega
  have hhi : d ≤ 2 * (g : ℤ) := by have := r.isLt; have := s.isLt; dsimp [d]; omega
  have hz : d = 0 ↔ r = s := by
    rw [Fin.ext_iff]
    dsimp [d]
    omega
  have hp : d % 2 = 0 ↔ r.val % 2 = s.val % 2 := by
    dsimp [d]
    omega
  simp_rw [cosine_gap]
  change (∑ x : ZMod m, weight g (stretch / n) x * wave (d : ZMod m) x) = _
  rw [weighted_wave_count, hits_of_bounded_int hm d hlo hhi]
  simp only [zeroMode, cast_zero_iff (by omega : -(m : ℤ) < d) (by omega : d < m),
    hz, hp, targetMoment]
  split_ifs <;> push_cast <;> ring

/-- Reflection of the one-based label reverses the sign of the coefficient. -/
private theorem coefficient_reflect {q : ℕ} (hq : 2 * (q / 2) = q) (hqpos : 0 < q)
    (r : Fin (q - 1)) : coefficient q r.rev = -coefficient q r := by
  have hr := r.isLt
  change (q / 2 : ℕ) - ((((q - 1) - ((r : ℕ) + 1)) : ℕ) + 1 : ℤ) =
    -((q / 2 : ℕ) - ((r : ℕ) + 1 : ℤ))
  omega

/-- The zero-based middle index has one-based label q / 2. -/
private theorem coefficient_center {q : ℕ} (r : Fin (q - 1)) (hr : r.val + 1 = q / 2) :
    coefficient q r = 0 := by
  unfold coefficient
  omega

private theorem phase_reflect {m q : ℕ} (hq : 2 * (q / 2) = q) (hqpos : 0 < q)
    (x : ZMod m) (r : Fin (q - 1)) : phase q x r.rev = -phase q x r := by
  simp [phase, coefficient_reflect hq hqpos, neg_mul]

private theorem phase_center {m q : ℕ} (x : ZMod m) (r : Fin (q - 1)) (hr : r.val + 1 = q / 2) :
    phase q x r = 0 := by
  simp [phase, coefficient_center r hr]

private theorem phase_reflect_conj {m q : ℕ} (hq : 2 * (q / 2) = q) (hqpos : 0 < q)
    (x : ZMod m) (r : Fin (q - 1)) :
    Complex.exp ((phase q x r.rev : ℂ) * Complex.I) =
      conj (Complex.exp ((phase q x r : ℂ) * Complex.I)) := by
  rw [phase_reflect hq hqpos, ← Complex.exp_conj]
  simp [mul_neg, neg_mul]

/-- Finite cyclic sampling of the stretched power-of-two law of Kang S22–S24. -/
theorem power_two_phase_law {a m : ℕ} [NeZero m] (ha : 2 ≤ a)
    (hm : 2 * (2 ^ a - 1 - 1) < m) {stretch : ℝ}
    (hstretchOne : 1 < stretch) (hstretchUpper : stretch < ((2 ^ a - 1 : ℕ) : ℝ) / (((2 ^ a - 1 : ℕ) : ℝ) - 1)) :
    let q : ℕ := 2 ^ a
    let n := q - 1
    let w : ZMod m → ℝ := weight ((n - 1) / 2) (stretch / n)
    (∀ x, 0 < w x) ∧ (∑ x, w x) = 1 ∧
      (∀ (x : ZMod m) (r : Fin n), r.val + 1 = q / 2 → phase q x r = 0) ∧
      (∀ (x : ZMod m) (r : Fin n), phase q x r.rev = -phase q x r) ∧
      (∀ (x : ZMod m) (r : Fin n),
        Complex.exp ((phase q x r.rev : ℂ) * Complex.I) =
          conj (Complex.exp ((phase q x r : ℂ) * Complex.I))) ∧
      (∀ r s : Fin n,
        (∑ x, w x * Real.cos (phase q x r - phase q x s)) =
          if r = s then 1 else stretch * targetMoment r s) := by
  intro q n w
  have hq : 4 ≤ q := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) ha
  have hqEven : 2 * (q / 2) = q := by
    have he : q = 2 * 2 ^ (a - 1) := by
      dsimp [q]
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  let g := (n - 1) / 2
  have hg : 2 * g + 1 = n := by dsimp [g, n]; omega
  have hmg : 4 * g < m := by
    change 2 * (q - 1 - 1) < m at hm
    dsimp [n] at hg
    omega
  have hn : 1 < n := by dsimp [n]; omega
  exact ⟨weight_pos (by omega : 2 * g = n - 1) hn hstretchOne hstretchUpper, weight_mass hmg _,
    fun x r hr => phase_center x r hr, phase_reflect hqEven (by omega),
    phase_reflect_conj hqEven (by omega), moments_of_odd_size hg hmg q stretch⟩


end

end D5.S3.Quantum.Dynamics.PathUniformMixing.PowerTwoPhaseLaw
