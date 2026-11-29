/- GID: D5/S1/Recurrence/Asymptotic/McGarveyA135422
   generality: I
   mirror-B: D5/B/S1/Recurrence/Asymptotic/McGarveyA135422
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: McGarvey's OEIS A135422 has the conjectured double-exponential asymptotic. -/

import OmegaBuild.Commands
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The asymptotic of OEIS A135422

The summand at index four gives the dominant Fibonacci power. An integer error estimate
controls the growing tail, and Binet's formula identifies the exact real shift.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S1.Recurrence.Asymptotic.McGarveyA135422

open Filter Finset
open scoped BigOperators Topology

/-- A135422 on the positive indices. The value at zero is auxiliary. -/
def sequence : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      ∑ k ∈ Ico 1 (n + 2), if _hk : k < n + 2 then sequence k ^ Nat.fib (n + 2 - k) else 0
termination_by n => n
decreasing_by omega

/-- The shift in the exponent of the double-exponential equivalent. -/
noncomputable def exponentShift : ℝ :=
  4 + Real.log (Real.sqrt 5 * Real.log Real.goldenRatio / Real.log 4) /
    Real.log Real.goldenRatio

private def term (n k : ℕ) : ℕ := sequence k ^ Nat.fib (n - k)

private def dominant (n : ℕ) : ℕ := 2 ^ (2 * Nat.fib (n - 4))

private def tail (n : ℕ) : ℕ := ∑ k ∈ Ico 7 n, term n k

private theorem recurrence {n : ℕ} (hn : 2 ≤ n) :
    sequence n = ∑ k ∈ Ico 1 n, term n k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [sequence]
  exact Finset.sum_congr rfl fun k hk => by simp [term, (mem_Ico.mp hk).2]

private theorem initial :
    sequence 1 = 1 ∧ sequence 2 = 1 ∧ sequence 3 = 2 ∧ sequence 4 = 4 ∧
      sequence 5 = 8 ∧ sequence 6 = 18 ∧ sequence 7 = 52 ∧ sequence 8 = 232 := by
  have sum_range (m : ℕ) : sequence (m + 2) =
      ∑ j ∈ range (m + 1), term (m + 2) (1 + j) := by
    rw [recurrence (by omega), Finset.sum_Ico_eq_sum_range]
    rw [show m + 2 - 1 = m + 1 by omega]
  have h₁ : sequence 1 = 1 := by rw [sequence]
  have h₂ : sequence 2 = 1 := by
    rw [sum_range 0]
    norm_num [Finset.sum_range_succ, term, h₁, Nat.fib_add_two]
  have h₃ : sequence 3 = 2 := by
    rw [sum_range 1]
    norm_num [Finset.sum_range_succ, term, h₁, h₂, Nat.fib_add_two]
  have h₄ : sequence 4 = 4 := by
    rw [sum_range 2]
    norm_num [Finset.sum_range_succ, term, h₁, h₂, h₃, Nat.fib_add_two]
  have h₅ : sequence 5 = 8 := by
    rw [sum_range 3]
    norm_num [Finset.sum_range_succ, term, h₁, h₂, h₃, h₄, Nat.fib_add_two]
  have h₆ : sequence 6 = 18 := by
    rw [sum_range 4]
    norm_num [Finset.sum_range_succ, term, h₁, h₂, h₃, h₄, h₅, Nat.fib_add_two]
  have h₇ : sequence 7 = 52 := by
    rw [sum_range 5]
    norm_num [Finset.sum_range_succ, term, h₁, h₂, h₃, h₄, h₅, h₆, Nat.fib_add_two]
  have h₈ : sequence 8 = 232 := by
    rw [sum_range 6]
    norm_num [Finset.sum_range_succ, term, h₁, h₂, h₃, h₄, h₅, h₆, h₇, Nat.fib_add_two]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

private theorem split {n : ℕ} (hn : 9 ≤ n) :
    sequence n = 2 + term n 3 + dominant n + term n 5 + term n 6 + tail n := by
  rw [recurrence (by omega), ← sum_Ico_consecutive (term n)
    (show 1 ≤ 7 by decide) (show 7 ≤ n by omega)]
  rw [sum_Ico_succ_top (a := 1) (b := 6) (by decide),
    sum_Ico_succ_top (a := 1) (b := 5) (by decide),
    sum_Ico_succ_top (a := 1) (b := 4) (by decide),
    sum_Ico_succ_top (a := 1) (b := 3) (by decide),
    sum_Ico_succ_top (a := 1) (b := 2) (by decide),
    sum_Ico_succ_top (a := 1) (b := 1) (by decide)]
  have hfour : term n 4 = dominant n := by
    rw [term, initial.2.2.2.1, dominant, pow_mul]
    norm_num
  rw [hfour]
  simp [term, tail, initial.1, initial.2.1]

private theorem fixedExponents {n : ℕ} (hn : 9 ≤ n) :
    Nat.fib (n - 3) + Nat.fib (n - 6) = 2 * Nat.fib (n - 4) ∧
    3 * Nat.fib (n - 5) + Nat.fib (n - 8) = 2 * Nat.fib (n - 4) ∧
    5 * Nat.fib (n - 6) + Nat.fib (n - 9) = 2 * Nat.fib (n - 4) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 9 := ⟨n - 9, by omega⟩
  change Nat.fib (r + 6) + Nat.fib (r + 3) = 2 * Nat.fib (r + 5) ∧
    3 * Nat.fib (r + 4) + Nat.fib (r + 1) = 2 * Nat.fib (r + 5) ∧
    5 * Nat.fib (r + 3) + Nat.fib r = 2 * Nat.fib (r + 5)
  have h₂ := Nat.fib_add_two (n := r)
  have h₃ := Nat.fib_add_two (n := r + 1)
  have h₄ := Nat.fib_add_two (n := r + 2)
  have h₅ := Nat.fib_add_two (n := r + 3)
  have h₆ := Nat.fib_add_two (n := r + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₃ h₄ h₅ h₆
  exact ⟨by omega, by omega, by omega⟩

private theorem scaledPower {x b e t h : ℕ} (hx : x ≤ 2 ^ b) (he : t + b * e ≤ h) :
    2 ^ t * x ^ e ≤ 2 ^ h := by
  calc
    2 ^ t * x ^ e ≤ 2 ^ t * (2 ^ b) ^ e :=
      Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) hx _)
    _ = 2 ^ (t + b * e) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ h := pow_le_pow_right₀ (by decide) he

private theorem prefixBounds {n : ℕ} (hn : 9 ≤ n) :
    2 ^ Nat.fib (n - 6) * term n 3 ≤ dominant n ∧
    2 ^ Nat.fib (n - 8) * term n 5 ≤ dominant n ∧
    2 ^ Nat.fib (n - 9) * term n 6 ≤ dominant n := by
  obtain ⟨h₃, h₅, h₆⟩ := fixedExponents hn
  refine ⟨?_, ?_, ?_⟩
  · unfold term dominant
    exact scaledPower (b := 1) (by rw [initial.2.2.1]; decide) (by omega)
  · unfold term dominant
    exact scaledPower (b := 3) (by rw [initial.2.2.2.2.1]; decide) (by omega)
  · unfold term dominant
    exact scaledPower (b := 5) (by rw [initial.2.2.2.2.2.1]; decide) (by omega)

private theorem fib_product {u v : ℕ} (hu : 2 ≤ u) (hv : 1 ≤ v) :
    Nat.fib (u + v - 2) ≤ Nat.fib u * Nat.fib v := by
  by_cases hv₁ : v = 1
  · subst v
    simpa using Nat.fib_mono (show u + 1 - 2 ≤ u by omega)
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, v = j + 2 := ⟨v - 2, by omega⟩
    have ha := Nat.fib_add (u - 1) j
    rw [show u - 1 + j + 1 = u + (j + 2) - 2 by omega,
      show u - 1 + 1 = u by omega] at ha
    rw [ha, Nat.fib_add_two, Nat.mul_add]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.fib_mono (Nat.sub_le _ _))) _

private theorem exponentGap {p q : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) :
    2 * Nat.fib (p + q - 4) + (2 * Nat.fib p + 2) * Nat.fib q ≤
      2 * Nat.fib (p + q) := by
  have ha := Nat.fib_add p (q - 1)
  rw [show p + (q - 1) + 1 = p + q by omega, show q - 1 + 1 = q by omega,
    Nat.fib_add_one (n := p) (by omega)] at ha
  by_cases hp₃ : p = 3
  · subst p
    rw [show 3 + q - 4 = q - 1 by omega]
    have hthree : Nat.fib 3 = 2 := by decide
    simp only [hthree, Nat.reduceSub, Nat.fib_two, Nat.reduceAdd, Nat.reduceMul] at ha ⊢
    omega
  · have hrec := Nat.fib_add_two (n := p - 3)
    rw [show p - 3 + 2 = p - 1 by omega, show p - 3 + 1 = p - 2 by omega] at hrec
    have hf : 1 ≤ Nat.fib (p - 3) := Nat.fib_pos.mpr (by omega)
    have hm := Nat.mul_le_mul_right (Nat.fib q)
      (show Nat.fib (p - 2) + 1 ≤ Nat.fib (p - 1) by omega)
    have hb := fib_product (u := p - 2) (v := q) (by omega) hq
    rw [show p - 2 + q - 2 = p + q - 4 by omega] at hb
    have hc := Nat.zero_le (Nat.fib p * Nat.fib (q - 1))
    nlinarith only [ha, hm, hb, hc]

private theorem tailScaled {n : ℕ} (hn : 9 ≤ n)
    (ih : ∀ k, 7 ≤ k → k < n → sequence k ≤ 4 * dominant k) :
    2 ^ Nat.fib (n - 8) * tail n ≤ 2 * dominant n := by
  let f := Nat.fib (n - 8)
  have hcount : (Ico 7 n).card ≤ 2 ^ (f + 1) := by
    rw [Nat.card_Ico]
    have hbase := Nat.le_fib_add_one (n - 8)
    have hpow := (n - 8).lt_two_pow_self
    have hexp : (2 : ℕ) ^ (n - 8) ≤ 2 ^ (f + 1) :=
      pow_le_pow_right₀ (by decide) hbase
    omega
  have hsum : 2 ^ (2 * f) * tail n ≤ 2 ^ (f + 1) * dominant n := by
    calc
      2 ^ (2 * f) * tail n = ∑ k ∈ Ico 7 n, 2 ^ (2 * f) * term n k := by
        rw [tail, Finset.mul_sum]
      _ ≤ ∑ _k ∈ Ico 7 n, dominant n := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hk₇, hkn⟩ := mem_Ico.mp hk
        have hg := exponentGap (p := k - 4) (q := n - k) (by omega) (by omega)
        rw [show k - 4 + (n - k) = n - 4 by omega,
          show n - 4 - 4 = n - 8 by omega] at hg
        apply scaledPower (b := 2 * Nat.fib (k - 4) + 2)
        · simpa [dominant, pow_add, mul_comm] using ih k hk₇ hkn
        · exact hg
      _ ≤ 2 ^ (f + 1) * dominant n := by
        simpa [nsmul_eq_mul] using Nat.mul_le_mul_right (dominant n) hcount
  have hcancel : (2 ^ f * tail n) * 2 ^ f ≤ (2 * dominant n) * 2 ^ f := by
    calc
      (2 ^ f * tail n) * 2 ^ f = 2 ^ (2 * f) * tail n := by
        rw [two_mul f, pow_add]
        ac_rfl
      _ ≤ 2 ^ (f + 1) * dominant n := hsum
      _ = (2 * dominant n) * 2 ^ f := by
        rw [pow_add, pow_one]
        ac_rfl
  exact Nat.le_of_mul_le_mul_right hcancel (by positivity)

private theorem growth {n : ℕ} (hn : 7 ≤ n) : sequence n ≤ 4 * dominant n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn₉ : 9 ≤ n
      · have htail := tailScaled hn₉ (fun k hk hkn => ih k hkn hk)
        obtain ⟨h₃, h₅, h₆⟩ := prefixBounds hn₉
        have hpow {k lo : ℕ} (hk : lo ≤ k) : (2 : ℕ) ^ lo ≤ 2 ^ k :=
          pow_le_pow_right₀ (by decide) hk
        have h₃' : 4 * term n 3 ≤ dominant n :=
          (Nat.mul_le_mul_right _ (hpow (lo := 2)
            (Nat.fib_mono (show 3 ≤ n - 6 by omega)))).trans h₃
        have h₅' : 2 * term n 5 ≤ dominant n :=
          (Nat.mul_le_mul_right _ (hpow (lo := 1)
            (Nat.fib_pos.mpr (by omega)))).trans h₅
        have h₆' : term n 6 ≤ dominant n := by
          simpa using (Nat.mul_le_mul_right (term n 6)
            (hpow (lo := 0) (Nat.zero_le _))).trans h₆
        have htail' : 2 * tail n ≤ 2 * dominant n :=
          (Nat.mul_le_mul_right _ (hpow (lo := 1)
            (Nat.fib_pos.mpr (by omega)))).trans htail
        have hsize : 8 ≤ dominant n := by
          unfold dominant
          have hf : 5 ≤ Nat.fib (n - 4) := Nat.fib_mono (show 5 ≤ n - 4 by omega)
          exact hpow (lo := 3) (by omega)
        rw [split hn₉]
        omega
      · have he : n = 7 ∨ n = 8 := by omega
        rcases he with rfl | rfl
        · rw [initial.2.2.2.2.2.2.1]; decide
        · rw [initial.2.2.2.2.2.2.2]; decide

private theorem scaledError {n : ℕ} (hn : 9 ≤ n) :
    dominant n ≤ sequence n ∧
    2 ^ Nat.fib (n - 9) * sequence n ≤ 2 ^ Nat.fib (n - 9) * dominant n + 7 * dominant n := by
  obtain ⟨h₃, h₅, h₆⟩ := prefixBounds hn
  have htail := tailScaled hn (fun _ hk _ => growth hk)
  let f := Nat.fib (n - 9)
  have hm {k : ℕ} (hk : n - 9 ≤ k) : (2 : ℕ) ^ f ≤ 2 ^ Nat.fib k :=
    pow_le_pow_right₀ (by decide) (Nat.fib_mono hk)
  have ha : 2 ^ f * 2 ≤ 2 * dominant n := by
    have hf : f ≤ Nat.fib (n - 4) := Nat.fib_mono (by omega)
    have hpow : (2 : ℕ) ^ f ≤ dominant n :=
      pow_le_pow_right₀ (by decide) (show f ≤ 2 * Nat.fib (n - 4) by omega)
    simpa only [Nat.mul_comm 2 (dominant n)] using Nat.mul_le_mul_right 2 hpow
  have hb := (Nat.mul_le_mul_right (term n 3) (hm (show n - 9 ≤ n - 6 by omega))).trans h₃
  have hc := (Nat.mul_le_mul_right (term n 5) (hm (show n - 9 ≤ n - 8 by omega))).trans h₅
  have hd := (Nat.mul_le_mul_right (tail n) (hm (show n - 9 ≤ n - 8 by omega))).trans htail
  rw [split hn]
  refine ⟨by omega, ?_⟩
  change 2 ^ f * (2 + term n 3 + dominant n + term n 5 + term n 6 + tail n) ≤ _
  simp only [Nat.mul_add]
  change 2 ^ f * term n 6 ≤ dominant n at h₆
  change _ ≤ 2 ^ f * dominant n + 7 * dominant n
  omega

private theorem dominantLimit :
    Tendsto (fun n : ℕ => (sequence n : ℝ) / (dominant n : ℝ)) atTop (𝓝 1) := by
  have hf : Tendsto Nat.fib atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn using Nat.le_fib_self hn
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)).comp
    (hf.comp (tendsto_sub_atTop_nat 9))
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hp
  have hu : Tendsto (fun n : ℕ => 1 + 7 * ((2 : ℝ) ^ Nat.fib (n - 9))⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using tendsto_const_nhds.add (hi.const_mul (7 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (9 : ℕ)] with n hn
    have hd : 0 < (dominant n : ℝ) := by unfold dominant; positivity
    apply (le_div_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast (scaledError hn).1
  · filter_upwards [eventually_ge_atTop (9 : ℕ)] with n hn
    have hd : 0 < (dominant n : ℝ) := by unfold dominant; positivity
    have hp₀ : 0 < (2 : ℝ) ^ Nat.fib (n - 9) := by positivity
    have he : (2 : ℝ) ^ Nat.fib (n - 9) * (sequence n : ℝ) ≤
        (2 : ℝ) ^ Nat.fib (n - 9) * (dominant n : ℝ) + 7 * (dominant n : ℝ) := by
      exact_mod_cast (scaledError hn).2
    apply (div_le_iff₀ hd).mpr
    apply (mul_le_mul_iff_of_pos_left hp₀).mp
    calc
      (2 : ℝ) ^ Nat.fib (n - 9) * (sequence n : ℝ) ≤
          (2 : ℝ) ^ Nat.fib (n - 9) * (dominant n : ℝ) + 7 * (dominant n : ℝ) := he
      _ = (2 : ℝ) ^ Nat.fib (n - 9) *
          ((1 + 7 * ((2 : ℝ) ^ Nat.fib (n - 9))⁻¹) * (dominant n : ℝ)) := by
        field_simp [hp₀.ne']

private theorem numeratorRatio {n : ℕ} (hn : 4 ≤ n) :
    Real.goldenRatio ^ (Real.goldenRatio ^ ((n : ℝ) - exponentShift)) /
        (dominant n : ℝ) =
      (4 : ℝ) ^ (Real.goldenConj ^ (n - 4) / Real.sqrt 5) := by
  let φ := Real.goldenRatio
  let s := Real.sqrt 5
  let x := s * Real.log φ / Real.log 4
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hl : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hl₄ : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hs : 0 < s := by dsimp [s]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hshift : φ ^ ((4 : ℝ) - exponentShift) = x⁻¹ := by
    rw [Real.rpow_def_of_pos hφ]
    have hexp : Real.log φ * ((4 : ℝ) - exponentShift) = -Real.log x := by
      change Real.log φ * (4 - (4 + Real.log x / Real.log φ)) = -Real.log x
      field_simp [hl.ne']
      ring
    rw [hexp, Real.exp_neg, Real.exp_log hx]
  have hc : (n : ℝ) - exponentShift = ((n - 4 : ℕ) : ℝ) + (4 - exponentShift) := by
    rw [Nat.cast_sub hn]
    ring
  have hi : Real.log φ * φ ^ ((n : ℝ) - exponentShift) =
      Real.log (4 : ℝ) * φ ^ (n - 4) / s := by
    rw [hc, Real.rpow_add hφ, Real.rpow_natCast, hshift]
    dsimp [x]
    field_simp [hs.ne', hl.ne', hl₄.ne']
  have hd : (dominant n : ℝ) = (4 : ℝ) ^ (Nat.fib (n - 4) : ℝ) := by
    rw [dominant, Nat.cast_pow, pow_mul, Real.rpow_natCast]
    norm_num
  change φ ^ (φ ^ ((n : ℝ) - exponentShift)) / _ = _
  rw [hd, Real.rpow_def_of_pos hφ, hi]
  rw [Real.rpow_def_of_pos (show (0 : ℝ) < 4 by norm_num),
    Real.rpow_def_of_pos (show (0 : ℝ) < 4 by norm_num), ← Real.exp_sub]
  apply congrArg Real.exp
  rw [Real.coe_fib_eq]
  change Real.log (4 : ℝ) * φ ^ (n - 4) / s -
      Real.log (4 : ℝ) * ((φ ^ (n - 4) - Real.goldenConj ^ (n - 4)) / s) =
    Real.log (4 : ℝ) * (Real.goldenConj ^ (n - 4) / s)
  ring

/-- McGarvey's OEIS A135422 conjecture with its shift specified exactly. -/
theorem result :
    Tendsto (fun n : ℕ => Real.goldenRatio ^ (Real.goldenRatio ^ ((n : ℝ) - exponentShift)) /
      (sequence n : ℝ)) atTop (𝓝 1) := by
  have hb : |Real.goldenConj| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans (by norm_num)⟩
  have he : Tendsto (fun n : ℕ => Real.goldenConj ^ (n - 4) / Real.sqrt 5) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb).comp
      (tendsto_sub_atTop_nat 4)).div_const (Real.sqrt 5)
  have hc : ContinuousAt (fun x : ℝ => (4 : ℝ) ^ x) 0 :=
    Real.continuousAt_const_rpow (by norm_num)
  have hmain : Tendsto (fun n : ℕ => Real.goldenRatio ^
      (Real.goldenRatio ^ ((n : ℝ) - exponentShift)) / (dominant n : ℝ)) atTop (𝓝 1) := by
    have h := hc.tendsto.comp he
    simp only [Function.comp_def, Real.rpow_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn using (numeratorRatio hn).symm
  have h := hmain.div dominantLimit (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at h
  refine h.congr ?_
  intro n
  have hd : (dominant n : ℝ) ≠ 0 := by unfold dominant; positivity
  simpa only [Pi.div_apply] using
    (div_div_div_cancel_right₀ (a := Real.goldenRatio ^
      (Real.goldenRatio ^ ((n : ℝ) - exponentShift))) (b := (sequence n : ℝ)) hd)

end D5.S1.Recurrence.Asymptotic.McGarveyA135422
