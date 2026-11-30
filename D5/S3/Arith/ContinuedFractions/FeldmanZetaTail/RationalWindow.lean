/- GID: D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow
   generality: I
   mirror-B: D5/B/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rational bounds determine the floor of Feldman's third complete quotient. -/

import D5.S3.Arith.ContinuedFractions.FeldmanZetaTail.TailBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The floor of Feldman's third complete quotient

For `t = 2N + 1` and `N ≥ 2`, the two rational bounds pin the complete
quotient to one integer interval. See [Feldman, §6.3(1)](https://arxiv.org/html/2607.04077v1#S6.I2.i1).
-/

namespace D5.S3.Arith.ContinuedFractions.FeldmanZetaTail

/-- The square of the continued-fraction Möbius map for real `t` and `x`.
For positive integer `t` and real `x > 1`, the positive square root has initial digits
`0, t, 2t`, with `x` as the third complete quotient. -/
noncomputable def mobSq (t x : ℝ) : ℝ := ((1 + 2 * t * x) / (t + (2 * t ^ 2 + 1) * x)) ^ 2

private noncomputable def mob (t x : ℝ) : ℝ := (1 + 2 * t * x) / (t + (2 * t ^ 2 + 1) * x)

private theorem mob_pos {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : 0 < mob t x := by
  unfold mob
  positivity

private theorem mobSq_strictAnti {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x < y) :
    mobSq t y < mobSq t x := by
  have hy := hx.trans hxy.le
  change mob t y ^ 2 < mob t x ^ 2
  apply (sq_lt_sq₀ (mob_pos ht hy).le (mob_pos ht hx).le).2
  unfold mob
  have hxDen : 0 < t + (2 * t ^ 2 + 1) * x := by positivity
  have hyDen : 0 < t + (2 * t ^ 2 + 1) * y := by positivity
  apply (div_lt_div_iff₀ hyDen hxDen).2
  nlinarith only [hxy]

private theorem upper_lt_mobSq {t : ℝ} (ht : 5 ≤ t) : upper t < mobSq t (6 * t / 19) := by
  have ht0 : 0 < t := by linarith
  let y := t ^ 2
  have hy : 25 ≤ y := by dsimp [y]; nlinarith only [ht, sq_nonneg (t - 5)]
  let z := y - 25
  have hz : 0 ≤ z := sub_nonneg.mpr hy
  have htDen : 0 < t + (2 * t ^ 2 + 1) * (6 * t / 19) := by positivity
  have hyDen : 0 < 12 * y + 25 := by dsimp [y]; positivity
  have hMob : mobSq t (6 * t / 19) = ((12 * y + 19) / (t * (12 * y + 25))) ^ 2 := by
    unfold mobSq
    congr 1
    dsimp [y]
    field_simp
    ring
  have hClear : (mobSq t (6 * t / 19) - upper t) * (15 * y ^ 5 * (12 * y + 25) ^ 2) =
      10695 * y ^ 3 - 93467 * y ^ 2 - 588925 * y - 714375 := by
    rw [hMob]
    dsimp [y, upper, lower]
    field_simp
    ring
  -- Expanding at the minimum y = 25 gives positive coefficients.
  have hPoly : 0 < 10695 * y ^ 3 - 93467 * y ^ 2 - 588925 * y - 714375 := by
    calc
      0 < 93255000 + 14790850 * z + 708658 * z ^ 2 + 10695 * z ^ 3 := by positivity
      _ = _ := by dsimp [z]; ring
  have hDen : 0 < 15 * y ^ 5 * (12 * y + 25) ^ 2 := by dsimp [y]; positivity
  have hProd : 0 < (mobSq t (6 * t / 19) - upper t) * (15 * y ^ 5 * (12 * y + 25) ^ 2) :=
    hClear.symm ▸ hPoly
  exact sub_pos.mp (pos_of_mul_pos_left hProd hDen.le)

private theorem mobSq_lt_lower {t : ℝ} (ht : 5 ≤ t) :
    mobSq t (6 * t / 19 + 2 / t) < lower t := by
  have ht0 : 0 < t := by linarith
  let y := t ^ 2
  have hy : 25 ≤ y := by dsimp [y]; nlinarith only [ht, sq_nonneg (t - 5)]
  let z := y - 25
  have hz : 0 ≤ z := sub_nonneg.mpr hy
  have htDen : 0 < t + (2 * t ^ 2 + 1) * (6 * t / 19 + 2 / t) := by positivity
  have hyDen : 0 < 12 * y ^ 2 + 101 * y + 38 := by dsimp [y]; positivity
  have hMob : mobSq t (6 * t / 19 + 2 / t) =
      (t * (12 * y + 95) / (12 * y ^ 2 + 101 * y + 38)) ^ 2 := by
    unfold mobSq
    congr 1
    dsimp [y]
    field_simp
    ring
  have hClear : (lower t - mobSq t (6 * t / 19 + 2 / t)) *
      (3 * y ^ 4 * (12 * y ^ 2 + 101 * y + 38) ^ 2) =
      2193 * y ^ 4 - 16049 * y ^ 3 - 295103 * y ^ 2 - 227848 * y - 44764 := by
    rw [hMob]
    dsimp [y, lower]
    field_simp
    ring
  have hPoly : 0 < 2193 * y ^ 4 - 16049 * y ^ 3 - 295103 * y ^ 2 - 227848 * y - 44764 := by
    calc
      0 < 415694661 + 91987627 * z + 6724972 * z ^ 2 + 203251 * z ^ 3 + 2193 * z ^ 4 := by
        positivity
      _ = _ := by dsimp [z]; ring
  have hDen : 0 < 3 * y ^ 4 * (12 * y ^ 2 + 101 * y + 38) ^ 2 := by dsimp [y]; positivity
  have hProd : 0 < (lower t - mobSq t (6 * t / 19 + 2 / t)) *
      (3 * y ^ 4 * (12 * y ^ 2 + 101 * y + 38) ^ 2) := hClear.symm ▸ hPoly
  exact sub_pos.mp (pos_of_mul_pos_left hProd hDen.le)

private theorem exists_mobSq_between {t a b r : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hra : r < mobSq t a) (hbr : mobSq t b < r) :
    ∃ x : ℝ, a < x ∧ x < b ∧ r = mobSq t x := by
  have hr : 0 ≤ r := (sq_nonneg (mob t b)).trans hbr.le
  let s := Real.sqrt r
  have hs : 0 ≤ s := Real.sqrt_nonneg r
  have hsSq : s ^ 2 = r := Real.sq_sqrt hr
  have hsa : s < mob t a := by
    apply (sq_lt_sq₀ hs (mob_pos ht ha).le).1
    rwa [hsSq]
  have hbs : mob t b < s := by
    apply (sq_lt_sq₀ (mob_pos ht hb).le hs).1
    rwa [hsSq]
  have haDen : 0 < t + (2 * t ^ 2 + 1) * a := by positivity
  have hbDen : 0 < t + (2 * t ^ 2 + 1) * b := by positivity
  have hbSlope : 2 * t / (2 * t ^ 2 + 1) < mob t b := by
    unfold mob
    have h : 0 < 2 * t ^ 2 + 1 := by positivity
    apply (div_lt_div_iff₀ h hbDen).2
    ring_nf
    linarith
  let d := (2 * t ^ 2 + 1) * s - 2 * t
  have hd : 0 < d := by
    apply sub_pos.mpr
    have h : 0 < 2 * t ^ 2 + 1 := by positivity
    rw [mul_comm (2 * t ^ 2 + 1) s]
    exact (div_lt_iff₀ h).mp (hbSlope.trans hbs)
  let x := (1 - t * s) / d
  have hax : a < x := by
    apply (lt_div_iff₀ hd).2
    dsimp [d]
    unfold mob at hsa
    nlinarith only [(lt_div_iff₀ haDen).mp hsa]
  have hxb : x < b := by
    apply (div_lt_iff₀ hd).2
    dsimp [d]
    unfold mob at hbs
    nlinarith only [(div_lt_iff₀ hbDen).mp hbs]
  have hxDen : 0 < t + (2 * t ^ 2 + 1) * x := by
    have hx := ha.trans hax.le
    positivity
  have hEq : mob t x = s := by
    unfold mob
    apply (div_eq_iff (ne_of_gt hxDen)).2
    have hxMul : x * d = 1 - t * s := div_mul_cancel₀ _ (ne_of_gt hd)
    dsimp [d] at hxMul
    linear_combination -hxMul
  refine ⟨x, hax, hxb, ?_⟩
  change r = mob t x ^ 2
  rw [hEq, hsSq]

-- This residue inequality keeps the upper endpoint below the next integer.
private theorem remainder_gap (N : ℕ) (hN : 2 ≤ N) (hN4 : N ≠ 4) :
    38 ≤ (2 * N + 1) * (19 - (12 * N + 6) % 19) := by
  by_cases hLarge : 19 ≤ N
  · have ht : 38 ≤ 2 * N + 1 := by omega
    have hm : 1 ≤ 19 - (12 * N + 6) % 19 := by omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul ht hm
  · have hSmall : N ≤ 18 := by omega
    interval_cases N <;> first | contradiction | decide

/-- For Feldman's interval at every `N ≥ 2`, the third complete quotient
is greater than one and its floor is the predicted natural quotient.
See arXiv:2607.04077v1, §6.3(1). -/
theorem floor_window (N : ℕ) (hN : 2 ≤ N) {r : ℝ}
    (hr : lower (2 * (N : ℝ) + 1) < r ∧ r < upper (2 * (N : ℝ) + 1)) :
    ∃ x : ℝ, 1 < x ∧ r = mobSq (2 * (N : ℝ) + 1) x ∧
      ⌊x⌋ = (((12 * N + 6) / 19 : ℕ) : ℤ) := by
  let t : ℝ := 2 * (N : ℝ) + 1
  let a : ℝ := 6 * t / 19
  have ht : 5 ≤ t := by
    dsimp [t]
    exact_mod_cast (show 5 ≤ 2 * N + 1 by omega)
  have ht0 : 0 < t := by linarith
  have ha : 1 < a := by dsimp [a]; linarith
  have hb : 0 ≤ a + 2 / t := by
    have : 0 ≤ a := by linarith
    positivity
  obtain ⟨x, hax, hxb, hxEq⟩ := exists_mobSq_between ht0 (by linarith) hb
    (hr.2.trans (upper_lt_mobSq ht)) ((mobSq_lt_lower ht).trans hr.1)
  refine ⟨x, ha.trans hax, hxEq, Int.floor_eq_iff.mpr ?_⟩
  let k : ℕ := (12 * N + 6) / 19
  let m : ℕ := (12 * N + 6) % 19
  change ((k : ℤ) : ℝ) ≤ x ∧ x < ((k : ℤ) : ℝ) + 1
  rw [Int.cast_natCast]
  have hdecomp : (m : ℝ) + 19 * (k : ℝ) = 12 * (N : ℝ) + 6 := by
    exact_mod_cast Nat.mod_add_div (12 * N + 6) 19
  have haEq : a = (k : ℝ) + (m : ℝ) / 19 := by
    dsimp [a, t]
    linarith only [hdecomp]
  constructor
  · apply le_of_lt
    calc
      (k : ℝ) ≤ a := by rw [haEq]; exact le_add_of_nonneg_right (by positivity)
      _ < x := hax
  · by_cases hN4 : N = 4
    · subst N
      have hThree : mobSq 9 3 < lower 9 := by norm_num [mobSq, lower]
      have hrLower := hr.1
      norm_num at hrLower
      have hrMob : r = mobSq 9 x := by
        norm_num [t] at hxEq
        exact hxEq
      have hxThree : x < 3 := by
        by_contra! hx
        have hrThree : mobSq 9 3 < mobSq 9 x := by
          calc
            mobSq 9 3 < lower 9 := hThree
            _ < r := hrLower
            _ = mobSq 9 x := hrMob
        rcases eq_or_lt_of_le hx with hx | hx
        · subst x
          exact (lt_irrefl _ hrThree)
        · exact hrThree.not_gt (mobSq_strictAnti (by norm_num) (by norm_num) hx)
      norm_num [k]
      exact hxThree
    · have hm : m ≤ 19 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
      have hGapNat := remainder_gap N hN hN4
      have hGap : (38 : ℝ) ≤ t * (19 - (m : ℝ)) := by
        have hCast : (38 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) * ((19 - m : ℕ) : ℝ) := by
          exact_mod_cast hGapNat
        simpa only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub hm]
          using hCast
      have hWidth : 2 / t ≤ (19 - (m : ℝ)) / 19 := by
        apply (div_le_div_iff₀ ht0 (by norm_num : (0 : ℝ) < 19)).2
        nlinarith only [hGap]
      exact hxb.trans_le (by rw [haEq]; linarith only [hWidth])

end D5.S3.Arith.ContinuedFractions.FeldmanZetaTail
