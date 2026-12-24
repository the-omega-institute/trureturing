/- GID: D5/S3/Analytic/WalshVarianceEquality
   generality: G
   mirror-B: D5/B/S3/Analytic/WalshVarianceEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equality in the four-mode Walsh variance bound fixes the posterior score products. -/

import D5.S3.Analytic.WalshVarianceTradeoff

/-! Equality in the weighted score envelope controls the two posterior means. -/

open WalshVarianceTradeoff (score)

namespace WalshVarianceEquality

private theorem equality_nonnegative_product (u y z v : ℝ)
    (hnorm : u ^ 2 + y ^ 2 + z ^ 2 + v ^ 2 ≤ 1) (hp : 0 ≤ u * v)
    (heq : score u y z v = (16 / 9) * v ^ 2 + (40 / 9) * (y ^ 2 + z ^ 2)) :
    (y = 0 ∧ z = 0 ∧ v = 0) ∨
      (u ^ 2 = 3 / 4 ∧ y ^ 2 = 1 / 12 ∧ z ^ 2 = 1 / 12 ∧ v ^ 2 = 1 / 12 ∧ u * v = 3 * y * z) := by
  let s := y ^ 2 + z ^ 2
  let gap := 4 * v ^ 2 + 10 * s - 9 * s * (u + v) ^ 2
  let X := 9 * s * (u * v - (v ^ 2 + s)) ^ 2
  let Y := (s - 2 * v ^ 2) ^ 2
  let Z := 9 * s * (2 * v ^ 2 + s) * (1 - (u ^ 2 + v ^ 2 + s))
  have hs : 0 ≤ s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS : 0 ≤ 1 - (u ^ 2 + v ^ 2 + s) := by dsimp only [s]; linarith only [hnorm]
  have hX : 0 ≤ X := mul_nonneg (mul_nonneg (by norm_num) hs) (sq_nonneg _)
  have hY : 0 ≤ Y := sq_nonneg _
  have hZ : 0 ≤ Z := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hs)
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hs)) hS
  have hcert : (v ^ 2 + s) * gap = X + Y + Z := by dsimp only [gap, X, Y, Z]; ring
  have hcrossEq : 4 * gap + 72 * (u * v) * (y - z) ^ 2 = 0 := by
    have hid : 4 * gap + 72 * (u * v) * (y - z) ^ 2 =
        9 * ((16 / 9) * v ^ 2 + (40 / 9) * (y ^ 2 + z ^ 2) - score u y z v) := by
      dsimp only [gap, s, score]
      ring
    rw [hid, heq, sub_self, mul_zero]
  have hcross0 : 0 ≤ 72 * (u * v) * (y - z) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hp) (sq_nonneg _)
  have hgapLe : gap ≤ 0 := by linarith only [hcrossEq, hcross0]
  have hL := mul_nonpos_of_nonneg_of_nonpos (add_nonneg (sq_nonneg v) hs) hgapLe
  have hY0 : Y = 0 := by linarith only [hcert, hL, hX, hY, hZ]
  have hsV : s = 2 * v ^ 2 := by
    dsimp only [Y] at hY0
    rcases mul_eq_zero.mp (by simpa only [pow_two] using hY0 :
      (s - 2 * v ^ 2) * (s - 2 * v ^ 2) = 0) with h | h <;> linarith only [h]
  by_cases hzS : s = 0
  · left
    have hsum : y ^ 2 + z ^ 2 = 0 := hzS
    exact ⟨by nlinarith only [hsum, sq_nonneg z], by nlinarith only [hsum, sq_nonneg y], by nlinarith only [hsV, hzS]⟩
  · right
    have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hzS)
    have hv2 : 0 < v ^ 2 := by linarith only [hsV, hs']
    have hv0 : v ≠ 0 := by intro h; rw [h, zero_pow (by decide : 2 ≠ 0)] at hv2; exact (lt_irrefl _ hv2)
    have hX0 : X = 0 := by linarith only [hcert, hL, hX, hY, hZ]
    have hZ0 : Z = 0 := by linarith only [hcert, hL, hX, hY, hZ]
    have hpos : 0 < 9 * s := mul_pos (by norm_num) hs'
    have hU0 : (u * v - (v ^ 2 + s)) ^ 2 = 0 := (mul_eq_zero.mp hX0).resolve_left hpos.ne'
    have hUV : u * v = 3 * v ^ 2 := by
      have h0 : u * v - (v ^ 2 + s) = 0 := by nlinarith only [hU0]
      linarith only [h0, hsV]
    have hU : u = 3 * v := by
      apply mul_right_cancel₀ hv0
      rw [hUV]
      ring
    have hunit : u ^ 2 + v ^ 2 + s = 1 := by
      have hcoef : 0 < 9 * s * (2 * v ^ 2 + s) :=
        mul_pos hpos (add_pos_of_nonneg_of_pos (by positivity) hs')
      have hzero : 1 - (u ^ 2 + v ^ 2 + s) = 0 := (mul_eq_zero.mp hZ0).resolve_left hcoef.ne'
      linarith only [hzero]
    have hG : gap = 0 := by
      have hprod : (v ^ 2 + s) * gap = 0 := by rw [hcert, hX0, hY0, hZ0]; ring
      exact (mul_eq_zero.mp hprod).resolve_left
        (add_pos_of_nonneg_of_pos (sq_nonneg _) hs').ne'
    have hYZ : y = z := by
      have hC0 : 72 * (u * v) * (y - z) ^ 2 = 0 := by linarith only [hcrossEq, hG]
      have hC : 0 < 72 * (u * v) := mul_pos (by norm_num) (hUV.symm ▸ mul_pos (by norm_num) hv2)
      have hY0' : (y - z) ^ 2 = 0 := (mul_eq_zero.mp hC0).resolve_left hC.ne'
      nlinarith only [hY0']
    have hV : v ^ 2 = 1 / 12 := by
      rw [hU, hsV] at hunit
      nlinarith only [hunit]
    have hYsq : y ^ 2 = 1 / 12 := by
      dsimp only [s] at hsV
      rw [← hYZ, hV] at hsV
      linarith only [hsV]
    have hZsq : z ^ 2 = 1 / 12 := by rw [← hYZ]; exact hYsq
    refine ⟨?_, hYsq, hZsq, hV, ?_⟩
    · rw [hU]
      nlinarith only [hV]
    · rw [hUV, ← hYZ, hV]
      nlinarith only [hYsq]

private theorem score_eq_iff (u y z v : ℝ) (hnorm : u ^ 2 + y ^ 2 + z ^ 2 + v ^ 2 ≤ 1) :
    score u y z v = (16 / 9) * v ^ 2 + (40 / 9) * (y ^ 2 + z ^ 2) ↔
    (y = 0 ∧ z = 0 ∧ v = 0) ∨
      (u ^ 2 = 3 / 4 ∧ y ^ 2 = 1 / 12 ∧ z ^ 2 = 1 / 12 ∧ v ^ 2 = 1 / 12 ∧ u * v = 3 * y * z) := by
  constructor
  · intro heq
    by_cases hp : 0 ≤ u * v
    · exact equality_nonnegative_product u y z v hnorm hp heq
    · have hnorm' : u ^ 2 + y ^ 2 + (-z) ^ 2 + (-v) ^ 2 ≤ 1 := by simpa only [neg_sq] using hnorm
      have hp' : 0 ≤ u * (-v) := by
        rw [mul_neg]
        exact neg_nonneg.mpr (le_of_not_ge hp)
      have hscore : score u y (-z) (-v) = score u y z v := by unfold score; ring
      have heq' : score u y (-z) (-v) = (16 / 9) * (-v) ^ 2 + (40 / 9) * (y ^ 2 + (-z) ^ 2) := by
        simpa only [hscore, neg_sq] using heq
      simpa only [neg_sq, neg_eq_zero, mul_neg, neg_inj] using
        equality_nonnegative_product u y (-z) (-v) hnorm' hp' heq'
  · intro h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hu, hy, hz, hv, hprod⟩
    · simp [score]
    · calc
        score u y z v = 4 * ((u ^ 2 + v ^ 2) * (y ^ 2 + z ^ 2) + 4 * (u * v) * (y * z)) := by unfold score; ring
        _ = 4 * ((u ^ 2 + v ^ 2) * (y ^ 2 + z ^ 2) + 12 * y ^ 2 * z ^ 2) := by rw [hprod]; ring
        _ = _ := by rw [hu, hy, hz, hv]; norm_num

/-- The equality vectors in the real unit ball are the constant axis and the
signed canonical vectors. Both readout squares and their product are fixed
by the appropriate quadratic coordinate products on this equality set. -/
theorem walsh_variance_equality (u y z v : ℝ)
    (hnorm : u ^ 2 + y ^ 2 + z ^ 2 + v ^ 2 ≤ 1) :
    let productBudget := (16 / 9) * v ^ 2
    let attains := score u y z v = productBudget + (40 / 9) * (y ^ 2 + z ^ 2)
    (attains ↔ (y = 0 ∧ z = 0 ∧ v = 0) ∨
      (u ^ 2 = 3 / 4 ∧ y ^ 2 = 1 / 12 ∧ z ^ 2 = 1 / 12 ∧ v ^ 2 = 1 / 12 ∧
        u * v = 3 * y * z)) ∧
    (attains →
      (2 * (u * y + v * z)) ^ 2 = (16 / 3) * v ^ 2 ∧
      (2 * (u * z + v * y)) ^ 2 = (16 / 3) * v ^ 2 ∧
      (2 * (u * y + v * z)) * (2 * (u * z + v * y)) = (16 / 9) * (u * v)) := by
  have hface := score_eq_iff u y z v hnorm
  refine ⟨hface, ?_⟩
  intro heq
  rcases hface.mp heq with ⟨rfl, rfl, rfl⟩ | ⟨hu, hy, hz, hv, hprod⟩
  · simp
  · refine ⟨?_, ?_, ?_⟩
    · calc
        _ = 4 * (u ^ 2 * y ^ 2 + v ^ 2 * z ^ 2 + 2 * (u * v) * (y * z)) := by ring
        _ = 4 * (u ^ 2 * y ^ 2 + v ^ 2 * z ^ 2 + 6 * y ^ 2 * z ^ 2) := by
          rw [hprod]
          ring
        _ = _ := by rw [hu, hy, hz, hv]; norm_num
    · calc
        _ = 4 * (u ^ 2 * z ^ 2 + v ^ 2 * y ^ 2 + 2 * (u * v) * (y * z)) := by ring
        _ = 4 * (u ^ 2 * z ^ 2 + v ^ 2 * y ^ 2 + 6 * y ^ 2 * z ^ 2) := by
          rw [hprod]
          ring
        _ = _ := by rw [hu, hy, hz, hv]; norm_num
    · calc
        _ = 4 * ((u ^ 2 + v ^ 2) * (y * z) + (u * v) * (y ^ 2 + z ^ 2)) := by ring
        _ = _ := by
          rw [hu, hy, hz, hv, hprod]
          ring

end WalshVarianceEquality
