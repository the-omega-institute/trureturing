/- GID: D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict one-bit moment comparison and signed endpoint projection weights. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Polynomial inequalities for the finite proof of the Wu endpoint. -/

namespace WuEndpointFiniteArithmetic

private theorem bernoulli_moment_polynomial_gap {s v : ℝ} (hv : 0 ≤ v) (hvs : v ≤ s) :
    (14 / 3) * s ^ 4 * v ^ 2 ≤
      s ^ 2 * (s + 3 * v) ^ 4 - (s ^ 2 + 4 * s * v + (4 / 9) * v ^ 2) ^ 3 := by
  have hs : 0 ≤ s := hv.trans hvs
  have hdiff : 0 ≤ s - v := sub_nonneg.mpr hvs
  have hsq : 0 ≤ s ^ 2 - v ^ 2 := by
    calc
      0 ≤ (s - v) * (s + v) := mul_nonneg hdiff (add_nonneg hs hv)
      _ = s ^ 2 - v ^ 2 := by ring
  calc
    _ ≤
        (14 / 3) * s ^ 4 * v ^ 2 + (100 / 3) * s ^ 3 * v ^ 3 +
        (41273 / 729) * s ^ 2 * v ^ 4 + (64 / 27) * s * v ^ 4 * (s - v) +
        (64 / 729) * v ^ 4 * (s ^ 2 - v ^ 2) := by
      have h₂ : 0 ≤ (100 / 3 : ℝ) * s ^ 3 * v ^ 3 :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs _)) (pow_nonneg hv _)
      have h₃ : 0 ≤ (41273 / 729 : ℝ) * s ^ 2 * v ^ 4 :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs _)) (pow_nonneg hv _)
      have h₄ : 0 ≤ (64 / 27 : ℝ) * s * v ^ 4 * (s - v) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) (pow_nonneg hv _)) hdiff
      have h₅ : 0 ≤ (64 / 729 : ℝ) * v ^ 4 * (s ^ 2 - v ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hv _)) hsq
      exact le_trans (le_add_of_nonneg_right h₂)
        (le_trans (le_add_of_nonneg_right h₃)
          (le_trans (le_add_of_nonneg_right h₄) (le_add_of_nonneg_right h₅)))
    _ = _ := by ring

private theorem bernoulli_moment_gap {a b : ℝ} (hleft : -a ≤ b) (hright : b ≤ a) :
    (14 / 3) * (a ^ 2) ^ 4 * (b ^ 2) ^ 2 ≤
      (a ^ 3 + 3 * a * b ^ 2) ^ 4 -
        (a ^ 4 + 4 * a ^ 2 * b ^ 2 + (4 / 9) * b ^ 4) ^ 3 := by
  have hb : b ^ 2 ≤ a ^ 2 := by
    apply sub_nonneg.mp
    calc
      0 ≤ (a - b) * (a + b) :=
        mul_nonneg (sub_nonneg.mpr hright) (by linarith only [hleft])
      _ = a ^ 2 - b ^ 2 := by ring
  calc
    _ ≤ (a ^ 2) ^ 2 * (a ^ 2 + 3 * b ^ 2) ^ 4 -
        ((a ^ 2) ^ 2 + 4 * a ^ 2 * b ^ 2 + (4 / 9) * (b ^ 2) ^ 2) ^ 3 :=
      bernoulli_moment_polynomial_gap (sq_nonneg b) hb
    _ = _ := by ring

/-- The output mean quartic cubed is bounded by the input mean cubic to the fourth power. -/
theorem bernoulli_moment_le {a b : ℝ} (hleft : -a ≤ b) (hright : b ≤ a) :
    (a ^ 4 + 4 * a ^ 2 * b ^ 2 + (4 / 9) * b ^ 4) ^ 3 ≤
      (a ^ 3 + 3 * a * b ^ 2) ^ 4 := by
  have h : 0 ≤ (14 / 3 : ℝ) * (a ^ 2) ^ 4 * (b ^ 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (sq_nonneg a) 4))
      (pow_nonneg (sq_nonneg b) 2)
  exact sub_nonneg.mp (h.trans (bernoulli_moment_gap hleft hright))

/-- The polynomial comparison is strict when the two centered coordinates differ. -/
theorem bernoulli_moment_lt {a b : ℝ} (hleft : -a ≤ b) (hright : b ≤ a) (hb : b ≠ 0) :
    (a ^ 4 + 4 * a ^ 2 * b ^ 2 + (4 / 9) * b ^ 4) ^ 3 <
      (a ^ 3 + 3 * a * b ^ 2) ^ 4 := by
  have ha_nonneg : 0 ≤ a := by linarith only [hleft, hright]
  have ha : 0 < a := by
    refine lt_of_le_of_ne ha_nonneg (fun h => hb ?_)
    have ha_zero : a = 0 := h.symm
    linarith only [hleft, hright, ha_zero]
  have h : 0 < (14 / 3 : ℝ) * (a ^ 2) ^ 4 * (b ^ 2) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos (pow_pos ha 2) 4))
      (pow_pos (sq_pos_of_ne_zero hb) 2)
  exact sub_pos.mp (h.trans_le (bernoulli_moment_gap hleft hright))

private theorem bernoulli_noise_coordinates {lam : ℝ} (hLam : lam ^ 2 = 2 / 3) (x y : ℝ) :
    let a := (x + y) / 2
    let b := (x - y) / 2
    (((1 + lam) / 2 * x + (1 - lam) / 2 * y) ^ 4 +
        ((1 - lam) / 2 * x + (1 + lam) / 2 * y) ^ 4) / 2 =
        a ^ 4 + 4 * a ^ 2 * b ^ 2 + (4 / 9) * b ^ 4 ∧
      (x ^ 3 + y ^ 3) / 2 = a ^ 3 + 3 * a * b ^ 2 := by
  let a := (x + y) / 2
  let b := (x - y) / 2
  change _ = a ^ 4 + 4 * a ^ 2 * b ^ 2 + (4 / 9) * b ^ 4 ∧
    _ = a ^ 3 + 3 * a * b ^ 2
  have hout : ((a + lam * b) ^ 4 + (a - lam * b) ^ 4) / 2 =
      a ^ 4 + 4 * a ^ 2 * b ^ 2 + (4 / 9) * b ^ 4 := by
    calc
      _ = a ^ 4 + 6 * a ^ 2 * lam ^ 2 * b ^ 2 + (lam ^ 2) ^ 2 * b ^ 4 := by ring
      _ = _ := by rw [hLam]; ring
  have h₀ : (1 + lam) / 2 * x + (1 - lam) / 2 * y = a + lam * b := by
    dsimp [a, b]
    ring
  have h₁ : (1 - lam) / 2 * x + (1 + lam) / 2 * y = a - lam * b := by
    dsimp [a, b]
    ring
  refine ⟨?_, ?_⟩
  · rw [h₀, h₁, hout]
  · dsimp [a, b]
    ring

/-- The one-bit endpoint in the original nonnegative input coordinates. The diagonal
coefficient of this noise is `(1 + lam) / 2`, and the off-diagonal one is `(1 - lam) / 2`. -/
theorem bernoulli_noise_moment_le {lam x y : ℝ}
    (hLam : lam ^ 2 = 2 / 3) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((((1 + lam) / 2 * x + (1 - lam) / 2 * y) ^ 4 +
        ((1 - lam) / 2 * x + (1 + lam) / 2 * y) ^ 4) / 2) ^ 3 ≤
      ((x ^ 3 + y ^ 3) / 2) ^ 4 := by
  obtain ⟨hout, hin⟩ := bernoulli_noise_coordinates hLam x y
  rw [hout, hin]
  refine bernoulli_moment_le (a := (x + y) / 2) (b := (x - y) / 2) ?_ ?_
  · linarith only [hx]
  · linarith only [hy]

/-- The one-bit endpoint is strict for unequal nonnegative input coordinates. -/
theorem bernoulli_noise_moment_lt {lam x y : ℝ}
    (hLam : lam ^ 2 = 2 / 3) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    ((((1 + lam) / 2 * x + (1 - lam) / 2 * y) ^ 4 +
        ((1 - lam) / 2 * x + (1 + lam) / 2 * y) ^ 4) / 2) ^ 3 <
      ((x ^ 3 + y ^ 3) / 2) ^ 4 := by
  obtain ⟨hout, hin⟩ := bernoulli_noise_coordinates hLam x y
  rw [hout, hin]
  refine bernoulli_moment_lt (a := (x + y) / 2) (b := (x - y) / 2) ?_ ?_ ?_
  · linarith only [hx]
  · linarith only [hy]
  · intro h
    exact hxy (by linarith only [h])

/-- The coefficient bound for the trace of a rank-one projection against the noise of a
rank-two projection, given the two frame estimates and the twirl. -/
theorem rank_one_rank_two_weighted_le {α β f₀ f₁ f₂ f₃ f₄ : ℝ}
    (hβ : 0 ≤ β) (horder : β ≤ α) (hunit : α + β = 1)
    (h₀ : f₀ ≤ 1) (h₁ : f₀ + f₁ ≤ 4)
    (htail : 1 ≤ f₃ + f₄) (hf₄ : 0 ≤ f₄) (htotal : f₀ + f₁ + f₂ + f₃ + f₄ = 8) :
    α ^ 4 * f₀ + α ^ 3 * β * f₁ + α ^ 2 * β ^ 2 * f₂ +
      α * β ^ 3 * f₃ + β ^ 4 * f₄ ≤ α := by
  have hα : 0 ≤ α := hβ.trans horder
  have hgap : 0 ≤ α - β := sub_nonneg.mpr horder
  have h₂ : f₀ + f₁ + f₂ ≤ 7 := by linarith only [htail, htotal]
  have h₃ : f₀ + f₁ + f₂ + f₃ ≤ 8 := by linarith only [hf₄, htotal]
  have hc₀ := mul_nonneg (pow_nonneg hα 3) hgap
  have hc₁ := mul_nonneg (mul_nonneg (pow_nonneg hα 2) hβ) hgap
  have hc₂ := mul_nonneg (mul_nonneg hα (pow_nonneg hβ 2)) hgap
  have hc₃ := mul_nonneg (pow_nonneg hβ 3) hgap
  calc
    α ^ 4 * f₀ + α ^ 3 * β * f₁ + α ^ 2 * β ^ 2 * f₂ +
        α * β ^ 3 * f₃ + β ^ 4 * f₄ =
          α ^ 3 * (α - β) * f₀ +
          α ^ 2 * β * (α - β) * (f₀ + f₁) +
          α * β ^ 2 * (α - β) * (f₀ + f₁ + f₂) +
          β ^ 3 * (α - β) * (f₀ + f₁ + f₂ + f₃) +
          β ^ 4 * (f₀ + f₁ + f₂ + f₃ + f₄) := by ring
    _ ≤ α ^ 3 * (α - β) * 1 + α ^ 2 * β * (α - β) * 4 +
          α * β ^ 2 * (α - β) * 7 + β ^ 3 * (α - β) * 8 + β ^ 4 * 8 := by
      rw [htotal]
      exact add_le_add_left
        (add_le_add
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ hc₀)
            (mul_le_mul_of_nonneg_left h₁ hc₁)) (mul_le_mul_of_nonneg_left h₂ hc₂))
          (mul_le_mul_of_nonneg_left h₃ hc₃)) _
    _ = α * (α + β) ^ 3 := by ring
    _ = α := by rw [hunit, one_pow, mul_one]

#print axioms bernoulli_moment_le
#print axioms bernoulli_noise_moment_le
#print axioms rank_one_rank_two_weighted_le

end WuEndpointFiniteArithmetic
