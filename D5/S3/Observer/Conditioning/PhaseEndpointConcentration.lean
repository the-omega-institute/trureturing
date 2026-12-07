/- GID: D5/S3/Observer/Conditioning/PhaseEndpointConcentration
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/PhaseEndpointConcentration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recover a sharp endpoint concentration estimate and the signed rounding error from a finite circle law. -/
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Observer.Conditioning.PhaseEndpointConcentration

/-- The squared distance to the nearer endpoint of a horizontal chord of half-width h. -/
def cost (h y X Y : ℝ) : ℝ := (|X| - h)^2 + (Y-y)^2

private theorem geometry (h y X Y : ℝ) (hh : 0 < h)
    (hy : h^2 + y^2 = 1) (unit : X^2 + Y^2 = 1) :
    (1-|y|)*cost h y X Y ≤ 2*(Y-y)^2 ∧
    2*h*(|X|-h) + 2*y*(Y-y) = -cost h y X Y := by
  have height : |Y| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg Y) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg X]
  have relation : (|X|+h)*(|X|-h) = -((Y+y)*(Y-y)) := by
    nlinarith only [unit,hy,sq_abs X]
  have scaled : h * abs (|X|-h) ≤ (1+|y|) * |Y-y| := by
    calc
      _ ≤ (|X|+h) * abs (|X|-h) := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        linarith [abs_nonneg X]
      _ = |(|X|+h)*(|X|-h)| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ |X|+h)]
      _ = |Y+y| * |Y-y| := by rw [relation, abs_neg, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((abs_add_le Y y).trans (by linarith)) (abs_nonneg _)
  have squared := (sq_le_sq₀ (by positivity) (by positivity)).mpr scaled
  rw [mul_pow, mul_pow, sq_abs, sq_abs] at squared
  have divide : (1-|y|) * (|X|-h)^2 ≤ (1+|y|) * (Y-y)^2 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+|y|)).mp
    have width : (1+|y|)*(1-|y|) = h^2 := by nlinarith only [hy, sq_abs y]
    calc
      _ = h^2 * (|X|-h)^2 := by rw [← mul_assoc, width]
      _ ≤ _ := by convert squared using 1; ring
  unfold cost
  constructor
  · linarith [abs_nonneg y]
  · nlinarith only [unit,hy,sq_abs X]

/-- The sharp uniform one-point estimate, the averaged endpoint concentration, and the signed
horizontal rounding error. A nearest-endpoint sign may break a pole tie either way; the algebraic
identity also allows arbitrary real values of S when the horizontal coordinate vanishes. -/
theorem sharp_stability {ι : Type*} [Fintype ι] (w X Y S : ι → ℝ) (h y C : ℝ)
    (hh : 0 < h) (hy : h^2 + y^2 = 1) (hw : ∀ i, 0 ≤ w i)
    (unit : ∀ i, 0 < w i → (X i)^2 + (Y i)^2 = 1)
    (side : ∀ i, 0 < w i → X i = S i * |X i|) :
    ((∀ u v : ℝ, u^2+v^2=1 → cost h y u v ≤ C*(v-y)^2) ↔ 2 ≤ C*(1-|y|)) ∧
    (1-|y|)*(∑ i, w i * cost h y (X i) (Y i)) ≤ 2*∑ i, w i*(Y i-y)^2 ∧
    2*h*(h*(∑ i, w i*S i) - ∑ i, w i*X i) =
      2*y*(∑ i, w i*S i*(Y i-y)) + ∑ i, w i*S i*cost h y (X i) (Y i) := by
  have inner : |y| < 1 := by
    apply (sq_lt_sq₀ (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [sq_abs]
    nlinarith [sq_pos_of_pos hh]
  have gap : 0 < 1-|y| := by linarith
  constructor
  · constructor
    · intro bound
      by_cases sign : 0 ≤ y
      · rw [abs_of_nonneg sign]
        have pole := bound 0 1 (by norm_num)
        simp only [cost,abs_zero,zero_sub,neg_sq] at pole
        apply (mul_le_mul_iff_left₀ (show 0 < 1-y by simpa only [abs_of_nonneg sign] using gap)).mp
        nlinarith only [pole,hy]
      · have nonpos : y ≤ 0 := le_of_not_ge sign
        rw [abs_of_nonpos nonpos]
        have pole := bound 0 (-1) (by norm_num)
        simp only [cost,abs_zero,zero_sub,neg_sq] at pole
        apply (mul_le_mul_iff_left₀ (show 0 < 1-(-y) by simpa only [abs_of_nonpos nonpos] using gap)).mp
        nlinarith only [pole,hy]
    · intro enough u v circle
      apply (mul_le_mul_iff_right₀ gap).mp
      calc
        _ ≤ 2*(v-y)^2 := (geometry h y u v hh hy circle).1
        _ ≤ _ := by convert mul_le_mul_of_nonneg_right enough (sq_nonneg (v-y)) using 1; ring
  constructor
  · simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases pos : 0 < w i
    · convert mul_le_mul_of_nonneg_left (geometry h y (X i) (Y i) hh hy (unit i pos)).1
        (hw i) using 1 <;> ring
    · simp [le_antisymm (le_of_not_gt pos) (hw i)]
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases pos : 0 < w i
    · linear_combination -(w i*S i)*(geometry h y (X i) (Y i) hh hy (unit i pos)).2 -
        (2*h*w i)*(side i pos)
    · simp [le_antisymm (le_of_not_gt pos) (hw i)]

end D5.S3.Observer.Conditioning.PhaseEndpointConcentration
