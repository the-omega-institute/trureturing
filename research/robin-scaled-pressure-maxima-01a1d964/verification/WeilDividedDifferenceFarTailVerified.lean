import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Certified low-rank truncation of separated divided-difference rows. -/

open scoped BigOperators

namespace WeilDividedDifferenceFarTail

private theorem reciprocal_expansion (x y : ℝ) (hy : y ≠ 0) (hxy : y - x ≠ 0)
    (p : ℕ) :
    1 / (y - x) =
      (∑ l ∈ Finset.range p, x ^ l / y ^ (l + 1)) + (x / y) ^ p / (y - x) := by
  induction p with
  | zero =>
    simp
  | succ p hp =>
    rw [Finset.sum_range_succ]
    calc
      _ = (∑ l ∈ Finset.range p, x ^ l / y ^ (l + 1)) + (x / y) ^ p / (y - x) := hp
      _ = _ := by
        rw [pow_succ (x / y), div_pow, pow_succ y]
        field_simp [hy, hxy]
        ring

private theorem divided_difference_error (p : ℕ)
    {x y B θ F G : ℝ} (hy : 0 < y) (hx : 0 ≤ x)
    (hθ : θ < 1) (hratio : x ≤ θ * y) (hF : |G - F| ≤ B) :
    |(G - F) / (y - x) -
        (∑ l ∈ Finset.range p, (G - F) * x ^ l / y ^ (l + 1))| ≤
      B * θ ^ p / ((1 - θ) * y) := by
  have hθ₀ : 0 ≤ θ := by
    have := (div_le_iff₀ hy).2 hratio
    exact (div_nonneg hx hy.le).trans this
  have hden : (1 - θ) * y ≤ y - x := by nlinarith
  have hpos : 0 < y - x := (mul_pos (sub_pos.mpr hθ) hy).trans_le hden
  have heq : (G - F) / (y - x) -
        (∑ l ∈ Finset.range p, (G - F) * x ^ l / y ^ (l + 1)) =
      (G - F) * (x / y) ^ p / (y - x) := by
    have h := congrArg (fun t => (G - F) * t)
      (reciprocal_expansion x y hy.ne' hpos.ne' p)
    simp only [mul_add, Finset.mul_sum, ← mul_div_assoc, mul_one] at h
    linarith
  rw [heq, abs_div, abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hx hy.le) _),
    abs_of_pos hpos]
  have hpow : (x / y) ^ p ≤ θ ^ p :=
    pow_le_pow_left₀ (div_nonneg hx hy.le) ((div_le_iff₀ hy).2 hratio) p
  have hB : 0 ≤ B := (abs_nonneg _).trans hF
  exact div_le_div₀ (mul_nonneg hB (pow_nonneg hθ₀ _))
    (mul_le_mul hF hpow (pow_nonneg (div_nonneg hx hy.le) _) hB)
    (mul_pos (sub_pos.mpr hθ) hy) hden

/-- The first terms use two moments of the head coefficients per power of the
separated nodes. -/
noncomputable def rowApproximation {ι : Type*} (head : Finset ι)
    (c u x F : ι → ℝ) (y G : ℝ) (p : ℕ) : ℝ :=
  ∑ l ∈ Finset.range p,
    (G * (∑ i ∈ head, c i * u i * x i ^ l) -
      ∑ i ∈ head, c i * u i * F i * x i ^ l) / y ^ (l + 1)

/-- The squared residual of one separated row is bounded by the geometric
remainder times the squared norms of the head weights and the trial vector. -/
theorem squared_row_error {ι : Type*} (head : Finset ι)
    (c u x F : ι → ℝ) (p : ℕ) {y G B θ : ℝ}
    (hy : 0 < y) (hB : 0 ≤ B) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hx : ∀ i ∈ head, 0 ≤ x i ∧ x i ≤ θ * y)
    (hF : ∀ i ∈ head, |G - F i| ≤ B) :
    ((∑ i ∈ head, c i * u i * ((G - F i) / (y - x i))) -
      rowApproximation head c u x F y G p) ^ 2 ≤
    (B * θ ^ p / ((1 - θ) * y)) ^ 2 *
      (∑ i ∈ head, c i ^ 2) * (∑ i ∈ head, u i ^ 2) := by
  let expanded (i : ι) :=
    ∑ l ∈ Finset.range p, (G - F i) * x i ^ l / y ^ (l + 1)
  let err (i : ι) := (G - F i) / (y - x i) - expanded i
  let bound : ℝ := B * θ ^ p / ((1 - θ) * y)
  have hbound : 0 ≤ bound := div_nonneg (mul_nonneg hB (pow_nonneg hθ₀ _))
    (mul_nonneg (sub_nonneg.mpr hθ.le) hy.le)
  have hexpand :
      rowApproximation head c u x F y G p = ∑ i ∈ head, c i * u i * expanded i := by
    unfold rowApproximation
    simp only [expanded, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsplit :
      (∑ i ∈ head, c i * u i * ((G - F i) / (y - x i))) -
        rowApproximation head c u x F y G p =
      ∑ i ∈ head, (c i * err i) * u i := by
    rw [hexpand, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [err]
    ring
  have herr : ∀ i ∈ head, (c i * err i) ^ 2 ≤ bound ^ 2 * c i ^ 2 := by
    intro i hi
    have hierr : |err i| ≤ bound :=
      divided_difference_error p hy (hx i hi).1 hθ (hx i hi).2 (hF i hi)
    have hs := (sq_le_sq₀ (abs_nonneg (err i)) hbound).2 hierr
    rw [sq_abs] at hs
    rw [mul_pow, mul_comm (bound ^ 2)]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  rw [hsplit]
  have hsum : (∑ i ∈ head, (c i * err i) ^ 2) ≤ bound ^ 2 * ∑ i ∈ head, c i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum herr
  exact (Finset.sum_mul_sq_le_sq_mul_sq head (fun i => c i * err i) u).trans
    (mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg (fun i _ => sq_nonneg (u i))))

run_cmd
  for axiomName in (← Lean.collectAxioms ``squared_row_error) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "Unexpected axiom in squared_row_error: {axiomName}"

end WeilDividedDifferenceFarTail
