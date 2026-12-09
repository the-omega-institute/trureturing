/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Coefficients
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Coefficients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The paired geometric row calculation gives the residual of the calibrated lag reconstruction. -/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

open scoped BigOperators

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

def coefficient (q : ℝ) (n : ℕ) : ℝ := ((n : ℝ)+1) * q^n

def residualPair (q : ℝ) (n : ℕ) : ℝ :=
  coefficient q (2*n) + (2*q * coefficient q n - coefficient q (2*n+1))

theorem coefficient_sum {q : ℝ} (small : |q|<1) :
    HasSum (coefficient q) (1/(1-q)^2) := by
  have h : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using small
  change HasSum (fun n : ℕ => ((n : ℝ)+1) * q^n) (1/(1-q)^2)
  simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.reduceAdd]
    using hasSum_choose_mul_geometric_of_norm_lt_one 1 h

theorem even_correction_nonneg {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (n : ℕ) :
    0 ≤ 2*q*coefficient q n - coefficient q (2*n+1) := by
  unfold coefficient
  push_cast
  rw [show (2:ℝ)*q*(((n:ℝ)+1)*q^n) = (2*(n:ℝ)+1+1)*q^(n+1) by rw [pow_succ]; ring]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one q0 q1 (show n+1 ≤ 2*n+1 by omega)) (by positivity))


private theorem paired_alternating {q : ℝ} (q0 : 0≤q) (q1 : q<1) :
    HasSum (fun n : ℕ => coefficient q (2*n) - coefficient q (2*n+1)) (1/(1+q)^2) := by
  have qsq0 : 0 ≤ q^2 := sq_nonneg q
  have qsq1 : q^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr q1) (show 0 < 1+q by positivity)]
  have hy := (coefficient_sum (q := q^2) (by simpa only [abs_of_nonneg qsq0] using qsq1)).mul_left
    (2*(1-q))
  have h := hy.sub (hasSum_geometric_of_lt_one qsq0 qsq1)
  convert h using 1
  · funext n
    unfold coefficient
    rw [pow_add, pow_one, pow_mul]
    push_cast
    ring
  · have d1 : 1+q ≠ 0 := by positivity
    have d2 : 1-q^2 ≠ 0 := (sub_pos.mpr qsq1).ne'
    field_simp
    ring

theorem residual_pair_sum {q : ℝ} (q0 : 0≤q) (q1 : q<1) :
    HasSum (residualPair q) (1/(1+q)^2 + 2*q/(1-q)^2) := by
  have h := (paired_alternating q0 q1).add
    ((coefficient_sum (q := q) (by simpa only [abs_of_nonneg q0] using q1)).mul_left (2*q))
  convert h using 1
  · funext n
    unfold residualPair
    ring
  · ring

/-- Summing the absolute odd and even residual coefficients of the two-term
preconditioner gives the exact uniform row bound. -/
theorem residual_tail_sum {q : ℝ} (q0 : 0≤q) (q1 : q<1) :
    HasSum (fun n : ℕ => residualPair q (n+1))
      (1/(1+q)^2 - 1 + 2*q/(1-q)^2) := by
  have source := residual_pair_sum q0 q1
  rw [← hasSum_nat_add_iff' 1] at source
  have initial : residualPair q 0 = 1 := by norm_num [residualPair, coefficient]
  convert source using 1
  rw [Finset.sum_range_one, initial]
  ring

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open scoped BigOperators

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

noncomputable def normalizedJump (q : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑' n : ℕ, coefficient q n * x (j*(n+1))

private theorem split_series {f : ℕ → ℝ} (h : Summable f) :
    (∑' n, f n) = ∑' n : ℕ, (f (2*n) + f (2*n+1)) := by
  let e := (Nat.divModEquiv 2).symm
  have summable : Summable (fun p : ℕ × Fin 2 => f (e p)) :=
    e.summable_iff.mpr h
  rw [← e.tsum_eq f, summable.tsum_prod]
  simp only [e, Nat.divModEquiv_symm_apply, tsum_fintype, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, add_zero, Nat.mul_comm _ 2]

private theorem bounded_jumps {q C : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (x : ℕ → ℝ) (bound : ∀ i, |x i| ≤ C) (j : ℕ) :
    Summable (fun n : ℕ => coefficient q n * x (j*(n+1))) := by
  have coeff := (coefficient_sum (q := q) (by simpa only [abs_of_nonneg q0] using q1)).summable
  apply (coeff.mul_right C).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold coefficient; positivity)]
  exact mul_le_mul_of_nonneg_left (bound _) (by unfold coefficient; positivity)

private def rowPair (q : ℝ) (x : ℕ → ℝ) (j n : ℕ) : ℝ :=
  coefficient q (2*n) * x (j*(2*n+1)) -
    (2*q * coefficient q n - coefficient q (2*n+1)) * x (j*(2*n+2))

private theorem row_pair_bound {q C : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (x : ℕ→ℝ) (bound : ∀ i, |x i| ≤ C) (j n : ℕ) :
    |rowPair q x j n| ≤ residualPair q n * C := by
  unfold rowPair residualPair
  let a := coefficient q (2*n)
  let b := 2*q * coefficient q n - coefficient q (2*n+1)
  have a0 : 0 ≤ a := by unfold a coefficient; positivity
  have b0 : 0 ≤ b := even_correction_nonneg q0 q1 n
  change |a * x (j*(2*n+1)) - b * x (j*(2*n+2))| ≤ (a+b)*C
  rw [sub_eq_add_neg, add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
  exact add_le_add (mul_le_mul_of_nonneg_left (bound _) a0) (mul_le_mul_of_nonneg_left (bound _) b0)

private theorem decomposed_row {q C : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (x : ℕ → ℝ) (bound : ∀ i, |x i| ≤ C) (j : ℕ) :
    normalizedJump q x j - 2*q*normalizedJump q x (2*j) = ∑' n, rowPair q x j n := by
  let f (n : ℕ) := coefficient q n * x (j*(n+1))
  let g (n : ℕ) := coefficient q n * x ((2*j)*(n+1))
  have hf : Summable f := bounded_jumps q0 q1 x bound j
  have hg : Summable g := bounded_jumps q0 q1 x bound (2*j)
  have s₀ : Summable (fun n : ℕ => f (2*n)) := hf.comp_injective (by
    intro a b h
    omega)
  have s₁ : Summable (fun n : ℕ => f (2*n+1)) := hf.comp_injective (by
    intro a b h
    change 2*a+1 = 2*b+1 at h
    omega)
  have ht : Summable (fun n : ℕ => f (2*n) + f (2*n+1)) := s₀.add s₁
  change (∑' n, f n) - 2*q*(∑' n, g n) = _
  rw [split_series hf, ← tsum_mul_left, ← ht.tsum_sub (hg.mul_left (2*q))]
  apply tsum_congr
  intro n
  have align : (2*j)*(n+1) = j*(2*n+2) := by ring
  simp only [f, g, rowPair, align]
  ring

/-- The two-term preconditioner bounds each coefficient by the jump bound and
a fixed fraction of the largest possible input coefficient. -/
theorem coefficient_bound {q C D : ℝ} (q0 : 0 ≤ q) (q1 : q<1)
    (x : ℕ→ℝ) (in_bound : ∀ i, |x i|≤C)
    (out_bound : ∀ j, 0 < j → |normalizedJump q x j|≤D) {j : ℕ} (positive : 0 < j) :
    |x j| ≤ (1+2*q)*D + (1/(1+q)^2 - 1 + 2*q/(1-q)^2)*C := by
  let h := normalizedJump q x j - 2*q*normalizedJump q x (2*j)
  let p (n : ℕ) := rowPair q x j n
  have row_abs (n : ℕ) : ‖p n‖ ≤ residualPair q n * C := by
    rw [Real.norm_eq_abs]
    exact row_pair_bound q0 q1.le x in_bound j n
  have absSummable : Summable (fun n => ‖p n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) row_abs
      ((residual_pair_sum q0 q1).summable.mul_right C)
  have pSum : Summable p := absSummable.of_norm
  have diagonal : p 0 = x j := by
    simp only [p,rowPair,coefficient,Nat.mul_zero,Nat.zero_add,Nat.cast_zero,
      Nat.cast_one,pow_zero,pow_one,mul_one]
    ring
  have hsplit : h = x j + ∑' n : ℕ, p (n+1) := by
    dsimp only [h]
    rw [decomposed_row q0 q1 x in_bound j]
    change (∑' n, p n) = _
    rw [pSum.tsum_eq_zero_add, diagonal]
  have H : |h| ≤ (1+2*q)*D := by
    unfold h
    rw [sub_eq_add_neg, add_mul, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0≤2*q)]
    exact add_le_add (out_bound _ positive) (mul_le_mul_of_nonneg_left
      (out_bound _ (by omega)) (by positivity))
  have shift : Summable (fun n : ℕ => ‖p (n+1)‖) :=
    absSummable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have remainder : |∑' n : ℕ, p (n+1)| ≤ (1/(1+q)^2 - 1 + 2*q/(1-q)^2)*C := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm shift).trans ?_
    rw [← ((residual_tail_sum q0 q1).mul_right C).tsum_eq]
    exact shift.tsum_le_tsum (fun n => row_abs (n+1)) ((residual_tail_sum q0 q1).summable.mul_right C)
  have z : x j = h - ∑' n : ℕ, p (n+1) := by linarith only [hsplit]
  rw [z, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add H remainder)

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit
