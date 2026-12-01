import D5.S3.Weil.ZetaBridge.RieszBaezDuarte
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum

open scoped BigOperators

namespace D5.S3.Weil.RieszBaezDuarte

/-- The signed prefix with exactly `N` Báez–Duarte coefficients. -/
noncomputable def baezDuartePrefix (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, baezDuarte k

private noncomputable def reciprocalSquare (n : ℕ) : ℝ :=
  1 / ((n + 1 : ℕ) : ℝ) ^ 2

private noncomputable def shiftedMoebius (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius (n + 1) : ℝ)

private lemma reciprocal_square_bounds (n : ℕ) :
    0 ≤ reciprocalSquare n ∧ reciprocalSquare n ≤ 1 := by
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  unfold reciprocalSquare
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ hn)⟩

private lemma reciprocal_square_summable : Summable reciprocalSquare := by
  exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))

private lemma geometric_complement_bounds {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (N : ℕ) : 0 ≤ 1 - (1 - q) ^ N ∧ 1 - (1 - q) ^ N ≤ (N : ℝ) * q := by
  have hpow := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - q by linarith) N
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq₁) (sub_le_self 1 hq₀))
  · nlinarith only [hpow]

/-- Finite geometric summation of the coefficientwise Möbius formula. -/
theorem baez_duarte_prefix_hasSum_moebius (N : ℕ) :
    HasSum (fun n : ℕ => (ArithmeticFunction.moebius (n + 1) : ℝ) *
      (1 - (1 - 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ^ N)) (baezDuartePrefix N) := by
  unfold baezDuartePrefix
  have h := hasSum_sum (s := Finset.range N) (fun k _ => baez_duarte_hasSum_moebius k)
  refine h.congr_fun (fun n => ?_)
  change shiftedMoebius n * (1 - (1 - reciprocalSquare n) ^ N) =
    ∑ k ∈ Finset.range N, (shiftedMoebius n / ((n + 1 : ℕ) : ℝ) ^ 2) *
      (1 - reciprocalSquare n) ^ k
  have hfactor : shiftedMoebius n / ((n + 1 : ℕ) : ℝ) ^ 2 =
      shiftedMoebius n * reciprocalSquare n := by
    simp only [reciprocalSquare, div_eq_mul_inv, one_mul]
  have hgeom : reciprocalSquare n * (∑ k ∈ Finset.range N, (1 - reciprocalSquare n) ^ k) =
      1 - (1 - reciprocalSquare n) ^ N := by
    simpa only [sub_sub_cancel] using mul_neg_geom_sum (1 - reciprocalSquare n) N
  rw [hfactor, ← Finset.mul_sum, mul_assoc, hgeom]

private lemma real_exp_hasSum (x : ℝ) :
    HasSum (fun N : ℕ => x ^ N / (Nat.factorial N : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma first_moment_summable (y : ℝ) :
    Summable (fun N : ℕ => (N : ℝ) * (y ^ N / (Nat.factorial N : ℝ))) := by
  apply (summable_nat_add_iff 1).mp
  refine ((real_exp_hasSum y).summable.mul_left y).congr (fun N => ?_)
  change y * (y ^ N / (Nat.factorial N : ℝ)) =
    ((N + 1 : ℕ) : ℝ) * (y ^ (N + 1) / (Nat.factorial (N + 1) : ℝ))
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    _ = (y ^ N * y) / (Nat.factorial N : ℝ) := by ring
    _ = _ := by rw [← mul_div_assoc, mul_div_mul_left _ _ hN]

/-- Both series converge. The Möbius series sums to the normalized exponential
series of the signed prefixes. The index `n + 1` ranges over the positive integers. -/
theorem baez_duarte_prefix_poisson_sums (x : ℝ) :
    Summable (fun N : ℕ => baezDuartePrefix N * x ^ N / (Nat.factorial N : ℝ)) ∧
    HasSum (fun n : ℕ => (ArithmeticFunction.moebius (n + 1) : ℝ) *
      (1 - Real.exp (-x / ((n + 1 : ℕ) : ℝ) ^ 2)))
      (Real.exp (-x) * (∑' N : ℕ, baezDuartePrefix N * x ^ N / (Nat.factorial N : ℝ))) := by
  let f : ℕ × ℕ → ℝ := fun p =>
    (shiftedMoebius p.1 * (1 - (1 - reciprocalSquare p.1) ^ p.2)) *
      (x ^ p.2 / (Nat.factorial p.2 : ℝ))
  have hmajor : Summable (fun p : ℕ × ℕ =>
      reciprocalSquare p.1 * ((p.2 : ℝ) * (|x| ^ p.2 / (Nat.factorial p.2 : ℝ)))) :=
    reciprocal_square_summable.mul_of_nonneg (first_moment_summable |x|)
      (fun n => (reciprocal_square_bounds n).1) (fun _ => by positivity)
  have habs : Summable (fun p => ‖f p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hmajor
    have hμ : |shiftedMoebius p.1| ≤ 1 := by
      unfold shiftedMoebius
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1 + 1)
    have hgeom := geometric_complement_bounds (reciprocal_square_bounds p.1).1
      (reciprocal_square_bounds p.1).2 p.2
    have hkernel : ‖shiftedMoebius p.1 * (1 - (1 - reciprocalSquare p.1) ^ p.2)‖ ≤
        (p.2 : ℝ) * reciprocalSquare p.1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgeom.1]
      calc
        _ ≤ 1 * (1 - (1 - reciprocalSquare p.1) ^ p.2) :=
          mul_le_mul_of_nonneg_right hμ hgeom.1
        _ ≤ _ := by simpa only [one_mul] using hgeom.2
    have hfac : 0 ≤ (Nat.factorial p.2 : ℝ) := by positivity
    have hweight : ‖x ^ p.2 / (Nat.factorial p.2 : ℝ)‖ =
        |x| ^ p.2 / (Nat.factorial p.2 : ℝ) := by
      simp only [norm_div, norm_pow, Real.norm_eq_abs, abs_of_nonneg hfac]
    dsimp only [f]
    rw [norm_mul, hweight]
    calc
      _ ≤ ((p.2 : ℝ) * reciprocalSquare p.1) * (|x| ^ p.2 / (Nat.factorial p.2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hkernel (by positivity)
      _ = _ := by ring
  have hf := habs.of_norm
  have hrow (n : ℕ) : HasSum (fun N => f (n, N))
      (shiftedMoebius n * (Real.exp x - Real.exp (x * (1 - reciprocalSquare n)))) := by
    have h := ((real_exp_hasSum x).sub
      (real_exp_hasSum (x * (1 - reciprocalSquare n)))).mul_left (shiftedMoebius n)
    refine h.congr_fun (fun N => ?_)
    dsimp only [f]
    rw [mul_pow]
    ring
  have hcol (N : ℕ) : HasSum (fun n => f (n, N))
      (baezDuartePrefix N * x ^ N / (Nat.factorial N : ℝ)) := by
    have h := (baez_duarte_prefix_hasSum_moebius N).mul_right
      (x ^ N / (Nat.factorial N : ℝ))
    simpa only [f, reciprocalSquare, shiftedMoebius, mul_div_assoc] using h
  have hcolumns := hf.prod_symm.hasSum.prod_fiberwise hcol
  refine ⟨hcolumns.summable, ?_⟩
  have htotal : (∑' p, f p) =
      ∑' N : ℕ, baezDuartePrefix N * x ^ N / (Nat.factorial N : ℝ) := by
    exact ((Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) f).symm).trans hcolumns.tsum_eq.symm
  have h := (hf.hasSum.prod_fiberwise hrow).mul_left (Real.exp (-x))
  rw [htotal] at h
  refine h.congr_fun (fun n => ?_)
  have hunit : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexponent : -x + x * (1 - reciprocalSquare n) = -x / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [reciprocalSquare, div_eq_mul_inv, one_mul]
    ring
  have hdamped : Real.exp (-x) * Real.exp (x * (1 - reciprocalSquare n)) =
      Real.exp (-x / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← Real.exp_add, hexponent]
  change shiftedMoebius n * (1 - Real.exp (-x / ((n + 1 : ℕ) : ℝ) ^ 2)) = _
  calc
    _ = shiftedMoebius n * (Real.exp (-x) * Real.exp x -
        Real.exp (-x) * Real.exp (x * (1 - reciprocalSquare n))) := by rw [hunit, hdamped]
    _ = _ := by ring

/-- Exact Poissonization of the net Báez–Duarte partial sums. -/
theorem baez_duarte_prefix_poisson (x : ℝ) :
    Real.exp (-x) * (∑' N : ℕ, baezDuartePrefix N * x ^ N / (Nat.factorial N : ℝ)) =
      ∑' n : ℕ, (ArithmeticFunction.moebius (n + 1) : ℝ) *
        (1 - Real.exp (-x / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
  (baez_duarte_prefix_poisson_sums x).2.tsum_eq.symm

end D5.S3.Weil.RieszBaezDuarte
