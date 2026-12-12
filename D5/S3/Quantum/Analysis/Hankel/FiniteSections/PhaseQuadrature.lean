/- GID: D5/S3/Quantum/Analysis/Hankel/FiniteSections/PhaseQuadrature
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted crossing sums control Lipschitz continuity and phase-average quadrature. -/

import D5.S3.Quantum.Analysis.Hankel.CellSymbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import D5.S3.Quantum.Analysis.Hankel.LargeSpacingSymbol
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Weighted crossing sums control Lipschitz continuity and phase-average quadrature. -/

section

open Real

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem forwardCellTrace_zero_norm_le (ell : ℝ) (hell : 0 ≤ ell) :
    ‖forwardCellTrace ell hell 0‖ ≤ 1 / (8 * sqrt 2) := by
  have h := crossing_norm_of_halfline ell (forwardCellTrace ell hell 0) zeroShiftTrace
    (forwardZero_coe ell hell)
  exact h.trans originalOperator_traceNorm_bounds.2

private theorem forwardCellTrace_uniform_geometric (ell : ℝ) (he : 1 ≤ ell) (m : ℕ) :
    ‖forwardCellTrace ell (by linarith) (m + 1)‖ ≤
      (4 * cellDecayConstant) * exp (-(1/4 : ℝ)) ^ (m+1) := by
  let x : ℝ := (m + 1 : ℝ) * ell
  have hm : 1 ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hx : (m + 1 : ℝ) ≤ x := by simpa [x] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (m + 1 : ℝ))
  have hx' : 1/2 ≤ x := by linarith
  have hexp : (1+x) * exp (-x/4) ≤ 4 := by
    rw [show -x / 4 = -(x / 4) by ring, exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos (x/4))).mpr
    have h := add_one_le_exp (x / 4)
    linarith
  have ht : exp (-x / 4) ≤ exp (-(1/4 : ℝ)) ^ (m+1) := by
    rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one]
    exact exp_le_exp.mpr (by linarith)
  have hb : ‖forwardCellTrace ell (by linarith) (m+1)‖ ≤
      cellDecayConstant * (1+x) * exp (-x/2) := by
    simpa only [Nat.cast_add, Nat.cast_one, x, neg_mul] using
      forwardCellTrace_norm_le ell (by linarith) (m+1)
        (by simpa only [Nat.cast_add, Nat.cast_one, x] using hx')
  calc
    _ ≤ cellDecayConstant * (1+x) * exp (-x/2) := hb
    _ = cellDecayConstant * ((1+x) * exp (-x/4)) * exp (-x/4) := by
      rw [show -x/2 = -x/4 + -x/4 by ring, exp_add]
      ring
    _ ≤ (4 * cellDecayConstant) * exp (-(1/4 : ℝ)) ^ (m+1) := by
      rw [mul_comm 4 cellDecayConstant]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp cellDecayConstant_nonneg)
        ht (exp_pos _).le (by positivity [cellDecayConstant_nonneg])

def phaseFirstMoment (ell : ℝ) (he : 1 ≤ ell) : ℝ :=
  2 * ∑' m : ℕ, (m + 1 : ℝ) * ‖forwardCellTrace ell (by linarith) m‖

theorem phaseFirstMoment_bounded :
    ∃ B : ℝ, ∀ (ell : ℝ) (he : 1 ≤ ell), 0 ≤ phaseFirstMoment ell he ∧
      (Summable fun m : ℕ => (m+1 : ℝ) * ‖forwardCellTrace ell (by linarith) m‖) ∧
      phaseFirstMoment ell he ≤ B := by
  let t : ℝ := exp (-(1/4 : ℝ))
  let g : ℕ → ℝ := fun m => (4 * cellDecayConstant * t) * ((m+1 : ℝ) + 1) * t^m
  have ht : ‖t‖ < 1 := by
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_lt_one_iff.mpr (by norm_num)
  have hg : Summable g := by
    convert ((summable_pow_mul_geometric_of_norm_lt_one 1 ht).add
      ((summable_geometric_of_norm_lt_one ht).mul_left (2 : ℝ))).mul_left
      (4 * cellDecayConstant * t) using 1
    ext m
    simp only [g, pow_one]
    ring
  refine ⟨2 * (1 / (8 * sqrt 2) + ∑' m : ℕ, g m), ?_⟩
  intro ell he
  let hn : 0 ≤ ell := by linarith
  let f : ℕ → ℝ := fun m => (m+1 : ℝ) * ‖forwardCellTrace ell hn m‖
  have hpoint (m : ℕ) : f (m+1) ≤ g m := by
    unfold f
    rw [Nat.cast_add, Nat.cast_one]
    apply (mul_le_mul_of_nonneg_left (forwardCellTrace_uniform_geometric ell he m) (by positivity)).trans
    show (m + 1 + 1 : ℝ) * ((4 * cellDecayConstant) * t^(m+1)) ≤ g m
    unfold g
    rw [pow_succ]
    ring_nf
    rfl
  have hf₁ : Summable (fun m => f (m+1)) := hg.of_nonneg_of_le (fun _ => by positivity [f]) hpoint
  have hf : Summable f := (summable_nat_add_iff 1).mp hf₁
  refine ⟨mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity [f]), hf, ?_⟩
  unfold phaseFirstMoment
  change 2 * (∑' m, f m) ≤ _
  rw [← hf.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (by simpa [f] using forwardCellTrace_zero_norm_le ell hn)
    (hf₁.tsum_le_tsum hpoint hg)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem exponential_phase_difference (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have heq : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((x-y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem crossing_phase_difference (ell : ℝ) (he : 0 ≤ ell) (m : ℕ) (θ φ : ℝ) :
    ‖phasedCrossingPair ell he θ m - phasedCrossingPair ell he φ m‖ ≤
      (2 * ((m+1 : ℝ) * ‖forwardCellTrace ell he m‖)) * |θ-φ| := by
  unfold phasedCrossingPair
  have h := exponential_phase_difference ((m+1 : ℝ)*θ) ((m+1 : ℝ)*φ)
  have hfactor : |(m+1 : ℝ)*θ - (m+1 : ℝ)*φ| = (m+1 : ℝ)*|θ-φ| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  rw [hfactor] at h
  apply (phasePair_phase_norm_le _ _ _).trans
  calc
    _ ≤ 2 * (((m+1 : ℝ)*|θ-φ|) * ‖forwardCellTrace ell he m‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

theorem finiteCellSymbol_norm_lipschitz (ell : ℝ) (he : 1 ≤ ell) (θ φ : ℝ) :
    |‖finiteCellSymbol ell he θ‖ - ‖finiteCellSymbol ell he φ‖| ≤
      phaseFirstMoment ell he * |θ-φ| := by
  let hn : 0 ≤ ell := by linarith
  let f (m : ℕ) := phasedCrossingPair ell hn θ m
  let g (m : ℕ) := phasedCrossingPair ell hn φ m
  let b (m : ℕ) : ℝ := (m+1 : ℝ) * ‖forwardCellTrace ell hn m‖
  obtain ⟨_, hmoment⟩ := phaseFirstMoment_bounded
  have hb : Summable b := (hmoment ell he).2.1
  have hf : Summable f := (summable_nat_add_iff 1).mp
    ((finiteCellSymbol_distant_error ell he θ).1.of_norm)
  have hg : Summable g := (summable_nat_add_iff 1).mp
    ((finiteCellSymbol_distant_error ell he φ).1.of_norm)
  have hb' : Summable (fun m => (2 * b m) * |θ-φ|) := (hb.mul_left 2).mul_right _
  have hnorm : Summable (fun m => ‖f m - g m‖) := hb'.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun m => crossing_phase_difference ell hn m θ φ)
  have hfdef : finiteCellSymbol ell he θ = ∑' m, f m := by
    rw [← hf.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    rfl
  have hgdef : finiteCellSymbol ell he φ = ∑' m, g m := by
    rw [← hg.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    rfl
  calc
    _ ≤ ‖finiteCellSymbol ell he θ - finiteCellSymbol ell he φ‖ := abs_norm_sub_norm_le _ _
    _ = ‖∑' m, (f m - g m)‖ := by rw [hfdef, hgdef, hf.tsum_sub hg]
    _ ≤ ∑' m, ‖f m - g m‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, (2 * b m) * |θ-φ| :=
      hnorm.tsum_le_tsum (fun m => crossing_phase_difference ell hn m θ φ) hb'
    _ = _ := by rw [tsum_mul_right, tsum_mul_left]; rfl

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real MeasureTheory Finset

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem interval_left_sample_error {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hm : 0 ≤ M) (hL : ∀ x y, |f x-f y| ≤ M*|x-y|)
    {a b : ℝ} (hab : a ≤ b) :
    |(∫ x in a..b, f x) - (b-a)*f a| ≤ M*(b-a)^2/2 := by
  have hpoint (x : ℝ) (hx : x ∈ Set.Ioc a b) : ‖f x - f a‖ ≤ M*(x-a) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1.le)] using hL x a
  have hbnd : ‖∫ x in a..b, f x - f a‖ ≤ ∫ x in a..b, M*(x-a) :=
    intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall hpoint)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b)
  have hrhs : (∫ x in a..b, M*(x-a)) = M*(b-a)^2/2 := by
    have hi : (∫ x in a..b, x-a) = (∫ x in a..b, x) - ∫ _ in a..b, a :=
      intervalIntegral.integral_sub (continuous_id.intervalIntegrable (μ := volume) a b)
        (continuous_const.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, hi, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul, Real.norm_eq_abs, hrhs] at hbnd
  exact hbnd

private theorem left_sample_total_error {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hm : 0 ≤ M) (hL : ∀ x y, |f x-f y| ≤ M*|x-y|)
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    |(∑ j ∈ range N, f (j * (T/N))) - (N : ℝ) * ((∫ x in (0 : ℝ)..T, f x)/T)| ≤
      M*T/2 := by
  let w : ℝ := T / N
  have hNℝ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw : 0 < w := div_pos hT hNℝ
  have hwnd : (N : ℝ)*w = T := by dsimp [w]; field_simp
  let t (j : ℕ) : ℝ := j * w
  have hstep (j : ℕ) : t (j+1) - t j = w := by simp only [t, Nat.cast_add, Nat.cast_one]; ring
  have hend : t N = T := hwnd
  have hstart : t 0 = 0 := by simp [t]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := t) (n := N)
    (fun j _ => hf.intervalIntegrable (t j) (t (j+1)))
  rw [hstart, hend] at hsum
  let e (j : ℕ) : ℝ := (∫ x in t j..t (j+1), f x) - w * f (t j)
  have herr (j : ℕ) : |e j| ≤ M*w^2/2 := by
    have hle : t j ≤ t (j+1) := by linarith [hstep j]
    simpa only [hstep j] using interval_left_sample_error hf hm hL hle
  have hnorm : |∑ j ∈ range N, e j| ≤ (N : ℝ) * (M*w^2/2) := by
    calc
      _ ≤ ∑ j ∈ range N, |e j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range N, (M*w^2/2) := Finset.sum_le_sum fun j _ => herr j
      _ = _ := by simp
  have heq : (∑ j ∈ range N, e j) = (∫ x in (0 : ℝ)..T, f x) -
      w * (∑ j ∈ range N, f (t j)) := by
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  have hid : (∑ j ∈ range N, f (t j)) - (N : ℝ) * ((∫ x in (0 : ℝ)..T, f x)/T) =
      -(∑ j ∈ range N, e j) / w := by
    rw [heq]
    dsimp only [w]
    field_simp [hNℝ.ne', hT.ne']
    <;> ring
  change |(∑ j ∈ range N, f (t j)) - (N : ℝ) * ((∫ x in (0 : ℝ)..T, f x)/T)| ≤ _
  rw [hid, abs_div, abs_neg, abs_of_pos hw, div_le_iff₀ hw]
  refine hnorm.trans_eq ?_
  calc
    (N : ℝ) * (M*w^2/2) = ((N : ℝ)*w)*M*w/2 := by ring
    _ = M*T/2*w := by rw [hwnd]; ring

theorem phaseMean_equispaced_sampling_error (ell : ℝ) (he : 1 ≤ ell)
    (N : ℕ) (hN : 0 < N) :
    |(∑ j ∈ range N, ‖finiteCellSymbol ell he (j * ((2*π)/N))‖) -
      (N : ℝ) * phaseMean ell he| ≤ π * phaseFirstMoment ell he := by
  obtain ⟨_, hb⟩ := phaseFirstMoment_bounded
  have h := left_sample_total_error (finiteCellSymbol_continuous ell he).norm (hb ell he).1
    (finiteCellSymbol_norm_lipschitz ell he) (show 0 < 2 * π by positivity) N hN
  unfold phaseMean
  refine h.trans_eq ?_
  ring

end
end D5.S3.Quantum.Analysis.Hankel

end
