/- GID: D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence
   generality: G
   mirror-B: D5/B/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform convergence from below for the attained-maximum correction and a quartic obstruction to the midpoint bound and dyadic increase. -/

import D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! Attained absolute-error corrections of Bernstein approximation on the unit interval. -/

open Filter Polynomial Set
open scoped unitInterval Topology

noncomputable section

namespace D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence

open OccilBernsteinCorrectionRefutation (B admissible maxError midpointError)

private def restrictFunction (u : ℝ → ℝ) (h : ContinuousOn u (Icc 0 1)) : C(I, ℝ) :=
  ⟨fun x => u x, h.domRestrict⟩

private theorem eval_B_eq_sum (u : ℝ → ℝ) (n : ℕ) (x : I) :
    (B n u).eval (x : ℝ) = ∑ j : Fin (n + 1), bernstein n j x * u (bernstein.z j) := by
  simp only [B, eval_finsetSum, eval_mul, eval_C, bernstein_apply, bernstein.z,
    Finset.sum_range, bernsteinPolynomial, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem eval_B_eq_approx (u : ℝ → ℝ) (h : ContinuousOn u (Icc 0 1))
    (n : ℕ) (x : I) :
    (B n u).eval (x : ℝ) = bernsteinApproximation n (restrictFunction u h) x := by
  rw [bernsteinApproximation.apply]
  change (B n u).eval (x : ℝ) = ∑ j : Fin (n + 1), bernstein n j x * u (bernstein.z j)
  exact eval_B_eq_sum u n x

private theorem maximum_exists (u : ℝ → ℝ) (h : ContinuousOn u (Icc 0 1)) (n : ℕ) :
    ∃ M, maxError u n M := by
  have hc : ContinuousOn (fun x => |(B n u).eval x - u x|) (Icc 0 1) :=
    ((B n u).continuous.continuousOn.sub h).abs
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hc
  exact ⟨_, fun y hy => hmax hy, x, hx, rfl⟩

private theorem max_eq_norm (u : ℝ → ℝ) (h : ContinuousOn u (Icc 0 1))
    (n : ℕ) (M : ℝ) (hM : maxError u n M) :
    M = ‖bernsteinApproximation n (restrictFunction u h) - restrictFunction u h‖ := by
  obtain ⟨x, hx, he⟩ := hM.2
  let d := bernsteinApproximation n (restrictFunction u h) - restrictFunction u h
  have heval (y : I) : ‖d y‖ = |(B n u).eval (y : ℝ) - u y| := by
    rw [Real.norm_eq_abs]
    change |bernsteinApproximation n (restrictFunction u h) y - u y| = _
    rw [← eval_B_eq_approx u h n y]
  change M = ‖d‖
  apply le_antisymm
  · rw [← he, ← heval ⟨x, hx⟩]
    exact ContinuousMap.norm_coe_le_norm d ⟨x, hx⟩
  · refine (ContinuousMap.norm_le d (le_trans (abs_nonneg _) (hM.1 x hx))).2 ?_
    exact fun y => (heval y).trans_le (hM.1 y y.2)

/-- At every degree the absolute error attains its maximum. Subtracting these maxima gives
uniform convergence from below along any degree sequence tending to infinity. -/
theorem maximum_corrected_uniform (u : ℝ → ℝ) (h : ContinuousOn u (Icc 0 1))
    (degree : ℕ → ℕ) (hdegree : Tendsto degree atTop atTop) :
    ∃ M : ℕ → ℝ, (∀ n, maxError u n (M n)) ∧ Tendsto M atTop (𝓝 0) ∧
      (∀ n x, x ∈ Icc (0 : ℝ) 1 →
        (B n u).eval x - M n ≤ u x ∧ |(B n u).eval x - M n - u x| ≤ 2 * M n) ∧
      TendstoUniformlyOn (fun k x => (B (degree k) u).eval x - M (degree k))
        u atTop (Icc 0 1) := by
  choose M hM using maximum_exists u h
  let F := restrictFunction u h
  have hsub : Tendsto (fun n => bernsteinApproximation n F - F) atTop (𝓝 0) := by
    simpa only [sub_self] using (bernsteinApproximation_uniform F).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => F) atTop (𝓝 F))
  have hz : Tendsto M atTop (𝓝 0) := by
    simpa only [F, norm_zero, ← max_eq_norm u h _ _ (hM _)] using hsub.norm
  have hbound n x (hx : x ∈ Icc (0 : ℝ) 1) :
      (B n u).eval x - M n ≤ u x ∧ |(B n u).eval x - M n - u x| ≤ 2 * M n := by
    have he := abs_le.mp ((hM n).1 x hx)
    refine ⟨by linarith only [he.2], abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [he.1]
    · linarith only [he.1, he.2]
  refine ⟨M, hM, hz, hbound, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(hz.comp hdegree).eventually_lt_const (by linarith : (0 : ℝ) < ε / 2)]
    with k hk x hx
  change M (degree k) < ε / 2 at hk
  rw [dist_comm, Real.dist_eq]
  exact (hbound (degree k) x hx).2.trans_lt (by linarith only [hk])

private theorem self_le_B (u : ℝ → ℝ) (h : ConvexOn ℝ (Icc 0 1) u)
    (n : ℕ) (hn : 0 < n) (x : I) : u x ≤ (B n u).eval (x : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmoment :
      (∑ j : Fin (n + 1), bernstein n j x * (bernstein.z j : ℝ)) = (x : ℝ) := by
    have he := congrArg (Polynomial.eval (x : ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
    simp only [eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast, eval_X,
      Finset.sum_range] at he
    calc
      _ = (∑ j : Fin (n + 1), (j : ℝ) * (bernsteinPolynomial ℝ n j).eval (x : ℝ)) / n := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        change (bernsteinPolynomial ℝ n j).eval (x : ℝ) * ((j : ℝ) / n) = _
        ring
      _ = x := by rw [he, mul_div_cancel_left₀ _ hn']
  rw [eval_B_eq_sum]
  have hj := h.map_sum_le (t := (Finset.univ : Finset (Fin (n + 1))))
    (w := fun j => bernstein n j x)
    (p := fun j => (bernstein.z j : ℝ)) (fun _ _ => bernstein_nonneg)
    (bernstein.probability n x) (fun j _ => (bernstein.z j).2)
  simpa only [smul_eq_mul, hmoment] using hj

/-- For a convex function and positive degree, the midpoint correction is a lower bound
throughout the interval exactly when the midpoint attains the absolute-error maximum. -/
theorem midpoint_below_iff (u : ℝ → ℝ) (h : ConvexOn ℝ (Icc 0 1) u)
    (n : ℕ) (hn : 0 < n) :
    (∀ x ∈ Icc (0 : ℝ) 1, (B n u).eval x - midpointError u n ≤ u x) ↔
      maxError u n (midpointError u n) := by
  constructor
  · intro hlower
    refine ⟨?_, 1/2, by norm_num, rfl⟩
    intro x hx
    rw [abs_of_nonneg (sub_nonneg.mpr (self_le_B u h n hn ⟨x, hx⟩))]
    exact sub_le_comm.mp (hlower x hx)
  · intro hmax x hx
    have he := (le_abs_self ((B n u).eval x - u x)).trans (hmax.1 x hx)
    exact sub_le_comm.mp he

/-- The symmetric quartic used to test both correction prescriptions. -/
def quartic (x : ℝ) : ℝ := 1 / 2 + (x - 1 / 2) ^ 4

private theorem quartic_admissible : admissible quartic := by
  constructor
  · intro x hx
    have h : (x - 1/2)^2 ≤ (1/2 : ℝ)^2 := by
      nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    have hs : ((x - 1/2)^2)^2 ≤ ((1/2 : ℝ)^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h 2
    constructor
    · unfold quartic
      positivity
    · dsimp [quartic]
      nlinarith only [hs, show (x - 1/2)^4 = ((x - 1/2)^2)^2 by ring]
  · intro x _ y _ t ht
    have hc : ConvexOn ℝ (Set.univ : Set ℝ) (fun z => z ^ 4) :=
      Even.convexOn_pow (by decide : Even (4 : ℕ))
    have h := hc.2 (Set.mem_univ (x - 1/2)) (Set.mem_univ (y - 1/2))
      ht.1 (sub_nonneg.mpr ht.2) (by ring : t + (1-t) = 1)
    have he : t*x+(1-t)*y-1/2 = t*(x-1/2)+(1-t)*(y-1/2) := by ring
    simp only [smul_eq_mul] at h
    rw [quartic, he]
    dsimp [quartic]
    nlinarith only [h, show t * (1/2 : ℝ) + (1-t) * (1/2 : ℝ) = 1/2 by ring]

private theorem quartic_error_two (x : ℝ) :
    (B 2 quartic).eval x - quartic x = 3/8 * (x*(1-x)) - (x*(1-x))^2 := by
  norm_num [B, quartic, Finset.sum_range_succ, bernsteinPolynomial, Nat.choose, eval_finsetSum]
  ring

private theorem quartic_error_four (x : ℝ) :
    (B 4 quartic).eval x - quartic x = 17/64 * (x*(1-x)) - 29/32 * (x*(1-x))^2 := by
  norm_num [B, quartic, Finset.sum_range_succ, bernsteinPolynomial, Nat.choose, eval_finsetSum]
  ring

private theorem quartic_max_two : maxError quartic 2 (9/256) := by
  constructor
  · intro x hx
    rw [quartic_error_two]
    have h₀ := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have h₁ : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    have h₂ : 0 ≤ 3/8 * (x*(1-x)) - (x*(1-x))^2 := by
      nlinarith only [mul_nonneg h₀ (show 0 ≤ (3/8 : ℝ) - x*(1-x) by linarith only [h₁])]
    rw [abs_of_nonneg h₂]
    nlinarith only [sq_nonneg (x*(1-x)-3/16)]
  · refine ⟨1/4, by norm_num, ?_⟩
    rw [quartic_error_two]
    norm_num

/-- The admissible symmetric quartic overshoots after midpoint correction at degree two.
Its maximum-corrected values strictly decrease from degree two to four at the same point. -/
theorem quartic_obstructions :
    Continuous quartic ∧ admissible quartic ∧ (∀ x : ℝ, quartic (1 - x) = quartic x) ∧
      maxError quartic 2 (9 / 256) ∧ midpointError quartic 2 = 1 / 32 ∧
      (B 2 quartic).eval (1 / 4) - midpointError quartic 2 - quartic (1 / 4) = 1 / 256 ∧
      (∀ M N : ℝ, maxError quartic 2 M → maxError quartic 4 N →
        (B 4 quartic).eval (1 / 4) - N < (B 2 quartic).eval (1 / 4) - M) := by
  have hmid : midpointError quartic 2 = 1 / 32 := by
    unfold midpointError
    rw [quartic_error_two]
    norm_num
  have h₂ := quartic_error_two (1/4)
  norm_num at h₂
  refine ⟨by unfold quartic; fun_prop, quartic_admissible, ?_, quartic_max_two, hmid, ?_, ?_⟩
  · intro x
    unfold quartic
    ring
  · rw [hmid]
    linarith only [h₂]
  · intro M N hM hN
    obtain ⟨y, hy, he⟩ := hM.2
    have hMle := quartic_max_two.1 y hy
    rw [he] at hMle
    have hNge := hN.1 (1/5) (by norm_num)
    rw [quartic_error_four] at hNge
    have h₄ := quartic_error_four (1/4)
    norm_num at hNge h₄
    linarith only [hMle, hNge, h₂, h₄]

end D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence
