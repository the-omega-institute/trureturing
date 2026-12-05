/- GID: D5/S3/Analytic/QiGuoExpDigamma/Refutation
   generality: G
   mirror-B: D5/B/S3/Analytic/QiGuoExpDigamma/Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Refute complete monotonicity of the exponential digamma defect. -/

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import D5.S3.Analytic.ExpRatioCM.Defs

namespace D5.S3.Analytic.QiGuoExpDigamma.Refutation

open Set Filter
open scoped Topology Nat ContDiff

/-- The exponential digamma defect in Qi–Guo (6) and Qi–Mortici §1.1. -/
noncomputable def Q (x : ℝ) : ℝ :=
  Real.exp (logDeriv Real.Gamma (x + 1)) - x

/-- Complete monotonicity on the positive half-line, as asked by Qi and Mortici. -/
def claim : Prop := D5.S3.Analytic.ExpRatioCM.Defs.CompletelyMonotoneOn Q

private def halfPlane : Set ℂ := {z | 0 < z.re}

private lemma isOpen_halfPlane : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma digamma_analytic : AnalyticOnNhd ℂ Complex.digamma halfPlane := by
  have hGamma : AnalyticOnNhd ℂ Complex.Gamma halfPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_halfPlane
    intro z hz
    exact (Complex.hasDerivAt_Gamma_of_re_pos hz).differentiableAt.differentiableWithinAt
  intro z hz
  exact (hGamma.deriv z hz).div (hGamma z hz) (Complex.Gamma_ne_zero_of_re_pos hz)

private lemma digamma_ofReal {s : ℝ} (hs : 0 < s) :
    Complex.digamma (s : ℂ) = (logDeriv Real.Gamma s : ℝ) := by
  have hc := (Complex.hasDerivAt_Gamma_of_re_pos (s := (s : ℂ)) (by simpa using hs)).differentiableAt.hasDerivAt
  have hr := (Real.hasDerivAt_Gamma_of_pos hs).differentiableAt.hasDerivAt
  have hco := hc.comp_ofReal
  have heq : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => (Real.Gamma y : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [heq] at hco
  simp only [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.ofReal_div,
    hco.unique hr.ofReal_comp]

private noncomputable def complexExpDigamma (z : ℂ) : ℂ := Complex.exp (Complex.digamma z)

private noncomputable def expDigamma (s : ℝ) : ℝ := (complexExpDigamma s).re

private lemma complexExpDigamma_analytic : AnalyticOnNhd ℂ complexExpDigamma halfPlane :=
  fun z hz => analyticAt_cexp.comp (digamma_analytic z hz)

private lemma expDigamma_eq {s : ℝ} (hs : 0 < s) :
    expDigamma s = Real.exp (logDeriv Real.Gamma s) := by
  simp [expDigamma, complexExpDigamma, digamma_ofReal hs, ← Complex.ofReal_exp]

private lemma expDigamma_smooth {n : ℕ∞} {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ n expDigamma s :=
  (complexExpDigamma_analytic (s : ℂ) (by simpa [halfPlane] using hs)).contDiffAt.real_of_complex

private noncomputable def extension (s : ℝ) : ℝ := expNegInvGlue s * expDigamma (s + 1)

private lemma extension_smooth {n : ℕ∞} {s : ℝ} (hs : -1 < s) :
    ContDiffAt ℝ n extension s := by
  exact expNegInvGlue.contDiff.contDiffAt.mul
    ((expDigamma_smooth (show 0 < s + 1 by linarith)).comp (f := fun t : ℝ => t + 1) s
      (contDiffAt_id.add contDiffAt_const))

private lemma extension_eq : EqOn extension expDigamma (Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  have hnot (m : ℕ) : (s : ℂ) ≠ -(m : ℂ) := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hψ : Complex.digamma (s : ℂ) =
      Complex.digamma ((s : ℂ) + 1) + -(s : ℂ)⁻¹ := by
    rw [Complex.digamma_apply_add_one _ hnot]
    abel
  have hfactor : expDigamma s = Real.exp (-s⁻¹) * expDigamma (s + 1) := by
    unfold expDigamma complexExpDigamma
    rw [hψ, Complex.exp_add, mul_comm, Complex.ofReal_add, Complex.ofReal_one,
      ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  simpa [extension, expNegInvGlue, not_le.mpr hs'] using hfactor.symm

private lemma extension_flat (k : ℕ) : iteratedDeriv k extension 0 = 0 := by
  have h : EqOn extension (fun _ => (0 : ℝ)) (Iic 0) :=
    fun s hs => by simp [extension, expNegInvGlue.zero_of_nonpos (show s ≤ 0 from hs)]
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
    (extension_smooth (n := k) (s := 0) (by norm_num)) (by simp)]
  rw [iteratedDerivWithin_congr h (by simp)]
  simp

private lemma some_iteratedDeriv_pos (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ s ∈ Ioo 0 b, 0 < iteratedDeriv k expDigamma s := by
  have descend (k : ℕ) :
      (∀ s ∈ Ioo 0 b, iteratedDeriv k extension s ≤ 0) → False := by
    induction k with
    | zero =>
      intro h
      have hs : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
      have hpos : 0 < extension (b / 2) := by
        rw [extension_eq hs.1, expDigamma_eq hs.1]
        exact Real.exp_pos _
      exact hpos.not_ge (h _ hs)
    | succ k ih =>
      intro h
      apply ih
      intro s hs
      have hiter : iteratedDeriv k extension =
          fun u => iteratedFDeriv ℝ k extension u (fun _ => 1) :=
        funext fun _ => iteratedDeriv_eq_iteratedFDeriv
      have hanti : AntitoneOn (iteratedDeriv k extension) (Icc 0 b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
        · intro t ht
          have hsmooth : ContDiffAt ℝ (k : ℕ∞) extension t := extension_smooth (by linarith [ht.1])
          rw [hiter]
          have hcont := hsmooth.continuousAt_iteratedFDeriv (k := k) (by simp)
          exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ
            (fun _ => 1)).continuous.continuousAt.comp hcont).continuousWithinAt
        · rw [interior_Icc]
          intro t ht
          have hsmooth : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞) extension t :=
            extension_smooth (by linarith [ht.1])
          rw [hiter]
          exact ((hsmooth.differentiableAt_iteratedFDeriv (m := k)
            (by exact_mod_cast Nat.lt_succ_self k)).continuousMultilinear_apply_const
              (fun _ => 1)).differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          rw [← iteratedDeriv_succ]
          exact h t ht
      exact (hanti ⟨le_rfl, hb.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le).trans_eq (extension_flat k)
  by_contra! h
  apply descend k
  intro s hs
  rw [extension_eq.iteratedDeriv_of_isOpen isOpen_Ioi k hs.1]
  exact h s hs

private lemma analytic_iteratedDeriv {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f halfPlane)
    (k : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv k f) halfPlane := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterated_deriv k

private lemma analytic_iterated_restrict {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f halfPlane)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k (fun t : ℝ => (f t).re) s = (iteratedDeriv k f (s : ℂ)).re := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have heq : (iteratedDeriv k (fun t : ℝ => (f t).re)) =ᶠ[𝓝 s]
        fun t : ℝ => (iteratedDeriv k f (t : ℂ)).re := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact ih ht
    have h :
        DifferentiableAt ℂ (iteratedDeriv k f) (s : ℂ) :=
      (analytic_iteratedDeriv hf k (s : ℂ) (by simpa [halfPlane] using hs)).differentiableAt
    rw [iteratedDeriv_succ, iteratedDeriv_succ, heq.deriv_eq]
    exact h.hasDerivAt.real_of_complex.deriv

private lemma iteratedDeriv_Q {x : ℝ} (hx : -1 < x) {k : ℕ} (hk : 2 ≤ k) :
    iteratedDeriv k Q x = iteratedDeriv k expDigamma (x + 1) := by
  have heq : Q =ᶠ[𝓝 x] fun t : ℝ => expDigamma (t + 1) - t := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [Q, expDigamma_eq (s := t + 1) (by linarith)]
  rw [heq.iteratedDeriv_eq k, iteratedDeriv_fun_sub, iteratedDeriv_comp_add_const]
  · simp [iteratedDeriv_fun_id, show k ≠ 0 by omega, show k ≠ 1 by omega]
  · exact (expDigamma_smooth (show 0 < x + 1 by linarith)).comp (f := fun t : ℝ => t + 1) x
      (contDiffAt_id.add contDiffAt_const)
  · exact contDiffAt_id

private lemma signed_term_nonneg {d v : ℝ} (hd : 0 ≤ d) (n : ℕ)
    (hv : 0 ≤ (-1 : ℝ) ^ n * v) :
    0 ≤ (n.factorial : ℝ)⁻¹ * (-d)^n * v := by
  rw [show -d = (-1) * d by ring, mul_pow]
  have heq : (n.factorial : ℝ)⁻¹ * ((-1 : ℝ)^n * d^n) * v =
      ((n.factorial : ℝ)⁻¹ * d^n) * ((-1 : ℝ)^n * v) := by ring
  rw [heq]
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hd _)) hv

private lemma signed_taylor {k : ℕ} {s₀ s : ℝ} (hs : 0 < s) (hlt : s < s₀)
    (h : ∀ n : ℕ, 0 ≤ (-1 : ℝ) ^ (k + n) * iteratedDeriv (k + n) expDigamma s₀) :
    0 ≤ (-1 : ℝ)^k * iteratedDeriv k expDigamma s := by
  have hs₀ := hs.trans hlt
  have hball : Metric.ball (s₀ : ℂ) s₀ ⊆ halfPlane := by
    intro z hz
    have hn : ‖z - (s₀ : ℂ)‖ < s₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have habs := Complex.abs_re_le_norm (z - (s₀ : ℂ))
    have hr : |z.re - s₀| < s₀ := by simpa using habs.trans_lt hn
    exact (by linarith [(abs_lt.mp hr).1] : 0 < z.re)
  have hz : (s : ℂ) ∈ Metric.ball (s₀ : ℂ) s₀ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hlt)]
    linarith
  have ha := analytic_iteratedDeriv complexExpDigamma_analytic k
  have ht := Complex.hasSum_taylorSeries_on_ball (ha.differentiableOn.mono hball) hz
  have hr := (Complex.hasSum_re ht).mul_left ((-1 : ℝ)^k)
  rw [← analytic_iterated_restrict complexExpDigamma_analytic k hs] at hr
  have hsum := hr.tsum_eq
  change _ = (-1 : ℝ)^k * iteratedDeriv k expDigamma s at hsum
  rw [← hsum]
  apply tsum_nonneg
  intro n
  have hv :
      0 ≤ (-1 : ℝ)^n * ((-1 : ℝ)^k * iteratedDeriv (k + n) expDigamma s₀) := by
    simpa [pow_add, mul_left_comm, mul_assoc] using h n
  have heq :
      (-1 : ℝ)^k *
        (((n.factorial : ℂ)⁻¹ • ((s : ℂ) - (s₀ : ℂ))^n •
          iteratedDeriv n (iteratedDeriv k complexExpDigamma) (s₀ : ℂ))).re =
        (n.factorial : ℝ)⁻¹ * (-(s₀ - s))^n *
          ((-1 : ℝ)^k * iteratedDeriv (k + n) expDigamma s₀) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
      ← Complex.ofReal_pow]
    simp only [smul_eq_mul, Complex.re_ofReal_mul]
    have hiter : iteratedDeriv n (iteratedDeriv k complexExpDigamma) =
        iteratedDeriv (k + n) complexExpDigamma := by
      simp only [iteratedDeriv_eq_iterate, add_comm k n, Function.iterate_add_apply]
    have hreal := analytic_iterated_restrict complexExpDigamma_analytic (k + n) hs₀
    change iteratedDeriv (k + n) expDigamma s₀ = _ at hreal
    rw [hiter, ← hreal]
    ring
  change 0 ≤ (-1 : ℝ)^k * (((n.factorial : ℂ)⁻¹ •
    ((s : ℂ) - (s₀ : ℂ))^n • iteratedDeriv n (iteratedDeriv k complexExpDigamma) (s₀ : ℂ))).re
  rw [heq]
  exact signed_term_nonneg (sub_nonneg.mpr hlt.le) n hv

private lemma late_sign_failure {x : ℝ} (hx : -1 < x) (N : ℕ) :
    ∃ k ≥ N, (-1 : ℝ)^k * iteratedDeriv k Q x < 0 := by
  by_contra! h
  let k := 2 * N + 3
  have hk : Odd k := ⟨N + 1, by dsimp [k]; omega⟩
  have hx' : 0 < x + 1 := by linarith
  obtain ⟨s, hs, hpos⟩ := some_iteratedDeriv_pos k hx'
  have hnonneg := signed_taylor hs.1 hs.2 (k := k) fun n => by
    rw [← iteratedDeriv_Q hx (show 2 ≤ k + n by dsimp [k]; omega)]
    exact h (k + n) (by dsimp [k]; omega)
  rw [hk.neg_one_pow, neg_one_mul] at hnonneg
  linarith

/-- Complete monotonicity fails already on the positive half-line. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨k, _, hk⟩ := late_sign_failure (x := 1) (by norm_num) 0
  exact hk.not_ge (h.2 k 1 zero_lt_one)

end D5.S3.Analytic.QiGuoExpDigamma.Refutation
