/- GID: D5/S3/Analytic/MomentMinors/SpectralCoalescence
   generality: G
   mirror-B: D5/B/S3/Analytic/MomentMinors/SpectralCoalescence
   mirror-E: none(waiver:three-point-spectral-coalescence)
   anchors: []
   utility: none
   digest: The normalized three-point spectral determinant converges uniformly over the lag to the variance-corrected curvature. -/
module

public import D5.S3.Analytic.MomentMinors.SpectralMomentRecovery
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Coalescence of a spectral three-point reading -/

open Asymptotics Filter MeasureTheory Set
open scoped Topology Matrix BigOperators ComplexConjugate Asymptotics

namespace D5.S3.Analytic.MomentMinors.SpectralCoalescence

open SpectralMomentRecovery

@[expose] public section

noncomputable section

/-- The characteristic-function determinant at probes zero, t minus half the separation,
and t plus half the separation. -/
def threePointDeterminant (μ : Measure ℝ) (t h : ℝ) : ℂ :=
  let probes : Fin 3 → ℝ := ![0, t - h / 2, t + h / 2]
  (Matrix.of fun i j => charFun μ (probes j - probes i)).det

private theorem determinant_factorization (a b c : ℂ) :
    (!![1, a, b; conj a, 1, c; conj b, conj c, 1] : Matrix (Fin 3) (Fin 3) ℂ).det =
      (((1 - Complex.normSq a) * (1 - Complex.normSq c) -
        Complex.normSq (b - a * c) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.det_fin_three, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im] <;> ring

private theorem three_point_factorization (μ : Measure ℝ) [IsProbabilityMeasure μ] (t h : ℝ) :
    threePointDeterminant μ t h =
      (((1 - Complex.normSq (charFun μ (t - h / 2))) * (1 - Complex.normSq (charFun μ h)) -
        Complex.normSq (charFun μ (t + h / 2) -
          charFun μ (t - h / 2) * charFun μ h) : ℝ) : ℂ) := by
  let a := charFun μ (t - h / 2)
  let b := charFun μ (t + h / 2)
  let c := charFun μ h
  have h12 : (t + h / 2) - (t - h / 2) = h := by ring
  have h21 : (t - h / 2) - (t + h / 2) = -h := by ring
  have h10 : charFun μ (h / 2 - t) = conj (charFun μ (t - h / 2)) := by
    rw [show h / 2 - t = -(t - h / 2) by ring, charFun_neg]
  have h20 : charFun μ (-(h / 2) + -t) = conj (charFun μ (t + h / 2)) := by
    rw [show -(h / 2) + -t = -(t + h / 2) by ring, charFun_neg]
  unfold threePointDeterminant
  dsimp only
  rw [show (Matrix.of fun i j : Fin 3 =>
      charFun μ (![0, t - h / 2, t + h / 2] j - ![0, t - h / 2, t + h / 2] i)) =
      (!![1, a, b; conj a, 1, c; conj b, conj c, 1] : Matrix (Fin 3) (Fin 3) ℂ) by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, b, c, h10, h12, h20, h21, zero_sub, charFun_neg, charFun_zero]]
  exact determinant_factorization a b c

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem derivative_at_zero (hm : MemLp id 2 μ) :
    deriv (charFun μ) 0 = Complex.I * (moment μ 1 : ℂ) := by
  have hm1 : MemLp id (1 : ℕ) μ := hm.mono_exponent (by norm_num)
  simpa [iteratedDeriv_one, moment] using iteratedDeriv_charFun_zero (n := 1) hm1

private theorem second_taylor (hm : MemLp id 2 μ) (h : ℝ) :
    taylorWithinEval (charFun μ) 2 univ 0 h =
      1 + (h : ℂ) * (Complex.I * (moment μ 1 : ℂ)) -
        (h : ℂ)^2 * (moment μ 2 : ℂ) / 2 := by
  rw [taylorWithinEval_charFun_zero (n := 2) hm]
  have hI : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  simp [Finset.sum_range_succ, moment]
  ring_nf
  rw [hI]
  ring

private theorem first_quotient (hm : MemLp id 2 μ) :
    Tendsto (fun h : ℝ => (charFun μ h - 1) / (h : ℂ)) (𝓝[≠] (0 : ℝ))
      (𝓝 (Complex.I * (moment μ 1 : ℂ))) := by
  have hd := ((contDiff_charFun (n := 2) hm).differentiable (by simp) 0).hasDerivAt
  rw [derivative_at_zero hm] at hd
  simpa [charFun_zero, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    using hd.tendsto_slope_zero

private theorem real_defect (hm : MemLp id 2 μ) :
    Tendsto (fun h : ℝ => (1 - (charFun μ h).re) / h^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (moment μ 2 / 2)) := by
  have h := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun (n := 2) hm)
  simp only [second_taylor hm, sub_zero] at h
  have hr :
      (fun h : ℝ => charFun μ h - (1 + (h : ℂ) * (Complex.I * (moment μ 1 : ℂ)) -
        (h : ℂ)^2 * (moment μ 2 : ℂ) / 2)) =o[𝓝 (0 : ℝ)]
      (fun h : ℝ => (h : ℂ)^2) := by
    rw [← isLittleO_norm_right] at h ⊢
    simpa [norm_pow] using h
  have ht := hr.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp ht
  have hp := (tendsto_const_nhds.sub hre :
    Tendsto _ _ (𝓝 (moment μ 2 / 2 - (0 : ℂ).re)))
  simp only [Complex.zero_re, sub_zero] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  change moment μ 2 / 2 -
    ((charFun μ h - (1 + (h : ℂ) * (Complex.I * (moment μ 1 : ℂ)) -
      (h : ℂ)^2 * (moment μ 2 : ℂ) / 2)) / (h : ℂ)^2).re =
      (1 - (charFun μ h).re) / h^2
  rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  field_simp [hh']
  ring

private theorem power_defect (hm : MemLp id 2 μ) :
    Tendsto (fun h : ℝ => (1 - Complex.normSq (charFun μ h)) / h^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (moment μ 2 - (moment μ 1)^2)) := by
  have hnorm := (Complex.continuous_normSq.tendsto _).comp (first_quotient hm)
  rw [Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal] at hnorm
  simp only [← pow_two] at hnorm
  have hconst : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 2) :=
    tendsto_const_nhds
  have ht := (hconst.mul (real_defect hm)).sub hnorm
  have ht' : (2 : ℝ) * (moment μ 2 / 2) - (moment μ 1)^2 =
      moment μ 2 - (moment μ 1)^2 := by ring
  rw [ht'] at ht
  refine ht.congr' (Eventually.of_forall fun h => ?_)
  change 2 * ((1 - (charFun μ h).re) / h^2) -
    Complex.normSq ((charFun μ h - 1) / (h : ℂ)) =
      (1 - Complex.normSq (charFun μ h)) / h^2
  rw [Complex.normSq_div, Complex.normSq_ofReal, ← pow_two, ← mul_div_assoc, ← sub_div]
  congr 1
  simp [Complex.normSq_apply]
  ring

private theorem iterated_bound {n : ℕ} (hm : MemLp id n μ) (t : ℝ) :
    ‖iteratedDeriv n (charFun μ) t‖ ≤ ∫ x : ℝ, ‖x‖ ^ n ∂μ := by
  rw [iteratedDeriv_charFun hm, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  calc
    _ ≤ ∫ x : ℝ, ‖(x : ℂ) ^ n * Complex.exp (t * x * Complex.I)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      congr with x
      rw [norm_mul, norm_pow, Complex.norm_real, ← Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem charFun_deriv_bound (hm : MemLp id 2 μ) (t : ℝ) :
    ‖deriv (charFun μ) t‖ ≤ ∫ x : ℝ, ‖x‖ ∂μ := by
  have hm1 : MemLp id (1 : ℕ) μ := hm.mono_exponent (by norm_num)
  simpa [iteratedDeriv_one] using iterated_bound hm1 t

private theorem smooth_deriv (hm : MemLp id 2 μ) :
    Differentiable ℝ (deriv (charFun μ)) := by
  have h : ContDiff ℝ (1 + 1) (charFun μ) := by
    rw [show (1 + 1 : WithTop ℕ∞) = 2 by norm_num]
    exact contDiff_charFun (n := 2) hm
  exact h.deriv'.differentiable (by norm_num)

private theorem charFun_sub_bound (hm : MemLp id 2 μ) (x y : ℝ) :
    ‖charFun μ y - charFun μ x‖ ≤ (∫ w : ℝ, ‖w‖ ∂μ) * ‖y - x‖ :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (contDiff_charFun (n := 2) hm).differentiable (by simp) t)
    (fun t _ => charFun_deriv_bound hm t) (mem_univ x) (mem_univ y)

private theorem deriv_sub_bound (hm : MemLp id 2 μ) (x y : ℝ) :
    ‖deriv (charFun μ) y - deriv (charFun μ) x‖ ≤
      (∫ w : ℝ, ‖w‖ ^ 2 ∂μ) * ‖y - x‖ :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ => smooth_deriv hm t)
    (fun t _ => by simpa [iteratedDeriv_succ, iteratedDeriv_one] using iterated_bound hm t)
    (mem_univ x) (mem_univ y)

private theorem symmetric_defect (hm : MemLp id 2 μ) (t h : ℝ) (hh : h ≠ 0) :
    ‖(charFun μ (t + h / 2) - charFun μ (t - h / 2)) / (h : ℂ) -
      deriv (charFun μ) t‖ ≤ (∫ x : ℝ, ‖x‖ ^ 2 ∂μ) * ‖h‖ / 2 := by
  let f := charFun μ
  let Q := ∫ x : ℝ, ‖x‖ ^ 2 ∂μ
  let D := fun s : ℝ => f (t + s / 2) - f (t - s / 2) - (s : ℂ) * deriv f t
  let D' := fun s : ℝ =>
    (1 / 2 : ℝ) • (deriv f (t + s / 2) - deriv f t) +
      (1 / 2 : ℝ) • (deriv f (t - s / 2) - deriv f t)
  have hd : ∀ s, HasDerivAt D (D' s) s := by
    intro s
    have hf : Differentiable ℝ f := (contDiff_charFun (n := 2) hm).differentiable (by simp)
    have hp : HasDerivAt (fun u : ℝ => t + u / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id s).div_const 2).const_add t
    have hn : HasDerivAt (fun u : ℝ => t - u / 2) (-(1 / 2)) s := by
      simpa using ((hasDerivAt_id s).div_const 2).const_sub t
    have hlin := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (deriv f t)
    convert ((hf _).hasDerivAt.scomp s hp |>.sub ((hf _).hasDerivAt.scomp s hn)).sub hlin using 1
    · funext u
      change f (t + u / 2) - f (t - u / 2) - (u : ℂ) * deriv f t =
        f (t + u / 2) - f (t - u / 2) - (u : ℂ) * deriv f t
      rfl
    · simp [D', Complex.real_smul]
      ring
  have hQ : 0 ≤ Q := integral_nonneg fun x => pow_nonneg (norm_nonneg x) 2
  have hbound (s : ℝ) (hs : s ∈ Metric.closedBall (0 : ℝ) ‖h‖) :
      ‖D' s‖ ≤ Q * ‖h‖ / 2 := by
    have hs' : ‖s‖ ≤ ‖h‖ := mem_closedBall_zero_iff.mp hs
    have hp := deriv_sub_bound hm t (t + s / 2)
    have hn := deriv_sub_bound hm t (t - s / 2)
    rw [show t + s / 2 - t = s / 2 by ring, norm_div, show ‖(2 : ℝ)‖ = 2 by norm_num] at hp
    rw [show t - s / 2 - t = -(s / 2) by ring, norm_neg, norm_div,
      show ‖(2 : ℝ)‖ = 2 by norm_num] at hn
    calc
      _ ≤ ‖(1 / 2 : ℝ) • (deriv f (t + s / 2) - deriv f t)‖ +
          ‖(1 / 2 : ℝ) • (deriv f (t - s / 2) - deriv f t)‖ := norm_add_le _ _
      _ ≤ Q * ‖h‖ / 2 := by
        simp only [norm_smul, Real.norm_eq_abs (1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hQs : Q * ‖s‖ ≤ Q * ‖h‖ := mul_le_mul_of_nonneg_left hs' hQ
        change ‖deriv f (t + s / 2) - deriv f t‖ ≤ Q * (‖s‖ / 2) at hp
        change ‖deriv f (t - s / 2) - deriv f t‖ ≤ Q * (‖s‖ / 2) at hn
        linarith
  have hzero : (0 : ℝ) ∈ Metric.closedBall 0 ‖h‖ := by
    rw [mem_closedBall_zero_iff, norm_zero]
    exact norm_nonneg _
  have hmem : h ∈ Metric.closedBall 0 ‖h‖ := mem_closedBall_zero_iff.mpr le_rfl
  have hD := (convex_closedBall (0 : ℝ) ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hbound hzero hmem
  have h0 : D 0 = 0 := by simp [D]
  rw [h0, sub_zero, sub_zero] at hD
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  change ‖(f (t + h / 2) - f (t - h / 2)) / (h : ℂ) - deriv f t‖ ≤ Q * ‖h‖ / 2
  rw [show (f (t + h / 2) - f (t - h / 2)) / (h : ℂ) - deriv f t =
      D h / (h : ℂ) by dsimp [D]; field_simp]
  rw [norm_div, Complex.norm_real, div_le_iff₀ (norm_pos_iff.mpr hh)]
  exact hD

private theorem uniform_of_error {A E : Type*} [SeminormedAddCommGroup E]
    {F : ℝ → A → E} {f : A → E} {e : ℝ → ℝ}
    (he : Tendsto e (𝓝[≠] (0 : ℝ)) (𝓝 0))
    (hb : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ t, ‖F h t - f t‖ ≤ e h) :
    TendstoUniformly F f (𝓝[≠] (0 : ℝ)) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hb, he.eventually_lt_const hε] with h hb hm t
  rw [dist_comm, dist_eq_norm]
  exact (hb t).trans_lt hm

private theorem uniform_mul {ι A E : Type*} [NormedRing E] {l : Filter ι}
    {F G : ι → A → E} {f g : A → E}
    (hF : TendstoUniformly F f l) (hG : TendstoUniformly G g l)
    {C D : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D) :
    TendstoUniformly (fun i x => F i x * G i x) (fun x => f x * g x) l := by
  simp only [Metric.tendstoUniformly_iff, dist_comm (f _), dist_comm (g _), dist_eq_norm] at hF hG
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  let B := max 1 (max (C + 1) D)
  let δ := min 1 (ε / (2 * B))
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hCB : C + 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hDB : D ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hε' : B * δ + δ * B ≤ ε := by
    have h : δ ≤ ε / (2 * B) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp h
    linarith
  filter_upwards [hF δ hδ, hG δ hδ] with i hF hG x
  rw [dist_comm, dist_eq_norm]
  have hFi : ‖F i x‖ ≤ B := calc
    _ = ‖(F i x - f x) + f x‖ := by rw [sub_add_cancel]
    _ ≤ ‖F i x - f x‖ + ‖f x‖ := norm_add_le _ _
    _ ≤ C + 1 := by
      have h := (hF x).le.trans (min_le_left (1 : ℝ) (ε / (2 * B)))
      linarith [hC x]
    _ ≤ B := hCB
  rw [show F i x * G i x - f x * g x =
      F i x * (G i x - g x) + (F i x - f x) * g x by noncomm_ring]
  calc
    _ ≤ ‖F i x * (G i x - g x)‖ + ‖(F i x - f x) * g x‖ := norm_add_le _ _
    _ ≤ B * ‖G i x - g x‖ + ‖F i x - f x‖ * B :=
      add_le_add ((norm_mul_le _ _).trans (by gcongr))
        ((norm_mul_le _ _).trans (by gcongr; exact (hD x).trans hDB))
    _ < B * δ + δ * B := add_lt_add
      (mul_lt_mul_of_pos_left (hG x) hB0) (mul_lt_mul_of_pos_right (hF x) hB0)
    _ ≤ ε := hε'

private theorem uniform_norm {ι A E : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    {F : ι → A → E} {f : A → E} (h : TendstoUniformly F f l) :
    TendstoUniformly (fun i x => ‖F i x‖) (fun x => ‖f x‖) l := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with i hi x
  exact (dist_norm_norm_le _ _).trans_lt (by simpa [dist_eq_norm] using hi x)

private theorem uniform_normSq {ι A : Type*} {l : Filter ι} {F : ι → A → ℂ}
    {f : A → ℂ} (h : TendstoUniformly F f l) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    TendstoUniformly (fun i x => Complex.normSq (F i x)) (fun x => Complex.normSq (f x)) l := by
  simpa only [← pow_two, Complex.sq_norm] using
    uniform_mul (uniform_norm h) (uniform_norm h) (by simpa using hC) (by simpa using hC)

private theorem uniform_charFun_shift (hm : MemLp id 2 μ) :
    TendstoUniformly (fun h t : ℝ => charFun μ (t - h / 2)) (charFun μ) (𝓝[≠] (0 : ℝ)) := by
  apply uniform_of_error (e := fun h => (∫ x : ℝ, ‖x‖ ∂μ) * ‖h‖ / 2)
  · have h : Continuous (fun h : ℝ => (∫ x : ℝ, ‖x‖ ∂μ) * ‖h‖ / 2) := by fun_prop
    simpa using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  · exact Eventually.of_forall fun h t => by
      simpa [show t - h / 2 - t = -(h / 2) by ring, norm_div, mul_div_assoc] using
        charFun_sub_bound hm t (t - h / 2)

private theorem uniform_mixed_quotient (hm : MemLp id 2 μ) :
    TendstoUniformly
      (fun h t : ℝ => (charFun μ (t + h / 2) - charFun μ (t - h / 2) * charFun μ h) /
        (h : ℂ))
      (fun t => deriv (charFun μ) t - charFun μ t * (Complex.I * (moment μ 1 : ℂ)))
      (𝓝[≠] (0 : ℝ)) := by
  have hsymm : TendstoUniformly
      (fun h t : ℝ => (charFun μ (t + h / 2) - charFun μ (t - h / 2)) / (h : ℂ))
      (deriv (charFun μ)) (𝓝[≠] (0 : ℝ)) := by
    apply uniform_of_error (e := fun h => (∫ x : ℝ, ‖x‖ ^ 2 ∂μ) * ‖h‖ / 2)
    · have h : Continuous (fun h : ℝ => (∫ x : ℝ, ‖x‖ ^ 2 ∂μ) * ‖h‖ / 2) := by fun_prop
      simpa using (h.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with h hh t using symmetric_defect hm t h hh
  have hfirst : TendstoUniformly (fun h (_ : ℝ) => (charFun μ h - 1) / (h : ℂ))
      (fun _ => Complex.I * (moment μ 1 : ℂ)) (𝓝[≠] (0 : ℝ)) :=
    (first_quotient hm).tendstoUniformly_const
  have hs := hsymm.sub (uniform_mul (uniform_charFun_shift hm) hfirst
    (norm_charFun_le_one (μ := μ)) (fun _ => le_rfl))
  convert hs using 1
  funext h t
  simp only [Pi.sub_apply]
  rw [← mul_div_assoc, ← sub_div]
  ring

/-- The two-sided coalescence limit uniformly over all lags for a fixed probability law. -/
theorem tendsto_threePointDeterminant (hm : MemLp id 2 μ) :
    TendstoUniformly (fun h t : ℝ => threePointDeterminant μ t h / (h : ℂ)^2)
      (fun t => (((moment μ 2 - (moment μ 1)^2) * (1 - Complex.normSq (charFun μ t)) -
        Complex.normSq (deriv (charFun μ) t - charFun μ t * (Complex.I * (moment μ 1 : ℂ)))) : ℝ))
      (𝓝[≠] (0 : ℝ)) := by
  have hnorm : ∀ t, ‖charFun μ t‖ ≤ 1 := norm_charFun_le_one
  have hOne : TendstoUniformly (fun _ _ : ℝ => (1 : ℝ)) (fun _ => 1) (𝓝[≠] (0 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 1))
      |>.tendstoUniformly_const
  have hA : TendstoUniformly (fun h t : ℝ => 1 - Complex.normSq (charFun μ (t - h / 2)))
      (fun t => 1 - Complex.normSq (charFun μ t)) (𝓝[≠] (0 : ℝ)) :=
    hOne.sub (uniform_normSq (uniform_charFun_shift hm) hnorm)
  have hABound (t : ℝ) : ‖1 - Complex.normSq (charFun μ t)‖ ≤ 1 := by
    rw [← Complex.sq_norm, Real.norm_eq_abs, abs_of_nonneg]
    · nlinarith [norm_nonneg (charFun μ t)]
    · have h1 := hnorm t
      nlinarith [norm_nonneg (charFun μ t)]
  have hB : TendstoUniformly (fun h (_ : ℝ) => (1 - Complex.normSq (charFun μ h)) / h^2)
      (fun _ => moment μ 2 - (moment μ 1)^2) (𝓝[≠] (0 : ℝ)) :=
    (power_defect hm).tendstoUniformly_const
  have hCBound (t : ℝ) :
      ‖deriv (charFun μ) t - charFun μ t * (Complex.I * (moment μ 1 : ℂ))‖ ≤
        (∫ x : ℝ, ‖x‖ ∂μ) + ‖Complex.I * (moment μ 1 : ℂ)‖ := calc
    _ ≤ ‖deriv (charFun μ) t‖ + ‖charFun μ t * (Complex.I * (moment μ 1 : ℂ))‖ :=
      norm_sub_le _ _
    _ ≤ _ := add_le_add (charFun_deriv_bound hm t) (by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hnorm t))
  have hR := (uniform_mul hB hA (fun _ => le_rfl) hABound).sub
    (uniform_normSq (uniform_mixed_quotient hm) hCBound)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hR ε hε] with h hh t
  rw [three_point_factorization, dist_eq_norm, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real]
  have hdiv :
      ((1 - Complex.normSq (charFun μ (t - h / 2))) * (1 - Complex.normSq (charFun μ h)) -
        Complex.normSq (charFun μ (t + h / 2) - charFun μ (t - h / 2) * charFun μ h)) / h ^ 2 =
      (1 - Complex.normSq (charFun μ h)) / h ^ 2 * (1 - Complex.normSq (charFun μ (t - h / 2))) -
        Complex.normSq ((charFun μ (t + h / 2) - charFun μ (t - h / 2) * charFun μ h) /
          (h : ℂ)) := by
    rw [Complex.normSq_div, Complex.normSq_ofReal, ← pow_two, sub_div, div_mul_eq_mul_div]
    ring
  rw [hdiv]
  simpa only [dist_eq_norm, Pi.sub_apply] using hh t

end

end

end D5.S3.Analytic.MomentMinors.SpectralCoalescence
