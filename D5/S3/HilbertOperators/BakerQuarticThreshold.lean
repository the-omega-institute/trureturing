/- GID: D5/S3/HilbertOperators/BakerQuarticThreshold
   generality: I
   mirror-B: D5/B/S3/HilbertOperators/BakerQuarticThreshold
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Baker's normalized quartic integral operator has spectral threshold one. -/

import D5.S3.HilbertOperators.BakerQuarticGramNegativity
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.StarOrder

namespace D5.S3.HilbertOperators.BakerQuarticThreshold

open D5.S3.HilbertOperators.BakerQuarticGramNegativity

section

open Filter Finset Topology
open scoped Matrix

private lemma den_ge_one {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    1 ≤ denominator a x y := by
  unfold denominator
  linarith [sq_nonneg (x-y), mul_nonneg ha (sq_nonneg (x^2+y^2))]

private noncomputable def factor (a x : ℝ) : ℝ := (x + a / 2)^2 + 1 / 4

private lemma factor_pos (a x : ℝ) : 0 < factor a x := by
  unfold factor
  positivity

private lemma factor_identity {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    (factor 1 (Real.sqrt a * x) + factor 1 (Real.sqrt a * y)) *
      (factor (-1) (Real.sqrt a * x) + factor (-1) (Real.sqrt a * y)) =
      a * denominator a x y + 1 - a := by
  have h := Real.sq_sqrt ha
  unfold factor denominator
  linear_combination (x^2 + y^2 - 2*x*y +
    ((Real.sqrt a)^2 + a) * (x^2 + y^2)^2) * h

private lemma psd_rankOne {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (Matrix.of fun i j => f i * f j).PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star f using 1
  rfl

private lemma psd_scaled {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  exact hA.smul hc

private lemma psd_of_series {ι : Type*} [Fintype ι] (S : ℕ → Matrix ι ι ℝ)
    (hS : ∀ n, (S n).PosSemidef) (A : Matrix ι ι ℝ)
    (h : ∀ i j, HasSum (fun n => S n i j) (A i j)) :
    A.PosSemidef := by
  have hsum : Tendsto (fun n : ℕ => ∑ k ∈ range n, S k) atTop (𝓝 A) := by
    change Tendsto (fun n : ℕ => (∑ k ∈ range n, S k : ι → ι → ℝ)) atTop (𝓝 (A : ι → ι → ℝ))
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (h i j).tendsto_sum_nat.congr'
      (Eventually.of_forall fun n => (Matrix.sum_apply _ _ _ _).symm)
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hsum
    (Eventually.of_forall fun n => Matrix.posSemidef_sum _ fun k _ => hS k)

private lemma psd_cauchy {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) :
    (Matrix.of fun i j => (f i + f j)⁻¹).PosSemidef := by
  let u (i : ι) := (f i - 1) / (f i + 1)
  have hu (i : ι) : |u i| < 1 := by
    have hp : 0 < f i + 1 := by linarith [hf i]
    rw [abs_lt]
    exact ⟨(lt_div_iff₀ hp).mpr (by linarith [hf i]),
      (div_lt_iff₀ hp).mpr (by linarith)⟩
  let v (i : ι) (n : ℕ) := u i ^ n / (f i + 1)
  apply psd_of_series (fun n => (2 : ℝ) • (Matrix.of fun i j => v i n * v j n))
  · intro n
    exact psd_scaled (psd_rankOne (fun i => v i n)) (by norm_num : (0 : ℝ) ≤ 2)
  · intro i j
    have hp (k : ι) : f k + 1 ≠ 0 := ne_of_gt (by linarith [hf k])
    have hnorm : ‖u i * u j‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hu i).le (abs_nonneg _)).trans_lt (by simpa [Real.norm_eq_abs] using hu j)
    have hs : HasSum (fun n => (u i * u j)^n) (1 - u i * u j)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hnorm
    have hid : 2 / ((f i + 1) * (f j + 1)) * (1 - u i * u j)⁻¹ =
        (f i + f j)⁻¹ := by
      have hid' : 1 - u i * u j = 2 * (f i + f j) / ((f i + 1) * (f j + 1)) := by
        dsimp [u]
        have hh := mul_ne_zero (hp i) (hp j)
        field_simp [hp i, hp j, hh]
        ring
      rw [hid']
      have hn : f i + f j ≠ 0 := ne_of_gt (add_pos (hf i) (hf j))
      have hh := mul_ne_zero (hp i) (hp j)
      field_simp [hn, hh]
      exact div_self hh
    convert hs.mul_left (2 / ((f i + 1) * (f j + 1))) using 1
    · ext n
      change 2 * (v i n * v j n) = _
      dsimp [v]
      rw [mul_pow]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    · exact hid.symm

private lemma psd_weighted_geometric {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ)
    (hC : C.PosSemidef) {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hc : ∀ i j, ‖r * C i j‖ < 1) :
    (Matrix.of fun i j => a * C i j * (1 - r * C i j)⁻¹).PosSemidef := by
  apply psd_of_series (fun n => Matrix.of fun i j => a * C i j * (r * C i j)^n)
  · intro n
    induction n with
    | zero =>
      convert psd_scaled hC ha using 1
      ext i j
      simp
    | succ n ih =>
      convert ih.hadamard (psd_scaled hC hr) using 1
      ext i j
      simp only [Matrix.of_apply, Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
      ring
  · intro i j
    simpa only [Matrix.of_apply] using
      (hasSum_geometric_of_norm_lt_one (hc i j)).mul_left (a * C i j)

/-- The real Gram matrices of Baker's unnormalized quartic kernel are positive
semidefinite throughout the closed upper endpoint of its positive range. -/
private theorem gram_posSemidef {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (x : ι → ℝ) :
    (Matrix.of fun i j => kernel a (x i) (x j)).PosSemidef := by
  let P := Matrix.of fun i j =>
    (factor 1 (Real.sqrt a * x i) + factor 1 (Real.sqrt a * x j))⁻¹
  let Q := Matrix.of fun i j =>
    (factor (-1) (Real.sqrt a * x i) + factor (-1) (Real.sqrt a * x j))⁻¹
  let C := P ⊙ Q
  have hC : C.PosSemidef :=
    (psd_cauchy _ (fun i => factor_pos _ _)).hadamard
      (psd_cauchy _ (fun i => factor_pos _ _))
  have hden (i j : ι) : 1 ≤ a * denominator a (x i) (x j) + 1 - a := by
    have h := mul_le_mul_of_nonneg_left (den_ge_one ha.le (x i) (x j)) ha.le
    linarith
  have hentry (i j : ι) : C i j = (a * denominator a (x i) (x j) + 1 - a)⁻¹ := by
    simp only [C, P, Q, Matrix.hadamard_apply, Matrix.of_apply, ← mul_inv]
    rw [factor_identity ha.le]
  have hr : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hnorm (i j : ι) : ‖(1 - a) * C i j‖ < 1 := by
    have hp := zero_lt_one.trans_le (hden i j)
    rw [hentry, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr (inv_nonneg.mpr hp.le))]
    rw [← div_eq_mul_inv, div_lt_iff₀ hp, one_mul]
    linarith [mul_pos ha (zero_lt_one.trans_le (den_ge_one ha.le (x i) (x j)))]
  convert psd_weighted_geometric C hC hr ha.le hnorm using 1
  ext i j
  simp only [Matrix.of_apply, kernel, hentry]
  have hd := ne_of_gt (zero_lt_one.trans_le (den_ge_one ha.le (x i) (x j)))
  have hp := ne_of_gt (zero_lt_one.trans_le (hden i j))
  have hh : 1 - (1 - a) * (a * denominator a (x i) (x j) + 1 - a)⁻¹ =
      (a * denominator a (x i) (x j)) / (a * denominator a (x i) (x j) + 1 - a) := by
    field_simp [hp]
    ring
  rw [hh, inv_div]
  field_simp [hd, hp, ha.ne']
  exact (div_self (show denominator a (x i) (x j) * a + 1 - a ≠ 0 by
    rwa [mul_comm])).symm

private theorem denominator_lower_bound {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    min 1 a * ((1 + x^2) * (1 + y^2)) / 2 ≤ denominator a x y := by
  have hm : 0 ≤ min 1 a := le_min zero_le_one ha
  let s := x^2 + y^2
  have h1 : min 1 a ≤ 1 := min_le_left _ _
  have h2 : min 1 a * s^2 ≤ a * s^2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg s)
  have h3 : (1 + x^2) * (1 + y^2) ≤ 2 * (1 + s^2) := by
    dsimp [s]
    nlinarith [sq_nonneg (x^2 + y^2 - 1), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have h4 := mul_le_mul_of_nonneg_left h3 hm
  unfold denominator
  dsimp [s] at h2 h4
  nlinarith [sq_nonneg (x-y)]

end

section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder

noncomputable section

abbrev L2RealLine := Lp ℂ 2 (volume : Measure ℝ)

def RealizesIntegral (a : ℝ) (T : L2RealLine →L[ℂ] L2RealLine) : Prop :=
  ∀ f : L2RealLine, (fun x : ℝ => T f x) =ᵐ[volume]
    fun x => ∫ y : ℝ, (normalizedKernel a x y : ℂ) * f y

private lemma denominator_pos {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    0 < denominator a x y := by
  unfold denominator
  positivity

private lemma normalizedKernel_symm (a x y : ℝ) :
    normalizedKernel a x y = normalizedKernel a y x := by
  unfold normalizedKernel kernel
  congr 2
  unfold denominator
  ring

private lemma normalizedKernel_continuous {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun p : ℝ × ℝ => normalizedKernel a p.1 p.2) := by
  unfold normalizedKernel kernel
  have hd : Continuous (fun p : ℝ × ℝ => denominator a p.1 p.2) := by
    unfold denominator
    fun_prop
  exact (hd.inv₀ (fun p => (denominator_pos ha p.1 p.2).ne')).div_const _

private lemma normalized_gram_quadratic {ι : Type*} [Fintype ι] {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (x : ι → ℝ) (u : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * normalizedKernel a (x i) (x j) * u j := by
  have hm := (gram_posSemidef ha ha1 x).smul (inv_nonneg.mpr Real.pi_pos.le)
  simpa [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, mul_left_comm,
    mul_comm, mul_assoc, normalizedKernel, div_eq_mul_inv] using hm.dotProduct_mulVec_nonneg u

private def kernelCLM (a : ℝ) : Matrix ℝ ℝ (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y => (normalizedKernel a x y : ℂ) • ContinuousLinearMap.id ℂ ℂ

private lemma kernelCLM_apply (a x y : ℝ) (v : ℂ) :
    kernelCLM a x y v = (normalizedKernel a x y : ℂ) * v := by
  simp [kernelCLM]

private lemma kernelCLM_continuous {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun p : ℝ × ℝ => kernelCLM a p.1 p.2) := by
  exact (Complex.continuous_ofReal.comp (normalizedKernel_continuous ha)).smul continuous_const

private lemma kernelCLM_psd {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (kernelCLM a).PosSemidef := by
  classical
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, ?_⟩
  · ext x y
    simp [Matrix.conjTranspose_apply, kernelCLM, ContinuousLinearMap.star_eq_adjoint,
      normalizedKernel_symm a y x, ContinuousLinearMap.adjoint_id]
  · intro v
    let s := v.support
    have hRe := normalized_gram_quadratic ha ha1 (fun i : s => (i : ℝ))
      (fun i => (v i).re)
    have hIm := normalized_gram_quadratic ha ha1 (fun i : s => (i : ℝ))
      (fun i => (v i).im)
    simp only [Finsupp.sum, ← Finset.sum_attach v.support, kernelCLM_apply]
    change 0 ≤ RCLike.re (∑ i : s, ∑ j : s,
      ⟪(normalizedKernel a (j : ℝ) (i : ℝ) : ℂ) * v i, v j⟫_ℂ)
    have hexpand (i j : s) :
        (⟪(normalizedKernel a (j : ℝ) (i : ℝ) : ℂ) * v i, v j⟫_ℂ).re =
          (v i).re * normalizedKernel a (i : ℝ) (j : ℝ) * (v j).re +
          (v i).im * normalizedKernel a (i : ℝ) (j : ℝ) * (v j).im := by
      rw [RCLike.inner_apply']
      rw [normalizedKernel_symm a (j : ℝ) (i : ℝ)]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    change 0 ≤ Complex.reCLM _
    simp_rw [map_sum, Complex.reCLM_apply, hexpand, Finset.sum_add_distrib]
    exact add_nonneg hRe hIm

private def weight (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

private lemma weight_nonneg (x : ℝ) : 0 ≤ weight x := by
  unfold weight
  positivity

private lemma weight_memLp : MemLp weight 2 (volume : Measure ℝ) := by
  have hcont : Continuous weight := Continuous.inv₀ (by fun_prop)
    (fun x : ℝ => by positivity)
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.mono (hcont.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  change ‖(weight x)^2‖ ≤ ‖weight x‖
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (weight_nonneg x)]
  have hle : weight x ≤ 1 := by
    unfold weight
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  nlinarith [mul_nonneg (weight_nonneg x) (sub_nonneg.mpr hle)]

private def diagBound (a : ℝ) := Real.sqrt (2 / (min 1 a * Real.pi))

private lemma diag_bound {a : ℝ} (ha : 0 < a) (x : ℝ) :
    √‖kernelCLM a x x‖ ≤ diagBound a * weight x := by
  have hm : 0 < min 1 a := lt_min zero_lt_one ha
  have hn : 0 ≤ normalizedKernel a x x := by
    unfold normalizedKernel kernel
    exact div_nonneg (inv_nonneg.mpr (denominator_pos ha.le _ _).le) Real.pi_pos.le
  have heq : ‖kernelCLM a x x‖ = normalizedKernel a x x := by
    simp [kernelCLM, norm_smul, Complex.norm_real, Real.norm_of_nonneg hn]
  rw [heq, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (weight_nonneg _), ?_⟩
  rw [mul_pow]
  unfold diagBound
  rw [Real.sq_sqrt (by positivity)]
  unfold normalizedKernel kernel weight
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [inv_pow]
  apply (div_le_iff₀ Real.pi_pos).mpr
  have hd := denominator_lower_bound ha.le x x
  have hb : 0 < min 1 a * ((1 + x ^ 2) * (1 + x ^ 2)) / 2 := by positivity
  refine ((inv_le_inv₀ (denominator_pos ha.le _ _) hb).mpr hd).trans_eq ?_
  field_simp [hm.ne', hpos.ne', Real.pi_ne_zero]

private lemma feature_bound {a : ℝ} [Fact (kernelCLM a).PosSemidef] (ha : 0 < a) :
    ∀ (v : RKHS.OfKernel (kernelCLM a)) (x : ℝ),
      ‖v x‖ ≤ (diagBound a * ‖v‖) * ‖weight x‖ := by
  intro v x
  have h := RKHS.norm_apply_le v x
  rw [RKHS.OfKernel.kernel_ofKernel] at h
  refine h.trans ?_
  rw [Real.norm_of_nonneg (weight_nonneg x)]
  calc
    ‖v‖ * √‖kernelCLM a x x‖ ≤ ‖v‖ * (diagBound a * weight x) :=
      mul_le_mul_of_nonneg_left (diag_bound ha x) (norm_nonneg _)
    _ = _ := by ring

private lemma feature_memLp {a : ℝ} [Fact (kernelCLM a).PosSemidef] (ha : 0 < a) :
    ∀ v : RKHS.OfKernel (kernelCLM a), MemLp (fun x : ℝ => v x) 2 volume := by
  intro v
  let H := RKHS.OfKernel (kernelCLM a)
  have hc : Continuous (fun p : ℝ × ℝ => RKHS.kernel H p.1 p.2) := by
    rw [RKHS.OfKernel.kernel_ofKernel]
    exact kernelCLM_continuous ha.le
  exact weight_memLp.of_le_mul
    (RKHS.continuous_of_continuous_kernel hc v).aestronglyMeasurable
    (Eventually.of_forall (feature_bound ha v))

private def featureEmbedding {a : ℝ} [Fact (kernelCLM a).PosSemidef] (ha : 0 < a) :
    RKHS.OfKernel (kernelCLM a) →L[ℂ] L2RealLine := by
  let H := RKHS.OfKernel (kernelCLM a)
  let hLp := feature_memLp ha
  let F : H →ₗ[ℂ] L2RealLine :=
    { toFun := fun v => (hLp v).toLp (fun x => v x)
      map_add' := by
        intro v w
        simpa only [RKHS.coe_add] using MemLp.toLp_add (hLp v) (hLp w)
      map_smul' := by
        intro c v
        simpa only [RKHS.coe_smul, RingHom.id_apply] using MemLp.toLp_const_smul c (hLp v) }
  apply F.mkContinuous (diagBound a * ‖weight_memLp.toLp weight‖)
  intro v
  change ‖(hLp v).toLp (fun x => v x)‖ ≤ _
  rw [mul_right_comm (diagBound a)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [MemLp.coeFn_toLp (hLp v), MemLp.coeFn_toLp weight_memLp] with x hx hy
  rw [hx, hy]
  exact feature_bound ha v x

private lemma featureEmbedding_ae {a : ℝ} [Fact (kernelCLM a).PosSemidef] (ha : 0 < a) :
    ∀ v : RKHS.OfKernel (kernelCLM a),
      (fun x : ℝ => featureEmbedding ha v x) =ᵐ[volume] (fun x : ℝ => v x) := by
  intro v
  exact MemLp.coeFn_toLp (feature_memLp ha v)

/-- For the exact integral in Baker's equation (1) at t = 2, there exists a
bounded positive operator on complex L², for every parameter 0 < a ≤ 1. -/
private theorem exists_positive_realization {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ T : L2RealLine →L[ℂ] L2RealLine, RealizesIntegral a T ∧ T.IsPositive := by
  let inst : Fact (kernelCLM a).PosSemidef := ⟨kernelCLM_psd ha ha1⟩
  let S := featureEmbedding ha
  refine ⟨S ∘L S.adjoint, ?_, ContinuousLinearMap.isPositive_self_comp_adjoint S⟩
  intro f
  refine (featureEmbedding_ae ha (S.adjoint f)).trans (Eventually.of_forall fun x => ?_)
  let H := RKHS.OfKernel (kernelCLM a)
  let v := RKHS.kerFun H x (1 : ℂ)
  have hp : (S.adjoint f) x = ⟪v, S.adjoint f⟫_ℂ := by simp [v, RKHS.kerFun_inner]
  change (S.adjoint f) x = ∫ y : ℝ, (normalizedKernel a x y : ℂ) * f y
  rw [hp, ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((featureEmbedding_ae ha v).mono fun y hy => ?_)
  change ⟪S v y, f y⟫_ℂ = (normalizedKernel a x y : ℂ) * f y
  rw [show S v y = v y from hy]
  have hk : RKHS.kernel H = kernelCLM a := RKHS.OfKernel.kernel_ofKernel
  have hv : v y = (normalizedKernel a x y : ℂ) := by
    dsimp [v]
    rw [RKHS.kerFun_apply, hk, kernelCLM_apply, mul_one, normalizedKernel_symm a y x]
  rw [hv, RCLike.inner_apply']
  simp

/-- Baker's quartic integral equation defines a unique positive bounded operator
for every parameter in the interval `(0, 1]`. Its negative spectrum is empty
at real eigenvalues throughout that interval. -/
private theorem positive_realization {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ T : L2RealLine →L[ℂ] L2RealLine,
      RealizesIntegral a T ∧ T.IsPositive ∧
      (∀ U : L2RealLine →L[ℂ] L2RealLine, RealizesIntegral a U → U = T) ∧
      ¬ (∃ l : ℝ, l < 0 ∧ ∃ f : L2RealLine, f ≠ 0 ∧ T f = (l : ℂ) • f) := by
  obtain ⟨T, hT, hpos⟩ := exists_positive_realization ha ha1
  refine ⟨T, hT, hpos, ?_, ?_⟩
  · intro U hU
    apply ContinuousLinearMap.ext
    intro f
    exact Lp.ext ((hU f).trans (hT f).symm)
  · rintro ⟨l, hl, f, hne, he⟩
    have hn := hpos.re_inner_nonneg_left f
    rw [he, inner_smul_left, inner_self_eq_norm_sq_to_K] at hn
    have hlt := mul_neg_of_neg_of_pos hl (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
    exact (not_lt_of_ge hn) (by simpa [← Complex.ofReal_pow] using hlt)

end

end

section

open Module.End
open scoped InnerProductSpace

/-- The strict quadratic-form criterion for a negative eigenvalue of a compact
self-adjoint operator on a complex Hilbert space. -/
private theorem negativeEigenvalue_iff_negativeForm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsCompactOperator T) (hs : IsSelfAdjoint T) :
    (∃ l : ℝ, l < 0 ∧ ∃ f : H, f ≠ 0 ∧ T f = (l : ℂ) • f) ↔
      ∃ f : H, T.reApplyInnerSelf f < 0 := by
  constructor
  · rintro ⟨l, hl, f, hf, he⟩
    refine ⟨f, ?_⟩
    change (⟪T f, f⟫_ℂ).re < 0
    rw [he, inner_smul_left, inner_self_eq_norm_sq_to_K]
    simpa [← Complex.ofReal_pow] using mul_neg_of_neg_of_pos hl
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf))
  · rintro ⟨f, hf⟩
    have hn : ¬ 0 ≤ T := by
      intro h
      exact hf.not_ge ((ContinuousLinearMap.nonneg_iff_isPositive.mp h).2 f)
    have hr : ¬ QuasispectrumRestricts T ContinuousMap.realToNNReal :=
      fun h => hn (nonneg_iff_isSelfAdjoint_and_quasispectrumRestricts.mpr ⟨hs, h⟩)
    rw [QuasispectrumRestricts.nnreal_iff] at hr
    push Not at hr
    obtain ⟨l, hl, hlt⟩ := hr
    have hrl : l ∈ spectrum ℝ T := by
      rw [quasispectrum_eq_spectrum_union_zero] at hl
      exact hl.resolve_right (fun h => (ne_of_lt hlt) h)
    have hcl : (l : ℂ) ∈ spectrum ℂ T := by
      rw [← hs.spectrumRestricts.algebraMap_image]
      exact ⟨l, hrl, rfl⟩
    have hev : HasEigenvalue (T : Module.End ℂ H) (l : ℂ) :=
      (hT.hasEigenvalue_iff_mem_spectrum (Complex.ofReal_ne_zero.mpr (ne_of_lt hlt))).mpr hcl
    obtain ⟨v, hv, hv0⟩ := hev.exists_hasEigenvector
    exact ⟨l, hlt, v, hv0, mem_genEigenspace_one.mp hv⟩

end

section

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal Topology

noncomputable section

variable {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def featurePair (v : Lp H 2 μ) (f : H) : Lp ℂ 2 μ :=
  ((Lp.memLp v).inner_const f).toLp (fun x => ⟪v x, f⟫_ℂ)

private lemma featurePair_ae (v : Lp H 2 μ) (f : H) :
    (fun x => featurePair v f x) =ᵐ[μ] fun x => ⟪v x, f⟫_ℂ :=
  MemLp.coeFn_toLp _

private lemma featurePair_norm (v : Lp H 2 μ) (f : H) :
    ‖featurePair v f‖ ≤ ‖v‖ * ‖f‖ := by
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [featurePair_ae v f] with x hx
  change ‖featurePair v f x‖ ≤ _
  rw [hx, mul_comm]
  exact norm_inner_le_norm _ _

/-- A field of square-integrable Hilbert-space vectors acts by pointwise inner product. -/
private def featureOperator (v : Lp H 2 μ) : H →L[ℂ] Lp ℂ 2 μ :=
  (show H →ₗ[ℂ] Lp ℂ 2 μ from {
    toFun := featurePair v
    map_add' f g := by
      apply Lp.ext
      filter_upwards [featurePair_ae v (f+g), featurePair_ae v f, featurePair_ae v g,
        Lp.coeFn_add (featurePair v f) (featurePair v g)] with x hfg hf hg he
      simp only [Pi.add_apply] at he
      change featurePair v (f+g) x = (featurePair v f + featurePair v g) x
      rw [hfg, he, hf, hg, inner_add_right]
    map_smul' c f := by
      apply Lp.ext
      filter_upwards [featurePair_ae v (c • f), featurePair_ae v f,
        Lp.coeFn_smul c (featurePair v f)] with x hcf hf he
      simp only [Pi.smul_apply] at he
      change featurePair v (c • f) x = (c • featurePair v f) x
      rw [hcf, he, hf, inner_smul_right]
      rfl
  }).mkContinuous ‖v‖ (featurePair_norm v)

private theorem featureOperator_ae (v : Lp H 2 μ) (f : H) :
    (fun x => featureOperator v f x) =ᵐ[μ] fun x => ⟪v x, f⟫_ℂ :=
  featurePair_ae v f

private lemma featureOperator_add (v w : Lp H 2 μ) :
    featureOperator (v+w) = featureOperator v + featureOperator w := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [featureOperator_ae (v+w) f, featureOperator_ae v f, featureOperator_ae w f,
    Lp.coeFn_add v w, Lp.coeFn_add (featureOperator v f) (featureOperator w f)] with x hvw hv hw hp hq
  simp only [Pi.add_apply] at hp hq
  change featureOperator (v+w) f x = (featureOperator v f + featureOperator w f) x
  rw [hvw, hp, hq, hv, hw, inner_add_left]

private lemma featureOperator_sub (v w : Lp H 2 μ) :
    featureOperator (v-w) = featureOperator v - featureOperator w := by
  have hh := featureOperator_add (v-w) w
  rw [sub_add_cancel] at hh
  exact eq_sub_of_add_eq (eq_comm.mp hh)

private lemma featureOperator_norm (v : Lp H 2 μ) :
    ‖featureOperator v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (featurePair_norm v)

private lemma featureOperator_continuous :
    Continuous (featureOperator : Lp H 2 μ → H →L[ℂ] Lp ℂ 2 μ) := by
  have hl : LipschitzWith 1 (featureOperator : Lp H 2 μ → H →L[ℂ] Lp ℂ 2 μ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro v w
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← featureOperator_sub] using
      featureOperator_norm (v-w)
  exact hl.continuous

private lemma featureOperator_indicator (c : H) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) :
    featureOperator (indicatorConstLp 2 hs hμs c) =
      InnerProductSpace.rankOne ℂ (indicatorConstLp 2 hs hμs (1 : ℂ)) c := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [featureOperator_ae (indicatorConstLp 2 hs hμs c) f,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := c),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℂ)),
    Lp.coeFn_smul (⟪c, f⟫_ℂ) (indicatorConstLp 2 hs hμs (1 : ℂ))] with x hf hx h1 hs'
  change featureOperator (indicatorConstLp 2 hs hμs c) f x =
    (⟪c, f⟫_ℂ • indicatorConstLp 2 hs hμs (1 : ℂ)) x
  rw [hf, hx, hs', Pi.smul_apply, h1]
  by_cases hh : x ∈ s <;> simp [hh]

/-- The pointwise pairing operator of a square-integrable vector field is compact,
by continuity in the vector field and density of simple functions. -/
private theorem isCompactOperator_featureOperator (v : Lp H 2 μ) :
    IsCompactOperator (featureOperator v) := by
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun u => IsCompactOperator (featureOperator u)) ?_ ?_ ?_ v
  · intro c s hs hμs
    change IsCompactOperator (featureOperator (indicatorConstLp 2 hs hμs.ne c))
    rw [featureOperator_indicator]
    change IsCompactOperator (((ContinuousLinearMap.id ℂ ℂ).smulRight
      (indicatorConstLp 2 hs hμs.ne (1 : ℂ))) ∘L innerSL ℂ c)
    exact (isCompactOperator_of_locallyCompactSpace_rng
      ((ContinuousLinearMap.id ℂ ℂ).smulRight
        (indicatorConstLp 2 hs hμs.ne (1 : ℂ)))).comp_clm _
  · intro f g hf hg _ hfc hgc
    rw [featureOperator_add]
    exact hfc.add hgc
  · exact isClosed_setOfPred_isCompactOperator.preimage featureOperator_continuous

end

end

section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

noncomputable section

private def decay (x : ℝ) : ℝ := (1 + x^2)⁻¹

private lemma decay_nonneg (x : ℝ) : 0 ≤ decay x := by
  unfold decay
  positivity

private lemma decay_le_one (x : ℝ) : decay x ≤ 1 := by
  unfold decay
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])

private lemma decayLp : MemLp decay 2 (volume : Measure ℝ) := by
  have hc : Continuous decay := Continuous.inv₀ (by fun_prop) (by intro x; positivity)
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.mono (hc.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖(decay x)^2‖ ≤ ‖decay x‖
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (decay_nonneg x)]
  nlinarith [mul_nonneg (decay_nonneg x) (sub_nonneg.mpr (decay_le_one x))]

private def decayConstant (a : ℝ) := 2 / (min 1 a * Real.pi)

private lemma decayConstant_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ decayConstant a := by
  unfold decayConstant
  positivity

private lemma kernel_decay {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    ‖(normalizedKernel a x y : ℂ)‖ ≤ decayConstant a * decay x * decay y := by
  have hd : 0 < denominator a x y := by unfold denominator; positivity
  have hm := lt_min zero_lt_one ha
  have hx : 0 < 1 + x^2 := by positivity
  have hy : 0 < 1 + y^2 := by positivity
  have hn : 0 ≤ normalizedKernel a x y :=
    div_nonneg (inv_nonneg.mpr hd.le) Real.pi_pos.le
  rw [Complex.norm_real, Real.norm_of_nonneg hn]
  unfold normalizedKernel kernel decayConstant decay
  refine (div_le_div_of_nonneg_right ((inv_le_inv₀ hd (by positivity)).mpr
    (denominator_lower_bound ha.le x y)) Real.pi_pos.le).trans_eq ?_
  field_simp [hm.ne', hx.ne', hy.ne', Real.pi_ne_zero]

private lemma row_memLp {a : ℝ} (ha : 0 < a) (x : ℝ) :
    MemLp (fun y : ℝ => (normalizedKernel a x y : ℂ)) 2 volume := by
  apply decayLp.of_le_mul (c := decayConstant a * decay x)
  · exact (Complex.continuous_ofReal.comp
      ((normalizedKernel_continuous ha.le).comp
        (by fun_prop : Continuous (fun y : ℝ => (x,y))))).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (decay_nonneg _)]
    exact kernel_decay ha _ _

private def row {a : ℝ} (ha : 0 < a) (x : ℝ) : L2RealLine :=
  (row_memLp ha x).toLp _

private lemma row_ae {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (fun y => row ha x y) =ᵐ[volume] fun y => (normalizedKernel a x y : ℂ) :=
  MemLp.coeFn_toLp (row_memLp ha x)

private lemma row_norm {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖row ha x‖ ≤ ‖decayLp.toLp decay‖ * decayConstant a * ‖decay x‖ := by
  rw [show ‖decayLp.toLp decay‖ * decayConstant a * ‖decay x‖ =
    (decayConstant a * ‖decay x‖) * ‖decayLp.toLp decay‖ by ring]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [row_ae ha x, MemLp.coeFn_toLp decayLp] with y hr hy
  change ‖row ha x y‖ ≤ _
  rw [hr, hy, Real.norm_of_nonneg (decay_nonneg x), Real.norm_of_nonneg (decay_nonneg y)]
  exact kernel_decay ha _ _

set_option maxHeartbeats 800000 in
private lemma row_continuous {a : ℝ} (ha : 0 < a) : Continuous (row ha) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun p : ℝ × ℝ => (normalizedKernel a p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (normalizedKernel_continuous ha.le)
  have hsq (z : ℝ) :
      ‖row ha z - row ha x‖^2 =
        ∫ y : ℝ, ‖(normalizedKernel a z y : ℂ) - (normalizedKernel a x y : ℂ)‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def, ← integral_re]
    · refine integral_congr_ae ?_
      filter_upwards [row_ae ha z, row_ae ha x, Lp.coeFn_sub (row ha z) (row ha x)] with y hz hx hsub
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), hsub, Pi.sub_apply, hz, hx]
    · exact L2.integrable_inner _ _
  have ht : Tendsto (fun z => ∫ y : ℝ,
      ‖(normalizedKernel a z y : ℂ) - (normalizedKernel a x y : ℂ)‖^2) (𝓝 x) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    apply tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun y => (2 * decayConstant a)^2 * (decay y)^2)
    · exact Eventually.of_forall fun z => by
        apply Continuous.aestronglyMeasurable
        have hz : Continuous (fun y : ℝ => (normalizedKernel a z y : ℂ)) :=
          hc.comp (by fun_prop : Continuous (fun y : ℝ => (z,y)))
        have hx : Continuous (fun y : ℝ => (normalizedKernel a x y : ℂ)) :=
          hc.comp (by fun_prop : Continuous (fun y : ℝ => (x,y)))
        exact ((hz.sub hx).norm.pow 2)
    · refine Eventually.of_forall fun z => Eventually.of_forall fun y => ?_
      have hb (w : ℝ) : ‖(normalizedKernel a w y : ℂ)‖ ≤ decayConstant a * decay y := by
        refine (kernel_decay ha _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (decayConstant_nonneg ha)
          (decay_le_one w)) (decay_nonneg y)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (norm_sub_le _ _).trans (by linarith [hb z, hb x])
    · exact decayLp.integrable_sq.const_mul _
    · refine Eventually.of_forall fun y => ?_
      have hcz : Continuous (fun z : ℝ => (normalizedKernel a z y : ℂ)) :=
        hc.comp (by fun_prop : Continuous (fun z : ℝ => (z,y)))
      have hf : Continuous (fun z : ℝ =>
          ‖(normalizedKernel a z y : ℂ) - (normalizedKernel a x y : ℂ)‖^2) :=
        ((hcz.sub (show Continuous (fun _ : ℝ => (normalizedKernel a x y : ℂ)) from
          continuous_const)).norm.pow 2)
      simpa using (hf.continuousAt (x := x)).tendsto
  have hh := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp ht
  simpa only [Function.comp_def, ← hsq, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh

private lemma rowField_memLp {a : ℝ} (ha : 0 < a) :
    MemLp (row ha) 2 (volume : Measure ℝ) :=
  decayLp.of_le_mul (row_continuous ha).aestronglyMeasurable (Eventually.of_forall (row_norm ha))

private def rowField {a : ℝ} (ha : 0 < a) :
    Lp L2RealLine 2 (volume : Measure ℝ) :=
  (rowField_memLp ha).toLp _

private lemma exact_operator {a : ℝ} (ha : 0 < a) :
    RealizesIntegral a (featureOperator (rowField ha)) := by
  intro f
  refine (featureOperator_ae (rowField ha) f).trans ?_
  filter_upwards [MemLp.coeFn_toLp (rowField_memLp ha)] with x hx
  change ⟪rowField ha x, f⟫_ℂ = _
  rw [show rowField ha x = row ha x from hx, L2.inner_def]
  refine integral_congr_ae ((row_ae ha x).mono fun y hy => ?_)
  change ⟪row ha x y, f y⟫_ℂ = _
  rw [show row ha x y = (normalizedKernel a x y : ℂ) from hy, RCLike.inner_apply']
  simp

private lemma bounded_pair_integrable {a : ℝ} (ha : 0 < a) (f g : L2RealLine) :
    Integrable (fun p : ℝ × ℝ =>
      star (f p.1) * (normalizedKernel a p.1 p.2 : ℂ) * g p.2)
      ((volume : Measure ℝ).prod volume) := by
  let u (x : ℝ) := decay x * ‖f x‖
  let v (y : ℝ) := decay y * ‖g y‖
  have hu : Integrable u := decayLp.integrable_mul (Lp.memLp f).norm
  have hv : Integrable v := decayLp.integrable_mul (Lp.memLp g).norm
  have hmajor := (hu.mul_prod hv).const_mul (decayConstant a)
  apply hmajor.mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact ((Lp.aestronglyMeasurable f).comp_fst.star.mul
      (Complex.continuous_ofReal.comp (normalizedKernel_continuous ha.le)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g).comp_snd
  · simp only [norm_mul, norm_star]
    calc
      ‖f p.1‖ * ‖(normalizedKernel a p.1 p.2 : ℂ)‖ * ‖g p.2‖ ≤
          ‖f p.1‖ * (decayConstant a * decay p.1 * decay p.2) * ‖g p.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (kernel_decay ha _ _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by dsimp [u, v]; ring

/-- A bounded operator with Baker's exact quartic integral action exists
and is compact and self-adjoint at every positive parameter. -/
private theorem exists_compact_realization {a : ℝ} (ha : 0 < a) :
    ∃ T : L2RealLine →L[ℂ] L2RealLine, RealizesIntegral a T ∧
      IsCompactOperator T ∧ IsSelfAdjoint T := by
  let T := featureOperator (rowField ha)
  have hT : RealizesIntegral a T := exact_operator ha
  refine ⟨T, hT, isCompactOperator_featureOperator _, ?_⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  have hl : ∫ y : ℝ, ⟪T f y, g y⟫_ℂ =
      ∫ y : ℝ, ∫ x : ℝ, star (f x) * (normalizedKernel a y x : ℂ) * g y := by
    refine integral_congr_ae ((hT f).mono fun y hy => ?_)
    change ⟪T f y, g y⟫_ℂ = _
    rw [show T f y = ∫ x : ℝ, (normalizedKernel a y x : ℂ) * f x from hy,
      RCLike.inner_apply', ← integral_conj, ← integral_mul_const]
    congr 1
    funext x
    simp [mul_comm]
  have hr : ∫ x : ℝ, ⟪f x, T g x⟫_ℂ =
      ∫ x : ℝ, ∫ y : ℝ, star (f x) * (normalizedKernel a x y : ℂ) * g y := by
    refine integral_congr_ae ((hT g).mono fun x hx => ?_)
    change ⟪f x, T g x⟫_ℂ = _
    rw [show T g x = ∫ y : ℝ, (normalizedKernel a x y : ℂ) * g y from hx,
      RCLike.inner_apply', ← integral_const_mul]
    simp_rw [Complex.star_def, mul_assoc]
  change (∫ y : ℝ, ⟪T f y, g y⟫_ℂ) = ∫ x : ℝ, ⟪f x, T g x⟫_ℂ
  rw [hl, hr]
  have hswap := integral_integral_swap
    (f := fun x y : ℝ => star (f x) * (normalizedKernel a x y : ℂ) * g y)
    (bounded_pair_integrable ha f g)
  have hk (x y : ℝ) : normalizedKernel a y x = normalizedKernel a x y := by
    unfold normalizedKernel kernel
    congr 2
    unfold denominator
    ring
  simpa only [hk] using hswap.symm

end

end

section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

noncomputable section

private def intervalVector (x r : ℝ) : L2RealLine :=
  indicatorConstLp 2 (s := Ioc x (x+r)) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℂ)

private lemma pairing_intervals {a : ℝ} {T : L2RealLine →L[ℂ] L2RealLine}
    (hT : RealizesIntegral a T) (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    ⟪intervalVector x r, T (intervalVector y r)⟫_ℂ =
      ∫ s in x..x+r, ∫ t in y..y+r, (normalizedKernel a s t : ℂ) := by
  rw [show intervalVector x r =
    indicatorConstLp 2 (s := Ioc x (x+r)) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℂ) from rfl]
  rw [L2.inner_indicatorConstLp_one measurableSet_Ioc measure_Ioc_lt_top.ne]
  simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right hr.le)]
  have hAE : (fun s : ℝ => T (intervalVector y r) s) =ᵐ[volume.restrict (Ioc x (x+r))]
      fun s => ∫ t : ℝ, (normalizedKernel a s t : ℂ) * intervalVector y r t :=
    (hT (intervalVector y r)).filter_mono (ae_mono Measure.restrict_le_self)
  refine integral_congr_ae (hAE.mono fun s hs => ?_)
  change T (intervalVector y r) s = _
  rw [show T (intervalVector y r) s =
    ∫ t : ℝ, (normalizedKernel a s t : ℂ) * intervalVector y r t from hs]
  change (∫ t : ℝ, (normalizedKernel a s t : ℂ) * intervalVector y r t) =
    ∫ t in Ioc y (y+r), (normalizedKernel a s t : ℂ)
  rw [← integral_indicator measurableSet_Ioc]
  have hv : (fun t => intervalVector y r t) =ᵐ[volume] (Ioc y (y+r)).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  refine integral_congr_ae (hv.mono fun t ht => ?_)
  change (normalizedKernel a s t : ℂ) * intervalVector y r t = _
  change intervalVector y r t = _ at ht
  rw [ht]
  by_cases h : t ∈ Ioc y (y+r) <;> simp [h]

private def unitPair (a x y r : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    (normalizedKernel a (x + r*s) (y + r*t) : ℂ)

private lemma unitPair_zero (a x y : ℝ) : unitPair a x y 0 = normalizedKernel a x y := by
  simp [unitPair]

private lemma pairing_unitPair {a : ℝ} {T : L2RealLine →L[ℂ] L2RealLine}
    (hT : RealizesIntegral a T) (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    ⟪intervalVector x r, T (intervalVector y r)⟫_ℂ = r^2 • unitPair a x y r := by
  rw [pairing_intervals hT x y hr]
  unfold unitPair
  have hin (s : ℝ) : r • (∫ t in (0 : ℝ)..1,
      (normalizedKernel a (x+r*s) (y+r*t) : ℂ)) =
        ∫ t in y..y+r, (normalizedKernel a (x+r*s) t : ℂ) := by
    simpa only [mul_zero, add_zero, mul_one] using
      intervalIntegral.smul_integral_comp_add_mul
        (f := fun t => (normalizedKernel a (x+r*s) t : ℂ)) (a := 0) (b := 1) r y
  rw [sq, mul_smul, ← intervalIntegral.integral_smul]
  simp_rw [hin]
  simpa only [mul_zero, add_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_add_mul
      (f := fun s => ∫ t in y..y+r, (normalizedKernel a s t : ℂ)) (a := 0) (b := 1) r x).symm

private lemma unitPair_continuous {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    Continuous (unitPair a x y) := by
  have hker : Continuous (fun p : ℝ × ℝ => (normalizedKernel a p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (normalizedKernel_continuous ha.le)
  have hparam : Continuous (fun p : (ℝ × ℝ) × ℝ => (x+p.1.1*p.1.2, y+p.1.1*p.2)) := by
    fun_prop
  have hin : Continuous (fun p : ℝ × ℝ =>
      ∫ t in (0 : ℝ)..1, (normalizedKernel a (x+p.1*p.2) (y+p.1*t) : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (p : ℝ × ℝ) (t : ℝ) =>
        (normalizedKernel a (x+p.1*p.2) (y+p.1*t) : ℂ)) (hker.comp hparam) 0 1
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (r s : ℝ) =>
      ∫ t in (0 : ℝ)..1, (normalizedKernel a (x+r*s) (y+r*t) : ℂ)) hin 0 1

/-- Real-node Gram negativity for the exact normalized Baker kernel produces
a strictly negative quadratic form on complex L². -/
private theorem negativeForm_of_negativeGram {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    {T : L2RealLine →L[ℂ] L2RealLine} (hT : RealizesIntegral a T)
    (x u : ι → ℝ)
    (hneg : (∑ i, ∑ j, u i * normalizedKernel a (x i) (x j) * u j) < 0) :
    ∃ f : L2RealLine, T.reApplyInnerSelf f < 0 := by
  classical
  let G (r : ℝ) := (∑ i, ∑ j, (u i * u j : ℂ) * unitPair a (x i) (x j) r : ℂ).re
  have hG : Continuous G := by
    apply Complex.continuous_re.comp
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (unitPair_continuous ha _ _)
  have h0 : G 0 < 0 := by
    unfold G
    simp only [unitPair_zero, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
    simpa only [mul_right_comm (u _)] using hneg
  obtain ⟨r, hr, hrG⟩ : ∃ r : ℝ, 0 < r ∧ G r < 0 := by
    have hn : ∀ᶠ r in 𝓝[Set.Ioi 0] 0, G r < 0 :=
      (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0)
    have hr : ∀ᶠ r in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < r := self_mem_nhdsWithin
    exact (hr.and hn).exists
  let f : L2RealLine := ∑ i, (u i : ℂ) • intervalVector (x i) r
  refine ⟨f, ?_⟩
  have hf : ⟪f, T f⟫_ℂ = r^2 • (∑ i, ∑ j,
      (u i * u j : ℂ) * unitPair a (x i) (x j) r) := by
    unfold f
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, pairing_unitPair hT _ _ hr, Finset.smul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.real_smul]
    ring
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm,
    RCLike.conj_re, hf]
  rw [RCLike.smul_re]
  change r^2 * G r < 0
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hr) hrG

/-- A negative real-node Gram witness for the exact kernel of a compact
self-adjoint realization gives a strictly negative eigenvalue. -/
private theorem negativeEigenvalue_of_negativeGram {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    {T : L2RealLine →L[ℂ] L2RealLine} (hT : RealizesIntegral a T)
    (hcompact : IsCompactOperator T) (hsymm : IsSelfAdjoint T)
    (x u : ι → ℝ)
    (hneg : (∑ i, ∑ j, u i * normalizedKernel a (x i) (x j) * u j) < 0) :
    ∃ l : ℝ, l < 0 ∧ ∃ f : L2RealLine, f ≠ 0 ∧ T f = (l : ℂ) • f :=
  (negativeEigenvalue_iff_negativeForm T hcompact hsymm).mpr
    (negativeForm_of_negativeGram ha hT x u hneg)

end

end

section

open Complex MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

/-- The exact spectral threshold for the normalized quartic integral equation. -/
def claim : Prop := ∀ a : ℝ, 0 < a →
    (∀ (f : L2RealLine) (x : ℝ), Integrable
      (fun y : ℝ => (normalizedKernel a x y : ℂ) * f y) volume) ∧
    ∃ T : L2RealLine →L[ℂ] L2RealLine, RealizesIntegral a T ∧
      IsCompactOperator T ∧ IsSelfAdjoint T ∧
      (∀ U : L2RealLine →L[ℂ] L2RealLine, RealizesIntegral a U → U = T) ∧
      (T.IsPositive ↔ a ≤ 1) ∧
      ((∃ l : ℝ, l < 0 ∧ ∃ f : L2RealLine, f ≠ 0 ∧ T f = (l : ℂ) • f) ↔ 1 < a)

/-- Baker's quartic integral operator has threshold one. -/
theorem result : claim := by
  intro a ha
  refine ⟨fun f x => (row_memLp ha x).integrable_mul (Lp.memLp f), ?_⟩
  obtain ⟨T, hT, hc, hs⟩ := exists_compact_realization ha
  have hpos (h : a ≤ 1) : T.IsPositive := by
    obtain ⟨U, _, hU, hu, _⟩ := positive_realization ha h
    exact (hu T hT).symm ▸ hU
  have hneg (h : 1 < a) :
      (∃ l : ℝ, l < 0 ∧ ∃ f : L2RealLine, f ≠ 0 ∧ T f = (l : ℂ) • f) := by
    obtain ⟨n, inst, x, u, hneg⟩ := exists_negative_gram h
    exact negativeEigenvalue_of_negativeGram ha hT hc hs x u hneg
  have hd := negativeEigenvalue_iff_negativeForm T hc hs
  have hdisjoint :
      T.IsPositive → ¬ (∃ l : ℝ, l < 0 ∧ ∃ f : L2RealLine, f ≠ 0 ∧ T f = (l : ℂ) • f) := by
    intro hpos hne
    obtain ⟨f, hf⟩ := hd.mp hne
    exact hf.not_ge (hpos.2 f)
  have hu (U : L2RealLine →L[ℂ] L2RealLine) (hU : RealizesIntegral a U) : U = T := by
    apply ContinuousLinearMap.ext
    intro f
    exact Lp.ext ((hU f).trans (hT f).symm)
  exact ⟨T, hT, hc, hs, hu,
    ⟨fun hp => le_of_not_gt (fun h => hdisjoint hp (hneg h)), hpos⟩,
    ⟨fun hn => lt_of_not_ge (fun h => hdisjoint (hpos h) hn), hneg⟩⟩

end

end

end D5.S3.HilbertOperators.BakerQuarticThreshold
