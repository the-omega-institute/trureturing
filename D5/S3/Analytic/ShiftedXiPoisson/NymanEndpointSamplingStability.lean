/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Slope]
   utility: none
   digest: Determine the rank-one inverse limit and sharp amplification near singular translates. -/

import D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient
import Mathlib.Analysis.Calculus.Deriv.Slope


/-! Rescaling the sampling inverse gives a rank-one limit at a singular translate.
The last node determines the leading change at depth one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Polynomial Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSamplingStability

open TranslatedSamplingCoefficient
  (translationCoeff translationCoeff_formula translationCoeff_deriv
    translated_sampling_classification)
open AnchoredMultiplicitySamples
  (depth finiteMultiplicityWeights normalizedPoly normalizedPoly_degree
    eq_weights_of_normalizedPoly_eq coefficient_add coefficient_smul)
open MultiplicityInversion (multiplicityCoefficient)
open PositiveMultiplicitySamples
  (kernel contDiffAt_kernel continuousAt_kernel kernel_formula normalized_coefficient_reading
    polynomialCoordinates parameterAtDepth parameterAtDepth_mem depth_parameterAtDepth)
open scoped BigOperators

private theorem end_model_deriv :
    HasDerivAt (fun x : ℝ => ((1-x)^2)⁻¹) 2 0 := by
  have h := (((hasDerivAt_id' (x := (0 : ℝ))).const_sub 1).pow 2)
  convert h.inv (by norm_num) using 1
  norm_num

private theorem end_model_eq {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    kernel (1 - s^2) = ((1 - s)^2)⁻¹ := by
  have hleft := mul_pos (sub_pos.mpr hs') (show 0 < 1 + s by linarith)
  have hr : 1 - s^2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨by nlinarith, by nlinarith [sq_nonneg s]⟩
  rw [kernel_formula hr, show 1 - (1 - s^2) = s^2 by ring, Real.sqrt_sq hs]
  have ha : 1 + s ≠ 0 := by positivity
  have hb : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs')
  field_simp [hr.1.ne', ha, hb]
  ring

private theorem other_model_deriv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => kernel (r-s^2)) 0 0 := by
  have h_inner : HasDerivAt (fun s : ℝ => r-s^2) 0 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).pow 2).const_sub r
  have h_cont : ContDiffAt ℝ 1 kernel r := contDiffAt_kernel hr
  have h_diff : DifferentiableAt ℝ kernel r := h_cont.differentiableAt (by norm_num)
  simpa [Function.comp_def] using h_diff.hasDerivAt.comp_of_eq 0 h_inner (by simp)

private theorem end_model_slope :
    Tendsto (fun s : ℝ => (kernel (1-s^2)-kernel 1)/s) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have h := end_model_deriv.tendsto_slope_zero_right
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  rw [end_model_eq hs.1.le hs.2, show kernel 1 = 1 by
    simpa using (end_model_eq (s := 0) le_rfl (by norm_num))]
  simp [div_eq_mul_inv, smul_eq_mul, mul_comm]

private theorem other_model_slope {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun s : ℝ => (kernel (r-s^2)-kernel r)/s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [add_zero, zero_add, div_eq_mul_inv, smul_eq_mul, mul_comm] using
    (other_model_deriv hr).tendsto_slope_zero_right

private theorem finite_endpoint_slope
    {ι : Type} [Fintype ι]
    (j : ι) (r a : ι → ℝ) (hrj : r j = 1)
    (hr : ∀ i, i ≠ j → r i ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun s : ℝ =>
      ((∑ i, a i * kernel (r i-s^2)) - ∑ i, a i * kernel (r i))/s)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * a j)) := by
  classical
  have hterms (i : ι) :
      Tendsto (fun s : ℝ => a i * ((kernel (r i-s^2)-kernel (r i))/s))
        (𝓝[>] (0 : ℝ)) (𝓝 (if i = j then 2 * a j else 0)) := by
    by_cases hi : i = j
    · subst i
      simpa [hrj, mul_comm] using end_model_slope.const_mul (a j)
    · simpa [hi] using (other_model_slope (hr i hi)).const_mul (a i)
  have h := tendsto_finsetSum Finset.univ (fun i _ => hterms i)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  apply h.congr
  intro s
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem sqrt_gap_at_endpoint (b : ℝ) :
    Tendsto (fun t : ℝ => Real.sqrt (b-t)) (𝓝[<] b) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ => Real.sqrt (b-t)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (x := b) (s := Iio b)
  · filter_upwards [self_mem_nhdsWithin (s := Iio b)] with t ht
    exact Real.sqrt_pos.2 (sub_pos.2 ht)

private theorem finite_endpoint_sqrt_slope
    {ι : Type} [Fintype ι]
    (j : ι) (r a : ι → ℝ) (hrj : r j = 1)
    (hr : ∀ i, i ≠ j → r i ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    Tendsto (fun t : ℝ =>
      ((∑ i, a i * kernel (r i - (b-t))) - ∑ i, a i * kernel (r i))/Real.sqrt (b-t))
      (𝓝[<] b) (𝓝 (2 * a j)) := by
  have h := (finite_endpoint_slope j r a hrj hr).comp (sqrt_gap_at_endpoint b)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio b)] with t ht
  have hnonneg : 0 ≤ b-t := sub_nonneg.mpr (le_of_lt ht)
  simp only [Function.comp_apply, Real.sq_sqrt hnonneg]

/-- Only the last node contributes to the leading square-root term. -/
theorem translated_endpoint_sqrt_slope (n : ℕ) (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) (hmax : u (Fin.last (n + 1)) < 1) :
    let b := 1 - u (Fin.last (n + 1))
    let denominator := ∏ j ∈ Finset.univ.erase (Fin.last (n + 1)),
      (u (Fin.last (n + 1)) - u j)
    0 < 2 / denominator ∧
      Tendsto (fun t => (translationCoeff n u t - translationCoeff n u b) /
        Real.sqrt (b - t)) (𝓝[<] b) (𝓝 (2 / denominator)) := by
  let last := Fin.last (n + 1)
  let b := 1 - u last
  let r (i : Fin (n + 2)) := b + u i
  let a (i : Fin (n + 2)) := (∏ j ∈ Finset.univ.erase i, (u i - u j))⁻¹
  have hlast : r last = 1 := by dsimp [r, b]; ring
  have hinterior (i : Fin (n + 2)) (hi : i ≠ last) : r i ∈ Ioo (0 : ℝ) 1 := by
    have hlower := hmono.monotone (Fin.zero_le i)
    have hupper := hmono (lt_of_le_of_ne (Fin.le_last i) hi)
    dsimp [r, b]
    exact ⟨by linarith, by linarith⟩
  have hden : 0 < ∏ j ∈ Finset.univ.erase last, (u last - u j) := by
    apply Finset.prod_pos
    intro i hi
    exact sub_pos.mpr (hmono (lt_of_le_of_ne (Fin.le_last i) (Finset.ne_of_mem_erase hi)))
  refine ⟨div_pos (by norm_num) hden, ?_⟩
  change Tendsto (fun t => (translationCoeff n u t - translationCoeff n u b) /
    Real.sqrt (b - t)) (𝓝[<] b) (𝓝 (2 / ∏ j ∈ Finset.univ.erase last, (u last - u j)))
  rw [div_eq_mul_inv]
  apply (finite_endpoint_sqrt_slope last r a hlast hinterior b).congr
  intro t
  rw [translationCoeff_formula n u hmono t, translationCoeff_formula n u hmono b]
  have hshift (i : Fin (n + 2)) : r i - (b - t) = t + u i := by dsimp [r]; ring
  simp only [hshift, a, r, div_eq_mul_inv, mul_comm]

private def normalizedSamples {n : ℕ} (k : Fin (n + 2) → ℝ)
    (y : Fin (n + 2) → ℝ) : Fin (n + 2) → ℝ :=
  fun i => y i / ((1 + k i) * (depth (k i)) ^ 2)

private def samplePolynomial {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ)
    (y : Fin (n + 2) → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i => t + u i) (normalizedSamples k y)

private def kernelPolynomial {n : ℕ} (u : Fin (n + 2) → ℝ) (t : ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i => t + u i) (fun i => kernel (t + u i))

private lemma samplePolynomial_eq {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ)
    (hmono : StrictMono u) (hk : ∀ i, k i ∈ Ioc (0 : ℝ) 1)
    (hdepth : ∀ i, depth (k i) = t + u i) (w : Fin (n + 2) → ℝ) :
    let y i := multiplicityCoefficient (finiteMultiplicityWeights w) (k i)
    let p := normalizedPoly w
    samplePolynomial u k t y = C (p.coeff 0) * kernelPolynomial u t - p.divX := by
  let x (i : Fin (n + 2)) := t + u i
  let p := normalizedPoly w
  let h := kernelPolynomial u t
  have hx : StrictMono x := fun i j hij => by dsimp [x]; linarith [hmono hij]
  have hdeg : h.degree < (Finset.univ : Finset (Fin (n + 2))).card :=
    Lagrange.degree_interpolate_lt _ hx.injective.injOn
  have hp : p.natDegree ≤ n + 1 := by simpa [p] using normalizedPoly_degree w
  have hdiv : p.divX.natDegree ≤ n := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  change _ = C (p.coeff 0) * h - p.divX
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ hx.injective.injOn
  · have hconst : (C (p.coeff 0)).degree ≤ 0 := degree_C_le
    have hmul : (C (p.coeff 0) * h).degree ≤ h.degree :=
      (degree_mul_le _ _).trans (by simpa [add_comm] using (add_le_add_right hconst h.degree))
    have hn : (n : WithBot ℕ) < (Finset.univ : Finset (Fin (n + 2))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (show n < n + 2 by omega)
    exact (degree_sub_le _ _).trans_lt (max_lt (hmul.trans_lt hdeg)
      ((degree_le_of_natDegree_le hdiv).trans_lt hn))
  · intro i hi
    have hv := normalized_coefficient_reading (by omega) w (hk i)
    rw [hdepth i] at hv
    rw [eval_sub, eval_mul, eval_C]
    change _ * (kernelPolynomial u t).eval (x i) - p.divX.eval (x i) = _
    rw [kernelPolynomial, Lagrange.eval_interpolate_at_node _ hx.injective.injOn hi]
    simpa only [samplePolynomial, normalizedSamples, p, x, hdepth i] using hv.symm

private lemma scaled_weight_polynomial {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ)
    (hmono : StrictMono u) (hk : ∀ i, k i ∈ Ioc (0 : ℝ) 1)
    (hdepth : ∀ i, depth (k i) = t + u i) (w : Fin (n + 2) → ℝ) :
    let y i := multiplicityCoefficient (finiteMultiplicityWeights w) (k i)
    let q := samplePolynomial u k t y
    let d := translationCoeff n u t
    C d * normalizedPoly w =
      C (q.coeff (n + 1)) * (1 + kernelPolynomial u t * X) - C d * q * X := by
  let p := normalizedPoly w
  let h := kernelPolynomial u t
  let d := translationCoeff n u t
  have hp : p.natDegree ≤ n + 1 := by simpa [p] using normalizedPoly_degree w
  have hdiv : p.divX.natDegree < n + 1 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  have hd : h.coeff (n + 1) = d := rfl
  have hq := samplePolynomial_eq u k t hmono hk hdepth w
  dsimp only at hq ⊢
  rw [hq, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hdiv, sub_zero, hd]
  change C d * p =
    C (p.coeff 0 * d) * (1 + h * X) - C d * (C (p.coeff 0) * h - p.divX) * X
  rw [map_mul]
  calc
    C d * p = C d * (p.divX * X + C (p.coeff 0)) :=
      congrArg (C d * ·) (divX_mul_X_add p).symm
    _ = _ := by ring

private lemma continuous_shifted_product_coeff {ι : Type} (u : ι → ℝ)
    (s : Finset ι) (m : ℕ) :
    Continuous (fun t : ℝ => (∏ i ∈ s, (X - C (t + u i))).coeff m) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simpa using continuous_const (y := (1 : ℝ[X]).coeff m)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have hs : Continuous (fun t : ℝ => t + u i) := continuous_id.add continuous_const
    cases m with
    | zero =>
      simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
      exact (hs.mul (ih 0)).neg
    | succ m =>
      simp only [coeff_X_sub_C_mul]
      exact (ih m).sub (hs.mul (ih (m + 1)))

private lemma continuous_basis_coeff {n : ℕ} (u : Fin (n + 2) → ℝ)
    (i : Fin (n + 2)) (m : ℕ) :
    Continuous (fun t : ℝ =>
      (Lagrange.basis Finset.univ (fun j => t + u j) i).coeff m) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, add_sub_add_left_eq_sub,
    Finset.prod_mul_distrib, ← map_prod, coeff_C_mul]
  exact continuous_const.mul (continuous_shifted_product_coeff u (Finset.univ.erase i) m)

private lemma continuousWithinAt_interp_coeff {n : ℕ} (u : Fin (n + 2) → ℝ)
    (v : ℝ → Fin (n + 2) → ℝ) {s : Set ℝ} {t : ℝ}
    (hv : ∀ i, ContinuousWithinAt (fun p => v p i) s t) (m : ℕ) :
    ContinuousWithinAt (fun p =>
      (Lagrange.interpolate Finset.univ (fun i => p + u i) (v p)).coeff m) s t := by
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]
  exact tendsto_finsetSum _ (fun i _ =>
    (hv i).mul (continuous_basis_coeff u i m).continuousAt.continuousWithinAt)

private def weightCoordinates (n : ℕ) : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
  (LinearEquiv.ofBijective (polynomialCoordinates (n + 1)) (by
    have h (w : Fin (n + 2) → ℝ) : (normalizedPoly w).natDegree ≤ n + 1 := by
      simpa using normalizedPoly_degree w
    have hinj : Function.Injective (polynomialCoordinates (n + 1)) := by
      intro w v hwv
      apply eq_weights_of_normalizedPoly_eq
      apply (ext_iff_natDegree_le (h w) (h v)).2
      intro j hj
      exact congrFun hwv ⟨j, Nat.lt_succ_of_le hj⟩
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩)).toContinuousLinearEquiv

private def sampling {n : ℕ} (k : Fin (n + 2) → ℝ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun w i := multiplicityCoefficient (finiteMultiplicityWeights w) (k i)
  map_add' w v := funext fun i => coefficient_add w v (k i)
  map_smul' a w := funext fun i => coefficient_smul a w (k i)

private def normalizer (k : ℝ) : ℝ := (1 + k) * (depth k) ^ 2

private def interpolationMap {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ[X] :=
  (Lagrange.interpolate Finset.univ (fun i => t + u i)).comp
    (LinearMap.pi fun i => (normalizer (k i))⁻¹ • LinearMap.proj i)

private lemma interpolationMap_apply {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ)
    (y : Fin (n + 2) → ℝ) :
    interpolationMap u k t y = samplePolynomial u k t y := by
  unfold interpolationMap samplePolynomial
  rw [LinearMap.comp_apply]
  congr 1
  funext i
  simp [normalizedSamples, normalizer, div_eq_mul_inv, mul_comm]

private def reconstructionPolynomial {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ)
    (y : Fin (n + 2) → ℝ) : ℝ[X] :=
  let q := samplePolynomial u k t y
  C (q.coeff (n + 1)) * (1 + kernelPolynomial u t * X) -
    C (translationCoeff n u t) * q * X

private def reconstructionCoordinates {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  LinearMap.toContinuousLinearMap <| LinearMap.pi fun i =>
    ((1 + kernelPolynomial u t * X).coeff i.val • lcoeff ℝ (n + 1) -
      translationCoeff n u t •
        (if i.val = 0 then 0 else lcoeff ℝ (i.val - 1))).comp (interpolationMap u k t)

private lemma reconstructionCoordinates_apply {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ)
    (y : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    reconstructionCoordinates u k t y i = (reconstructionPolynomial u k t y).coeff i.val := by
  simp only [reconstructionCoordinates, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    lcoeff_apply, interpolationMap_apply, reconstructionPolynomial, coeff_sub, coeff_C_mul]
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · simp [hi, mul_comm]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [hj]
    simp [mul_comm]

private def scaledInverse {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  (weightCoordinates n).symm.toContinuousLinearMap.comp (reconstructionCoordinates u k t)

private lemma scaledInverse_sampling {n : ℕ} (u k : Fin (n + 2) → ℝ) (t : ℝ)
    (hmono : StrictMono u) (hk : ∀ i, k i ∈ Ioc (0 : ℝ) 1)
    (hdepth : ∀ i, depth (k i) = t + u i) (w : Fin (n + 2) → ℝ) :
    scaledInverse u k t (sampling k w) = translationCoeff n u t • w := by
  apply (weightCoordinates n).injective
  change (weightCoordinates n) ((weightCoordinates n).symm
    (reconstructionCoordinates u k t (sampling k w))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul]
  funext i
  rw [reconstructionCoordinates_apply]
  have h := scaled_weight_polynomial u k t hmono hk hdepth w
  change C (translationCoeff n u t) * normalizedPoly w =
    reconstructionPolynomial u k t (sampling k w) at h
  rw [← h, coeff_C_mul]
  rfl

private lemma parameterAtDepth_closed {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    parameterAtDepth r ∈ Ioc (0 : ℝ) 1 ∧ depth (parameterAtDepth r) = r := by
  rcases hr.2.eq_or_lt with h | h
  · subst r
    norm_num [parameterAtDepth, depth]
  · have hopen := show r ∈ Ioo (0 : ℝ) 1 from ⟨hr.1, h⟩
    exact ⟨⟨(parameterAtDepth_mem hopen).1, (parameterAtDepth_mem hopen).2.le⟩,
      depth_parameterAtDepth hopen⟩

private lemma translated_depth_mem {n : ℕ} (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) {t : ℝ}
    (ht : 0 < t) (htb : t ≤ 1 - u (Fin.last (n + 1))) (i : Fin (n + 2)) :
    t + u i ∈ Ioc (0 : ℝ) 1 := by
  have hlo := hmono.monotone (Fin.zero_le i)
  have hhi := hmono.monotone (Fin.le_last i)
  exact ⟨by linarith, by linarith⟩

private lemma continuous_parameterAtDepth : Continuous parameterAtDepth := by
  unfold parameterAtDepth
  refine Continuous.div (by fun_prop) (by fun_prop) fun r => ?_
  have hs := Real.sqrt_nonneg (1 - r)
  positivity

private lemma continuousAt_normalizer {k : ℝ} (hk : 0 < k) : ContinuousAt normalizer k := by
  unfold normalizer depth
  have hkden : 1 + k ≠ 0 := by positivity
  have hc : ContinuousAt (fun r : ℝ => 1 + r) k := by fun_prop
  have hd : ContinuousAt (fun r : ℝ => 4 * r / (1 + r)^2) k :=
    ContinuousAt.div (by fun_prop) (hc.pow 2) (pow_ne_zero _ hkden)
  exact hc.mul (hd.pow 2)

private lemma continuousWithinAt_reconstruction {n : ℕ} (u : Fin (n + 2) → ℝ)
    {k : ℝ → Fin (n + 2) → ℝ} {b : ℝ} {s : Set ℝ}
    (hr : ∀ i, 0 < b + u i)
    (hk : ∀ i, 0 < k b i)
    (hσ : ∀ i, normalizer (k b i) ≠ 0)
    (hc : ∀ i, ContinuousAt (fun t => k t i) b)
    (y : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    ContinuousWithinAt (fun t => reconstructionCoordinates u (k t) t y i) s b := by
  have hsample (m : ℕ) : ContinuousWithinAt (fun t => (samplePolynomial u (k t) t y).coeff m)
      s b := by
    apply continuousWithinAt_interp_coeff
    intro j
    exact ((continuousAt_const.div ((continuousAt_normalizer (hk j)).comp
      (f := fun t => k t j) (hc j))
      (hσ j)).continuousWithinAt : ContinuousWithinAt (fun t => y j / normalizer (k t j)) _ _)
  have hkernel (m : ℕ) : ContinuousWithinAt (fun t => (kernelPolynomial u t).coeff m)
      s b := by
    apply continuousWithinAt_interp_coeff
    intro j
    exact ((continuousAt_kernel (hr j)).comp (f := fun t => t + u j)
      (by fun_prop)).continuousWithinAt
  have hd : ContinuousWithinAt (translationCoeff n u) s b := hkernel (n + 1)
  simp_rw [reconstructionCoordinates_apply, reconstructionPolynomial, coeff_sub, coeff_C_mul]
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · simp only [hi, coeff_add, coeff_one_zero, coeff_mul_X_zero, add_zero, mul_one, sub_zero]
    exact hsample (n + 1)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    simp only [hj, coeff_add, coeff_one, Nat.succ_ne_zero, ite_false, coeff_mul_X, zero_add,
      coeff_C_mul]
    exact ((hsample (n + 1)).mul (hkernel j)).sub (hd.mul (hsample j))

private lemma continuousWithinAt_scaledInverse {n : ℕ} (u : Fin (n + 2) → ℝ)
    {k : ℝ → Fin (n + 2) → ℝ} {b : ℝ} {s : Set ℝ}
    (hr : ∀ i, 0 < b + u i)
    (hk : ∀ i, 0 < k b i)
    (hσ : ∀ i, normalizer (k b i) ≠ 0)
    (hc : ∀ i, ContinuousAt (fun t => k t i) b) :
    ContinuousWithinAt (fun t => scaledInverse u (k t) t) s b := by
  let columns := ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := Fin (n + 2) → ℝ) (Fin (n + 2))
  have hcols : ContinuousWithinAt (fun t => columns (scaledInverse u (k t) t)) s b := by
    apply tendsto_pi_nhds.2
    intro j
    change ContinuousWithinAt (fun t => scaledInverse u (k t) t (Pi.single j 1)) s b
    apply (weightCoordinates n).symm.continuous.continuousAt.comp_continuousWithinAt
    exact tendsto_pi_nhds.2 fun i =>
      continuousWithinAt_reconstruction u hr hk hσ hc (Pi.single j 1) i
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    columns.symm.continuous.continuousAt.comp_continuousWithinAt hcols

private def leadingSample {n : ℕ} (u k : Fin (n + 2) → ℝ) (b : ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((lcoeff ℝ (n + 1)).comp (interpolationMap u k b))

private def singularDirection {n : ℕ} (u : Fin (n + 2) → ℝ) (b : ℝ) :
    Fin (n + 2) → ℝ :=
  (weightCoordinates n).symm (fun i => (1 + kernelPolynomial u b * X).coeff i.val)

private lemma scaledInverse_factorization {n : ℕ} (u k : Fin (n + 2) → ℝ) (b : ℝ)
    (hd : translationCoeff n u b = 0) :
    scaledInverse u k b = (leadingSample u k b).smulRight (singularDirection u b) := by
  apply ContinuousLinearMap.ext
  intro y
  apply (weightCoordinates n).injective
  change weightCoordinates n ((weightCoordinates n).symm (reconstructionCoordinates u k b y)) =
    weightCoordinates n (leadingSample u k b y • singularDirection u b)
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul]
  unfold singularDirection
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  simp [reconstructionCoordinates_apply, reconstructionPolynomial, hd, leadingSample,
    interpolationMap_apply, coeff_C_mul]

private lemma leadingSample_ne_zero {n : ℕ} (u k : Fin (n + 2) → ℝ) (b : ℝ)
    (hmono : StrictMono u) (hσ : ∀ i, normalizer (k i) ≠ 0) :
    leadingSample u k b ≠ 0 := by
  let x (i : Fin (n + 2)) := b + u i
  let y (i : Fin (n + 2)) := normalizer (k i) * x i ^ (n + 1)
  have hx : StrictMono x := by
    intro i j hij
    change b + u i < b + u j
    linarith [hmono hij]
  have hq : samplePolynomial u k b y = X ^ (n + 1) := by
    symm
    apply Lagrange.eq_interpolate_of_eval_eq _ hx.injective.injOn
    · have hdeg : (↑(n + 1) : WithBot ℕ) < ↑(n + 2) := by
        exact_mod_cast Nat.lt_succ_self (n + 1)
      simpa [degree_X_pow] using hdeg
    · intro i _
      have hy : normalizedSamples k y i = x i ^ (n + 1) := by
        change (normalizer (k i) * x i ^ (n + 1)) / normalizer (k i) = _
        exact mul_div_cancel_left₀ _ (hσ i)
      rw [hy]
      simp [x]
  intro h
  have he := DFunLike.congr_fun h y
  simp [leadingSample, interpolationMap_apply, hq] at he

private lemma singularDirection_ne_zero {n : ℕ} (u : Fin (n + 2) → ℝ) (b : ℝ) :
    singularDirection u b ≠ 0 := by
  intro h
  have h0 := congrArg (fun v => weightCoordinates n v (0 : Fin (n + 2))) h
  simp [singularDirection, coeff_add] at h0

private def translatedParameter {n : ℕ} (u : Fin (n + 2) → ℝ) (t : ℝ)
    (i : Fin (n + 2)) : ℝ :=
  parameterAtDepth (t + u i)

private lemma translated_sampling_data {n : ℕ} (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) {t : ℝ}
    (ht : 0 < t) (htb : t ≤ 1 - u (Fin.last (n + 1))) (i : Fin (n + 2)) :
    translatedParameter u t i ∈ Ioc (0 : ℝ) 1 ∧
      depth (translatedParameter u t i) = t + u i :=
  parameterAtDepth_closed (translated_depth_mem u hmono hzero ht htb i)

private lemma translated_normalizer_ne_zero {n : ℕ} (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) {t : ℝ}
    (ht : 0 < t) (htb : t ≤ 1 - u (Fin.last (n + 1))) (i : Fin (n + 2)) :
    normalizer (translatedParameter u t i) ≠ 0 := by
  obtain ⟨hk, hr⟩ := translated_sampling_data u hmono hzero ht htb i
  have hri := (translated_depth_mem u hmono hzero ht htb i).1
  unfold normalizer
  rw [hr]
  exact (mul_pos (by linarith [hk.1]) (pow_pos hri 2)).ne'

private lemma continuousWithinAt_translated_scaledInverse {n : ℕ} (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) {t : ℝ} {s : Set ℝ}
    (ht : 0 < t) (htb : t ≤ 1 - u (Fin.last (n + 1))) :
    ContinuousWithinAt (fun q => scaledInverse u (translatedParameter u q) q) s t := by
  apply continuousWithinAt_scaledInverse u
  · exact fun i => (translated_depth_mem u hmono hzero ht htb i).1
  · exact fun i => (translated_sampling_data u hmono hzero ht htb i).1.1
  · exact translated_normalizer_ne_zero u hmono hzero ht htb
  · intro i
    exact continuous_parameterAtDepth.continuousAt.comp (f := fun q => q + u i) (by fun_prop)

private lemma translated_scaledInverse_ne_zero {n : ℕ} (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) {t : ℝ}
    (ht : 0 < t) (htb : t ≤ 1 - u (Fin.last (n + 1))) (hd : translationCoeff n u t = 0) :
    scaledInverse u (translatedParameter u t) t ≠ 0 := by
  rw [scaledInverse_factorization _ _ _ hd]
  have hn := leadingSample_ne_zero u (translatedParameter u t) t hmono
    (translated_normalizer_ne_zero u hmono hzero ht htb)
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hn
  intro h
  have he := DFunLike.congr_fun h y
  simp only [ContinuousLinearMap.smulRight_apply, zero_apply] at he hy
  exact (smul_ne_zero hy (singularDirection_ne_zero u t)) he

private def translatedInverse {n : ℕ} (u : Fin (n + 2) → ℝ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  (translationCoeff n u t)⁻¹ • scaledInverse u (translatedParameter u t) t

private lemma translatedInverse_inverse {n : ℕ} (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) {t : ℝ}
    (ht : 0 < t) (htb : t ≤ 1 - u (Fin.last (n + 1))) (hd : translationCoeff n u t ≠ 0) :
    Function.LeftInverse (translatedInverse u t) (sampling (translatedParameter u t)) ∧
      Function.RightInverse (translatedInverse u t) (sampling (translatedParameter u t)) := by
  have hdata := translated_sampling_data u hmono hzero ht htb
  have hleft : Function.LeftInverse (translatedInverse u t)
      (sampling (translatedParameter u t)) := by
    intro w
    change (translationCoeff n u t)⁻¹ • scaledInverse u (translatedParameter u t) t
      (sampling (translatedParameter u t) w) = w
    rw [scaledInverse_sampling u _ t hmono (fun i => (hdata i).1) (fun i => (hdata i).2),
      smul_smul, inv_mul_cancel₀ hd, one_smul]
  exact ⟨hleft, hleft.rightInverse_of_surjective
    (LinearMap.surjective_of_injective hleft.injective)⟩

private lemma translatedInverse_scale {n : ℕ} (u : Fin (n + 2) → ℝ) (t : ℝ)
    (hd : translationCoeff n u t ≠ 0) :
    translationCoeff n u t • translatedInverse u t =
      scaledInverse u (translatedParameter u t) t := by
  rw [translatedInverse, smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- The inverse multiplied by the leading interpolation coefficient tends to a rank-one
operator at a singular admissible translate. The functional reads the leading coefficient
after normalizing the sample values. The image direction is expressed in polynomial coordinates. -/
theorem translated_scaled_inverse_limit (n : ℕ) (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) (1 - u (Fin.last (n + 1))))
    (hsingular : translationCoeff n u c = 0) :
    let D := translationCoeff n u
    let x (t : ℝ) (i : Fin (n + 2)) := t + u i
    let k (t : ℝ) (i : Fin (n + 2)) := parameterAtDepth (x t i)
    let S := Ioc (0 : ℝ) (1 - u (Fin.last (n + 1))) ∩ {t | D t ≠ 0}
    let sample (t : ℝ) (w : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :=
      multiplicityCoefficient (finiteMultiplicityWeights w) (k t i)
    ∃ (inv : ℝ → ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)))
      (L : (Fin (n + 2) → ℝ) →L[ℝ] ℝ) (v : Fin (n + 2) → ℝ),
      L ≠ 0 ∧ v ≠ 0 ∧
      (∀ y, L y = (Lagrange.interpolate Finset.univ (x c)
        (fun i => y i / ((1 + k c i) * (x c i) ^ 2))).coeff (n + 1)) ∧
      (∀ i, polynomialCoordinates (n + 1) v i =
        (1 + Lagrange.interpolate Finset.univ (x c) (fun j => kernel (x c j)) * X).coeff i.val) ∧
      (∀ t ∈ S, Function.LeftInverse (inv t) (sample t) ∧
        Function.RightInverse (inv t) (sample t)) ∧
      Tendsto (fun t => D t • inv t) (𝓝[S] c) (𝓝 (L.smulRight v)) := by
  dsimp only
  let k := translatedParameter u c
  refine ⟨translatedInverse u, leadingSample u k c, singularDirection u c,
    leadingSample_ne_zero u k c hmono (translated_normalizer_ne_zero u hmono hzero hc.1 hc.2),
    singularDirection_ne_zero u c, ?_, ?_, ?_, ?_⟩
  · intro y
    simp only [leadingSample, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      lcoeff_apply, interpolationMap_apply, samplePolynomial]
    have hd (i : Fin (n + 2)) := (translated_sampling_data u hmono hzero hc.1 hc.2 i).2
    change (Lagrange.interpolate Finset.univ (fun i => c + u i)
      (fun i => y i / ((1 + k i) * (depth (translatedParameter u c i)) ^ 2))).coeff (n + 1) =
      (Lagrange.interpolate Finset.univ (fun i => c + u i)
      (fun i => y i / ((1 + k i) * (c + u i) ^ 2))).coeff (n + 1)
    simp_rw [hd]
  · intro i
    change weightCoordinates n (singularDirection u c) i = _
    rw [singularDirection, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · exact fun t ht => translatedInverse_inverse u hmono hzero ht.1.1 ht.1.2 ht.2
  · rw [← scaledInverse_factorization u k c hsingular]
    apply (continuousWithinAt_translated_scaledInverse u hmono hzero hc.1 hc.2).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin (s :=
      Ioc (0 : ℝ) (1 - u (Fin.last (n + 1))) ∩ {t | translationCoeff n u t ≠ 0})] with t ht
    exact (translatedInverse_scale u t ht.2).symm

/-- At an interior singular translate of an odd grid, the inverse norm times
the distance to the singular translate tends to a finite strictly positive value. -/
theorem translated_interior_inverse_norm (n : ℕ) (hn : Even (n + 1)) (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) (1 - u (Fin.last (n + 1))))
    (hsingular : translationCoeff n u c = 0) :
    let sample (t : ℝ) (w : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :=
      multiplicityCoefficient (finiteMultiplicityWeights w) (parameterAtDepth (t + u i))
    ∃ inv : ℝ → ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)),
      (∀ᶠ t in 𝓝[≠] c, Function.LeftInverse (inv t) (sample t) ∧
        Function.RightInverse (inv t) (sample t)) ∧
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun t => |t - c| * ‖inv t‖) (𝓝[≠] c) (𝓝 L) := by
  let b := 1 - u (Fin.last (n + 1))
  let D := translationCoeff n u
  let scaled (t : ℝ) := scaledInverse u (translatedParameter u t) t
  have hmax : u (Fin.last (n + 1)) < 1 := by linarith [hc.1, hc.2]
  have hnodes (i : Fin (n + 2)) : c + u i ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨(translated_depth_mem u hmono hzero hc.1 hc.2.le i).1, ?_⟩
    linarith [hc.2, hmono.monotone (Fin.le_last i)]
  obtain ⟨_, _, _, _, _, _, hdist, _⟩ := translated_sampling_classification n hn u hmono hzero hmax
  have hadmissible : ∀ᶠ t in 𝓝[≠] c, t ∈ Ioo (0 : ℝ) b :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hc.1 hc.2)
  have hne : ∀ᶠ t in 𝓝[≠] c, t ≠ c := self_mem_nhdsWithin
  have hbound : ∀ᶠ t in 𝓝[≠] c, 2 * (n + 2 : ℝ) * |t - c| ≤ |D t| := by
    filter_upwards [hadmissible] with t ht
    exact hdist c ⟨hc.1, hc.2.le⟩ hsingular t ⟨ht.1, ht.2.le⟩
  let d := (Lagrange.interpolate Finset.univ (fun i => c + u i)
    (fun i => deriv kernel (c + u i))).coeff (n + 1)
  have hratio : Tendsto (fun t => |D t| / |t - c|) (𝓝[≠] c) (𝓝 |d|) := by
    have h := (translationCoeff_deriv n u hmono hnodes).tendsto_slope.abs
    simp only [slope_def_field, hsingular, sub_zero, abs_div] at h
    exact h
  have hbnd : 2 * (n + 2 : ℝ) ≤ |d| := by
    apply ge_of_tendsto hratio
    filter_upwards [hne, hbound] with t ht hb
    exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ht))).2 hb
  have hdpos : 0 < |d| := lt_of_lt_of_le (by positivity) hbnd
  change ∃ inv : ℝ → ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)),
    (∀ᶠ t in 𝓝[≠] c, Function.LeftInverse (inv t) (sampling (translatedParameter u t)) ∧
      Function.RightInverse (inv t) (sampling (translatedParameter u t))) ∧
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun t => |t - c| * ‖inv t‖) (𝓝[≠] c) (𝓝 L)
  have hD : ∀ᶠ t in 𝓝[≠] c, D t ≠ 0 := by
    filter_upwards [hne, hbound] with t ht hb
    have hpos : 0 < 2 * (n + 2 : ℝ) * |t - c| :=
      mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr ht))
    exact abs_pos.mp (hpos.trans_le hb)
  refine ⟨translatedInverse u, ?_, ‖scaled c‖ / |d|, ?_, ?_⟩
  · filter_upwards [hadmissible, hD] with t ht hDt
    exact translatedInverse_inverse u hmono hzero ht.1 ht.2.le hDt
  · exact div_pos (norm_pos_iff.mpr
      (translated_scaledInverse_ne_zero u hmono hzero hc.1 hc.2.le hsingular)) hdpos
  · have hnorm : Tendsto (fun t => ‖scaled t‖) (𝓝[≠] c) (𝓝 ‖scaled c‖) :=
      (continuousWithinAt_translated_scaledInverse u hmono hzero hc.1 hc.2.le).norm
    apply (hnorm.div hratio hdpos.ne').congr'
    filter_upwards [hne, hD] with t ht hDt
    change ‖scaled t‖ / (|D t| / |t - c|) =
      |t - c| * ‖(D t)⁻¹ • scaled t‖
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    field_simp [(abs_pos.mpr hDt).ne', (abs_pos.mpr (sub_ne_zero.mpr ht)).ne']
    <;> ring

/-- At a singular right endpoint, the inverse is defined just below the endpoint. Its
operator norm, multiplied by the square root of the remaining translation, tends to a
finite strictly positive value. -/
theorem translated_endpoint_inverse_norm (n : ℕ) (u : Fin (n + 2) → ℝ)
    (hmono : StrictMono u) (hzero : u 0 = 0) (hmax : u (Fin.last (n + 1)) < 1)
    (hsingular : translationCoeff n u (1 - u (Fin.last (n + 1))) = 0) :
    let b := 1 - u (Fin.last (n + 1))
    let sample (t : ℝ) (w : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :=
      multiplicityCoefficient (finiteMultiplicityWeights w) (parameterAtDepth (t + u i))
    ∃ inv : ℝ → ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)),
      (∀ᶠ t in 𝓝[<] b, Function.LeftInverse (inv t) (sample t) ∧
        Function.RightInverse (inv t) (sample t)) ∧
      ∃ L : ℝ, 0 < L ∧
        Tendsto (fun t => Real.sqrt (b - t) * ‖inv t‖) (𝓝[<] b) (𝓝 L) := by
  let b := 1 - u (Fin.last (n + 1))
  let k := translatedParameter u
  let D := translationCoeff n u
  let scaled (t : ℝ) := scaledInverse u (k t) t
  let inv := translatedInverse u
  change ∃ inv' : ℝ → ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)),
    (∀ᶠ t in 𝓝[<] b, Function.LeftInverse (inv' t) (sampling (k t)) ∧
      Function.RightInverse (inv' t) (sampling (k t))) ∧
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun t => Real.sqrt (b - t) * ‖inv' t‖) (𝓝[<] b) (𝓝 L)
  have hb : 0 < b := sub_pos.mpr hmax
  obtain ⟨hc, hlim⟩ := translated_endpoint_sqrt_slope n u hmono hzero hmax
  let c := 2 / ∏ j ∈ Finset.univ.erase (Fin.last (n + 1)),
    (u (Fin.last (n + 1)) - u j)
  change 0 < c at hc
  change Tendsto (fun t => (D t - D b) / Real.sqrt (b - t)) (𝓝[<] b) (𝓝 c) at hlim
  rw [show D b = 0 from hsingular] at hlim
  simp only [sub_zero] at hlim
  have hd : ∀ᶠ t in 𝓝[<] b, 0 < D t / Real.sqrt (b - t) :=
    hlim.eventually (lt_mem_nhds hc)
  refine ⟨inv, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hb, hd] with t ht hpos
    have hdne : D t ≠ 0 := fun hz => by simp [hz] at hpos
    exact translatedInverse_inverse u hmono hzero ht.1 ht.2.le hdne
  · have hnorm : Tendsto (fun t => ‖scaled t‖) (𝓝[<] b) (𝓝 ‖scaled b‖) :=
      (continuousWithinAt_translated_scaledInverse u hmono hzero hb le_rfl).norm
    have hnonzero : scaled b ≠ 0 :=
      translated_scaledInverse_ne_zero u hmono hzero hb le_rfl hsingular
    refine ⟨‖scaled b‖ / c, div_pos (norm_pos_iff.mpr hnonzero) hc, ?_⟩
    apply (hnorm.div hlim hc.ne').congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio b), hd] with t ht hpos
    have hs : 0 < Real.sqrt (b - t) := Real.sqrt_pos.2 (sub_pos.2 ht)
    have hdpos : 0 < D t := (div_pos_iff_of_pos_right hs).mp hpos
    change ‖scaled t‖ / (D t / Real.sqrt (b - t)) =
      Real.sqrt (b - t) * ‖(D t)⁻¹ • scaled t‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdpos)]
    field_simp [hs.ne', hdpos.ne']

end D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSamplingStability
