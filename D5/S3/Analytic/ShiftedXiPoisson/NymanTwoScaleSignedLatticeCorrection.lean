/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanTwoScaleSignedLatticeCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanTwoScaleSignedLatticeCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Preserve both scale weights in the signed five-rate lattice estimate. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGapSignedCorrection

open MeasureTheory Set Real Finset
open scoped BigOperators
open D5.S3.Analytic.ShiftedXiPoisson
open NymanFiniteGapMovingDepth (positiveRemainder)
open NymanCriticalPairing (positiveRemainder_perm)
open NymanUniformFourthGap (positiveRemainder_eq_simplex_power uniformPower)
open NymanUniformFourthGapSignedCorrection (affine_power_signed_damped)
open D5.S3.Geometry.AlphaGeometry.PositiveSimplexGeometryAndMixing (chart chart_castSucc chart_last)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplexCoords_isCompact)

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanTwoScaleSignedLatticeCorrection

noncomputable def cutoffNormalization (K : ℝ) : ℝ :=
  (K+1)*(K+2)*(K+3)*(K+4)/K^4

noncomputable def exponentialCoordinates (u : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![u 2, u 3, 1 - (u 0 + u 1 + u 2 + u 3)]

private theorem coords_sum (u : Fin 4 → ℝ) : ∑ i, exponentialCoordinates u i = 1 - (u 0 + u 1) := by
  simp [exponentialCoordinates, Fin.sum_univ_three]
  ring

noncomputable def affineRate (a : Fin 3 → ℝ) (K lam rho : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (∑ i, exponentialCoordinates u i * exp (a i / K)) + u 0 * (1-lam/K) + u 1 * (1-rho/K)

noncomputable def leadingExponent (a : Fin 3 → ℝ) (lam rho : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (∑ i, exponentialCoordinates u i * a i) - (lam * u 0 + rho * u 1)

noncomputable def quadraticCorrection (a : Fin 3 → ℝ) (lam rho : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  ((∑ i, exponentialCoordinates u i * (a i)^2) - (leadingExponent a lam rho u)^2) / 2

noncomputable def zeroSpectrumRemainder (a : Fin 3 → ℝ) (k : ℕ) (lam rho : ℝ) : ℝ :=
  positiveRemainder [1-lam/k, exp (a 0/k), exp (a 1/k), exp (a 2/k), 1-rho/k] k 0

private theorem identity (a : Fin 3 → ℝ) (k : ℕ) (lam rho : ℝ) (hk : 0 < k)
    (hl : lam ≤ k) (hr : rho ≤ k) :
    zeroSpectrumRemainder a k lam rho / (k : ℝ)^4 =
      ∫ u in simplexCoords 5, cutoffNormalization k * (affineRate a k lam rho u)^k := by
  let K : ℝ := k
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hk
  let b : Fin 5 → ℝ :=
    ![1-lam/K, 1-rho/K, exp (a 0/K), exp (a 1/K), exp (a 2/K)]
  have hb : List.ofFn b = [1-lam/K, 1-rho/K, exp (a 0/K), exp (a 1/K), exp (a 2/K)] := by
    simp [b, List.ofFn_succ]
  have hp : [1-lam/K, exp (a 0/K), exp (a 1/K), exp (a 2/K), 1-rho/K].Perm
      [1-lam/K, 1-rho/K, exp (a 0/K), exp (a 1/K), exp (a 2/K)] := by
    apply List.Perm.cons
    exact List.perm_append_comm (l₁ := [exp (a 0/K), exp (a 1/K), exp (a 2/K)])
      (l₂ := [1-rho/K])
  have hl0 : 0 ≤ 1-lam/K := sub_nonneg.mpr ((div_le_one hK).2 hl)
  have hr0 : 0 ≤ 1-rho/K := sub_nonneg.mpr ((div_le_one hK).2 hr)
  have hperm := positiveRemainder_perm hp (by simp [hl0, hr0, exp_nonneg]) 0 le_rfl k
  have hchart (u : Fin 4 → ℝ) : (∑ i, b i * chart (n := 5) u i) = affineRate a k lam rho u := by
    rw [Fin.sum_univ_castSucc, chart_last (m := 4)]
    simp [b, K, chart_castSucc, Fin.sum_univ_four, Fin.sum_univ_three, affineRate, exponentialCoordinates]
    unfold D5.S3.Geometry.AlphaGeometry.PositiveSimplexGeometryAndMixing.remain
    rw [Fin.sum_univ_four]
    ring
  have hfactor : (((4 + k).factorial : ℝ) / k.factorial) =
      (K+1)*(K+2)*(K+3)*(K+4) := by
    rw [show 4 + k = (((k + 1) + 1) + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, K]
    field_simp
    ring
  change positiveRemainder _ k 0 / K^4 = _
  rw [hperm, ← hb, positiveRemainder_eq_simplex_power 4 k b, hfactor,
    integral_const_mul]
  simp only [hchart, cutoffNormalization, K]
  ring

private theorem effective (lam rho K h₁ h₂ : ℝ) (hl : 0 ≤ lam) (hr : 0 ≤ rho)
    (hlK : lam ≤ K) (hrK : rho ≤ K) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ K ∧ m * (h₁ + h₂) = lam * h₁ + rho * h₂ := by
  by_cases hz : h₁ + h₂ = 0
  · have h₁z : h₁ = 0 := by linarith
    have h₂z : h₂ = 0 := by linarith
    exact ⟨0, le_rfl, hl.trans hlK, by simp [h₁z, h₂z]⟩
  · have hh : 0 < h₁ + h₂ := lt_of_le_of_ne (add_nonneg hh₁ hh₂) (Ne.symm hz)
    refine ⟨(lam * h₁ + rho * h₂) / (h₁ + h₂), by positivity, (div_le_iff₀ hh).mpr ?_,
      div_mul_cancel₀ _ hz⟩
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hlK hh₁) (mul_le_mul_of_nonneg_right hrK hh₂)

private theorem norm_bounds (K : ℝ) (hK : 1 ≤ K) :
    0 ≤ cutoffNormalization K ∧ cutoffNormalization K ≤ 120 ∧ |cutoffNormalization K - 1| ≤ 119 / K ∧
      |cutoffNormalization K - 1 - 10 / K| ≤ 109 / K^2 := by
  have hK0 : 0 < K := by linarith
  have h12 : 1 / K^2 ≤ 1 / K := by
    apply one_div_le_one_div_of_le hK0
    nlinarith
  have h23 : 1 / K^3 ≤ 1 / K^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
  have h34 : 1 / K^4 ≤ 1 / K^3 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ K^3 by positivity) (sub_nonneg.mpr hK)]
  have h1 : 1 / K ≤ 1 := by exact (div_le_one hK0).2 hK
  have heq : cutoffNormalization K = 1 + 10*(1/K) + 35*(1/K^2) + 50*(1/K^3) + 24*(1/K^4) := by
    unfold cutoffNormalization
    field_simp
    ring
  have h0 : 0 ≤ 10*(1/K)+35*(1/K^2)+50*(1/K^3)+24*(1/K^4) := by positivity
  have h02 : 0 ≤ 35*(1/K^2)+50*(1/K^3)+24*(1/K^4) := by positivity
  rw [heq]
  simp only [div_eq_mul_inv, one_mul] at h12 h23 h34 h1 h0 h02 ⊢
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

private theorem normalize (K : ℝ) (hK : 1 ≤ K) {p e Q C d : ℝ}
    (he0 : 0 ≤ e) (he : e ≤ C*d) (hq : |e*Q| ≤ C*d)
    (hp : |p - e*(1+Q/K)| ≤ C/K^2*d) :
    |cutoffNormalization K * p - e*(1+(10+Q)/K)| ≤ (348*C)/K^2*d := by
  obtain ⟨hn0, hn, hn1, hn2⟩ := norm_bounds K hK
  have hK0 : 0 < K := by linarith
  have hfactor :
      cutoffNormalization K * p - e*(1+(10+Q)/K) =
        cutoffNormalization K * (p-e*(1+Q/K)) + e*(cutoffNormalization K-1-10/K) +
          (e*Q)*((cutoffNormalization K-1)/K) := by ring
  rw [hfactor]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul (cutoffNormalization K), abs_of_nonneg hn0, abs_mul e, abs_of_nonneg he0,
    abs_mul (e*Q), abs_div, abs_of_pos hK0]
  have hcross : |cutoffNormalization K - 1| / K ≤ 119 / K^2 := by
    simpa [div_div, pow_two] using div_le_div_of_nonneg_right hn1 hK0.le
  calc
    _ ≤ 120 * (C/K^2*d) + (C*d)*(109/K^2) + (C*d)*(119/K^2) := by
      apply add_le_add
      · exact add_le_add (mul_le_mul hn hp (abs_nonneg _) (by norm_num))
          (mul_le_mul he hn2 (abs_nonneg _) (le_trans he0 he))
      · exact mul_le_mul hq hcross (by positivity) ((abs_nonneg _).trans hq)
    _ = _ := by ring

private theorem pointwise (a : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam rho : ℝ) (u : Fin 4 → ℝ), 0 < k →
      0 ≤ lam → lam ≤ k → 0 ≤ rho → rho ≤ k → u ∈ simplexCoords 5 →
      |cutoffNormalization k * (affineRate a k lam rho u)^k -
        exp (leadingExponent a lam rho u) * (1+(10+quadraticCorrection a lam rho u)/k)| ≤
        C / (k : ℝ)^2 * exp (-(lam*u 0+rho*u 1)/2) := by
  let M : ℝ := 1 + ∑ i, |a i|
  have hM : 1 ≤ M := by
    have hs : 0 ≤ ∑ i, |a i| := sum_nonneg fun _ _ => abs_nonneg _
    linarith [show M = 1 + ∑ i, |a i| from rfl]
  have ha (i : Fin 3) : |a i| ≤ M := by
    have hi := Finset.single_le_sum (f := fun j => |a j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [show M = 1 + ∑ i, |a i| from rfl]
  obtain ⟨C, hC, hbound⟩ := affine_power_signed_damped a hM ha
  refine ⟨348*C, by positivity, ?_⟩
  intro k lam rho u hk hl hlK hr hrK hu
  obtain ⟨hu0, hus⟩ : (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1 := hu
  obtain ⟨m, hm, hmK, hmatch⟩ := effective lam rho k (u 0) (u 1) hl hr hlK hrK (hu0 0) (hu0 1)
  have hnonneg : ∀ i, 0 ≤ exponentialCoordinates u i := by
    rw [Fin.sum_univ_four] at hus
    intro i
    fin_cases i <;> simp [exponentialCoordinates]
    · exact hu0 2
    · exact hu0 3
    · linarith
  have hsum : (∑ i, exponentialCoordinates u i) ≤ 1 := by rw [coords_sum]; linarith [hu0 0, hu0 1]
  have hslack : 1 - ∑ i, exponentialCoordinates u i = u 0 + u 1 := by rw [coords_sum]; ring
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpow : uniformPower a k (1-m/k) (exponentialCoordinates u) = (affineRate a k lam rho u)^k := by
    unfold uniformPower affineRate
    congr 1
    rw [hslack]
    have heq : (u 0 + u 1) * (1-m/k) = u 0*(1-lam/k)+u 1*(1-rho/k) := by
      field_simp
      linear_combination -hmatch
    rw [heq]
    ring
  obtain ⟨hp, he, hq⟩ := hbound k m (exponentialCoordinates u) hk hm hmK hnonneg hsum
  simp only [hpow, hslack, hmatch] at hp he hq
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  exact normalize k hk1 (exp_nonneg (leadingExponent a lam rho u)) he hq hp



private theorem damping_one (a : ℝ) (ha : 0 ≤ a) :
    (∫ x in Icc (0 : ℝ) 1, exp (-(a*x)/2)) ≤ 4/(1+a) := by
  let f : ℝ → ℝ := fun x => exp (-(a*x)/2)
  have hcont : Continuous f := by unfold f; fun_prop
  have hvol : (∫ _ : ℝ in Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [setIntegral_const]
    norm_num [measureReal_def, Real.volume_Icc]
  by_cases h : a ≤ 1
  · calc
      _ ≤ ∫ _ : ℝ in Icc (0 : ℝ) 1, (1 : ℝ) :=
        setIntegral_mono_on (hcont.continuousOn.integrableOn_compact isCompact_Icc)
          (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
          measurableSet_Icc fun x hx =>
            exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (mul_nonneg ha hx.1)) (by norm_num))
      _ = 1 := hvol
      _ ≤ _ := (le_div_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith)
  · have hp : 0 < a := by linarith
    let F : ℝ → ℝ := fun x => (-2/a) * f x
    have hderiv (x : ℝ) : HasDerivAt F (f x) x := by
      have hd := (((hasDerivAt_id x).const_mul a).neg.div_const 2).exp.const_mul (-2/a)
      have heq : -2/a * (exp (-(a*x)/2) * (-(a*1)/2)) = f x := by
        dsimp [f]
        field_simp
      change HasDerivAt F (-2/a * (exp (-(a*x)/2) * (-(a*1)/2))) x at hd
      rwa [heq] at hd
    have hint : (∫ x in Icc 0 1, f x) = F 1 - F 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hcont.intervalIntegrable 0 1)
    change (∫ x in Icc 0 1, f x) ≤ _
    rw [hint]
    calc
      _ ≤ 2/a := by
        dsimp [F, f]
        rw [mul_zero, neg_zero, zero_div, exp_zero, mul_one]
        have he := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0) hp.le)
          (exp_nonneg (-(a*1)/2))
        rw [mul_one, neg_div] at he
        rw [neg_div]
        linarith
      _ ≤ _ := (div_le_div_iff₀ hp (by linarith : 0 < 1+a)).mpr (by linarith)

private theorem damping_product (lam rho : ℝ) (hl : 0 ≤ lam) (hr : 0 ≤ rho) :
    (∫ u : Fin 4 → ℝ in simplexCoords 5, exp (-(lam*u 0+rho*u 1)/2)) ≤
      16/((1+lam)*(1+rho)) := by
  let S := simplexCoords 5
  let B : Set (Fin 4 → ℝ) := univ.pi (fun _ => Icc 0 1)
  let f : Fin 4 → ℝ → ℝ := fun i t => exp (-(![lam,rho,0,0] : Fin 4 → ℝ) i*t/2)
  let g : (Fin 4 → ℝ) → ℝ := fun u => exp (-(lam*u 0+rho*u 1)/2)
  have hB : IsCompact B := by
    rw [show B = {u : Fin 4 → ℝ | ∀ i, u i ∈ Set.Icc (0:ℝ) 1} by
      ext u
      exact Set.mem_univ_pi]
    exact isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hg : Continuous g := by unfold g; fun_prop
  have hsub : S ⊆ B := by
    intro u hu
    obtain ⟨h0, hsum⟩ : (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1 := hu
    refine Set.mem_pi.mpr fun i _ => ⟨h0 i, ?_⟩
    exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => h0 j)
      (Finset.mem_univ i)).trans hsum
  have hmajor : (∫ u in S, g u) ≤ ∫ u in B, g u :=
    setIntegral_mono_set (hg.continuousOn.integrableOn_compact hB)
      (Filter.Eventually.of_forall fun _ => exp_nonneg _) (Filter.Eventually.of_forall hsub)
  have hgprod (u : Fin 4 → ℝ) : g u = ∏ i, f i (u i) := by
    simp [g, f, Fin.prod_univ_four]
    rw [← exp_add]
    congr 1
    ring
  have hfact : (∫ u in B, g u) = ∏ i, ∫ t in Icc 0 1, f i t := by
    simp_rw [B, hgprod]
    rw [volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod f
  rw [Fin.prod_univ_four] at hfact
  have hvol : (∫ _ : ℝ in Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [setIntegral_const]
    norm_num [measureReal_def, Real.volume_Icc]
  have hfl (t : ℝ) : f 0 t = exp (-(lam*t)/2) := by simp [f, neg_mul]
  have hfr (t : ℝ) : f 1 t = exp (-(rho*t)/2) := by simp [f, neg_mul]
  have hf2 (t : ℝ) : f 2 t = 1 := by simp [f]
  have hf3 (t : ℝ) : f 3 t = 1 := by simp [f]
  simp only [hfl, hfr, hf2, hf3, hvol, mul_one] at hfact
  refine hmajor.trans (hfact.le.trans ?_)
  have hn : 0 ≤ ∫ t : ℝ in Icc 0 1, exp (-(rho*t)/2) :=
    integral_nonneg fun _ => exp_nonneg _
  calc
    _ ≤ (4/(1+lam)) * (4/(1+rho)) :=
      mul_le_mul (damping_one lam hl) (damping_one rho hr) hn (by positivity)
    _ = _ := by rw [div_mul_div_comm]; norm_num

/-- Two independently scaled rates contribute two inverse-linear factors to the signed error. -/
theorem twoScale_signed_lattice_correction (a : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam rho : ℝ), 0 < k →
      0 ≤ lam → lam ≤ k → 0 ≤ rho → rho ≤ k →
      let I := ∫ u in simplexCoords 5, exp (leadingExponent a lam rho u)
      let L := ∫ u in simplexCoords 5, exp (leadingExponent a lam rho u) * (10+quadraticCorrection a lam rho u)
      let absError := ∫ u in simplexCoords 5, |cutoffNormalization k * (affineRate a k lam rho u)^k -
        exp (leadingExponent a lam rho u) * (1+(10+quadraticCorrection a lam rho u)/k)|
      |zeroSpectrumRemainder a k lam rho / (k : ℝ)^4 - I - L/k| ≤ absError ∧
        absError ≤ C/(k : ℝ)^2 * (∫ u in simplexCoords 5, Real.exp (-(lam*u 0+rho*u 1)/2)) ∧
        C/(k : ℝ)^2 * (∫ u in simplexCoords 5, Real.exp (-(lam*u 0+rho*u 1)/2)) ≤
          16*C/((k : ℝ)^2*(1+lam)*(1+rho)) ∧
        ∀ u ∈ simplexCoords 5,
          |cutoffNormalization k * (affineRate a k lam rho u)^k -
            Real.exp (leadingExponent a lam rho u) * (1+(10+quadraticCorrection a lam rho u)/k)| ≤
            C/(k : ℝ)^2 * Real.exp (-(lam*u 0+rho*u 1)/2) := by
  obtain ⟨C, hC, hp⟩ := pointwise a
  refine ⟨C, hC, ?_⟩
  intro k lam rho hk hl hlK hr hrK
  dsimp only
  let K : ℝ := k
  let S := simplexCoords 5
  let F : (Fin 4 → ℝ) → ℝ := fun u => cutoffNormalization k * (affineRate a k lam rho u)^k
  let E : (Fin 4 → ℝ) → ℝ := fun u => exp (leadingExponent a lam rho u)
  let T : (Fin 4 → ℝ) → ℝ := fun u => E u * (10+quadraticCorrection a lam rho u)
  let G : (Fin 4 → ℝ) → ℝ := fun u => E u + T u/K
  let W : (Fin 4 → ℝ) → ℝ := fun u => exp (-(lam*u 0+rho*u 1)/2)
  have hcompact : IsCompact S := simplexCoords_isCompact 5
  have hc0 (u : Fin 4 → ℝ) : exponentialCoordinates u 0 = u 2 := rfl
  have hc1 (u : Fin 4 → ℝ) : exponentialCoordinates u 1 = u 3 := rfl
  have hc2 (u : Fin 4 → ℝ) : exponentialCoordinates u 2 = 1-(u 0+u 1+u 2+u 3) := rfl
  have hcb : Continuous (affineRate a k lam rho) := by
    unfold affineRate
    simp only [Fin.sum_univ_three, hc0, hc1, hc2]
    fun_prop
  have hca : Continuous (leadingExponent a lam rho) := by
    unfold leadingExponent
    simp only [Fin.sum_univ_three, hc0, hc1, hc2]
    fun_prop
  have hcq : Continuous (quadraticCorrection a lam rho) := by
    unfold quadraticCorrection
    apply Continuous.div_const _ _
    apply Continuous.sub _ (hca.pow 2)
    simp only [Fin.sum_univ_three, hc0, hc1, hc2]
    fun_prop
  have hcF : Continuous F := (hcb.pow k).const_mul _
  have hcE : Continuous E := continuous_exp.comp hca
  have hcT : Continuous T := hcE.mul (continuous_const.add hcq)
  have hcW : Continuous W := by unfold W; fun_prop
  have hF := hcF.continuousOn.integrableOn_compact (μ := volume) hcompact
  have hE := hcE.continuousOn.integrableOn_compact (μ := volume) hcompact
  have hT := hcT.continuousOn.integrableOn_compact (μ := volume) hcompact
  have hG : IntegrableOn G S := hE.add (hT.div_const _)
  have hW := hcW.continuousOn.integrableOn_compact (μ := volume) hcompact
  have hcomp (u : Fin 4 → ℝ) :
      G u = exp (leadingExponent a lam rho u) * (1+(10+quadraticCorrection a lam rho u)/k) := by
    dsimp [G, E, T, K]
    ring
  have hmajor (u : Fin 4 → ℝ) (hu : u ∈ S) :
      |F u - G u| ≤ C/K^2 * W u := by
    rw [hcomp]
    exact hp k lam rho u hk hl hlK hr hrK hu
  have hIntegral : (∫ u in S, |F u - G u|) ≤ C/K^2 * (∫ u in S, W u) := by
    calc
      _ ≤ ∫ u in S, C/K^2 * W u :=
        setIntegral_mono_on (hF.sub hG).abs (hW.const_mul _) hcompact.measurableSet hmajor
      _ = C/K^2 * (∫ u in S, W u) := integral_const_mul _ _
  have hDamping : C/K^2 * (∫ u in S, W u) ≤ 16*C/(K^2*(1+lam)*(1+rho)) := by
    calc
      _ ≤ C/K^2 * (16/((1+lam)*(1+rho))) :=
        mul_le_mul_of_nonneg_left (damping_product lam rho hl hr) (by positivity)
      _ = _ := by rw [div_mul_div_comm, mul_comm C 16, mul_assoc (K^2) (1+lam) (1+rho)]
  refine ⟨?_, ?_, hDamping, ?_⟩
  · change |zeroSpectrumRemainder a k lam rho/K^4 - (∫ u in S, E u) - (∫ u in S, T u)/K| ≤ _
    rw [identity a k lam rho hk hlK hrK]
    change |(∫ u in S, F u) - (∫ u in S, E u) - (∫ u in S, T u)/K| ≤ _
    rw [sub_sub, ← integral_div, ← integral_add hE (hT.div_const K)]
    change |(∫ u in S, F u) - (∫ u in S, G u)| ≤ _
    rw [← integral_sub hF hG]
    simpa only [Real.norm_eq_abs, F, hcomp] using
      (norm_integral_le_integral_norm (μ := volume.restrict S) (fun u => F u-G u))
  · simpa only [F, hcomp] using hIntegral
  · intro u hu
    simpa only [F, hcomp] using hmajor u hu


end D5.S3.Analytic.ShiftedXiPoisson.NymanTwoScaleSignedLatticeCorrection
