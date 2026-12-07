/- GID: D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The actual shifted xi Poisson energy and its uniform limit at general height. -/

import D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient

/-! The exact energy and uniform first-order limit at general observation height. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 400000

namespace D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy

noncomputable section
open Complex Filter Set Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
open D5.S3.Analytic.ShiftedXiPoisson.ActualXiInteriorCoefficient
open D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy
open D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
open D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder
open D5.S3.Zeros.Resolvent.XiSquareExteriorRemainder
open D5.S3.Zeros.Resolvent.XiNormalizedResolvent
open D5.S3.Zeros.Resolvent.ActualXiFoldedSpectrum
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open D5.S3.Zeros.ActualZeroGeometry D5.S3.Zeros.CompletedZeta
open D5.S3.Weil.ZetaBridge.ConvolutionSquareCriticalLine
open D5.S3.Weil.Scattering.FiniteScatteringCascade

private def heightFactor (ε y t γ : ℝ) : ℝ :=
  ((t - γ) ^ 2 + (y - ε) ^ 2) / ((t - γ) ^ 2 + (y + ε) ^ 2)

private theorem heightFactor_nonneg (ε y t γ : ℝ) : 0 ≤ heightFactor ε y t γ := by
  unfold heightFactor
  positivity

private theorem heightFactor_le_one (ε y t γ : ℝ)
    (he : 0 ≤ ε) (hy : 0 ≤ y) (hscale : 0 < y + ε) :
    heightFactor ε y t γ ≤ 1 := by
  have hden : 0 < (t - γ) ^ 2 + (y + ε) ^ 2 := by positivity
  exact (div_le_one hden).mpr (by nlinarith [mul_nonneg hy he])

private theorem height_paired_factor_norm_sq (ε y t γ : ℝ) (hγ : γ ≠ 0) :
    ‖(1 - ((t : ℂ) + y * I - ε * I) ^ 2 * ((γ : ℂ) ^ 2)⁻¹) /
      (1 - ((t : ℂ) + y * I + ε * I) ^ 2 * ((γ : ℂ) ^ 2)⁻¹)‖ ^ 2 =
      heightFactor ε y t γ * heightFactor ε y t (-γ) := by
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hfactor (w : ℂ) :
      1 - w ^ 2 * ((γ : ℂ) ^ 2)⁻¹ =
        ((w - (γ : ℂ)) * (w + (γ : ℂ))) / (-(γ : ℂ) ^ 2) := by
    field_simp
    ring
  have hratio (q : ℝ) :
      ‖(t : ℂ) + y * I - ε * I - (q : ℂ)‖ ^ 2 /
        ‖(t : ℂ) + y * I + ε * I - (q : ℂ)‖ ^ 2 = heightFactor ε y t q := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [heightFactor, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im]
    congr 1 <;> ring
  rw [hfactor, hfactor,
    div_div_div_cancel_right₀ (neg_ne_zero.mpr (pow_ne_zero 2 hγc))]
  simp only [norm_div, norm_mul, div_pow, mul_pow]
  rw [mul_div_mul_comm, hratio γ]
  simpa only [Complex.ofReal_neg, sub_neg_eq_add] using
    congrArg (fun r => heightFactor ε y t γ * r) (hratio (-γ))

private theorem height_quotient_norm_sq_hasProd (ε y t : ℝ)
    (he : 0 ≤ ε) (hy : 0 ≤ y) (hscale : 0 < y + ε) :
    HasProd (fun k : repeatedIndex zetaZeroData =>
      heightFactor ε y t (zetaZeroData.gamma k.1).re)
      (‖B ε ((t : ℂ) + y * I)‖ ^ 2) := by
  let γ (k : repeatedIndex zetaZeroData) := (zetaZeroData.gamma k.1).re
  let f (k : repeatedIndex zetaZeroData) := heightFactor ε y t (γ k)
  let positive (k : repeatedIndex zetaZeroData) := if 0 < γ k then f k else 1
  let negative (k : repeatedIndex zetaZeroData) := if 0 < γ k then 1 else f k
  let reflection : Equiv.Perm (repeatedIndex zetaZeroData) :=
    Equiv.sigmaCongr zetaZeroData.reflection
      (fun n => finCongr (zetaZeroData.multiplicity_reflection n).symm)
  have href (k : repeatedIndex zetaZeroData) : γ (reflection k) = -γ k := by
    change (zetaZeroData.gamma (zetaZeroData.reflection k.1)).re = -γ k
    simp [γ]
  have hpos := multipliable_of_unit_interval (f := positive)
    (fun k => by unfold positive; split <;> simp [f, heightFactor_nonneg])
    (fun k => by unfold positive; split <;> simp [f, heightFactor_le_one _ _ _ _ he hy hscale])
  have hneg := multipliable_of_unit_interval (f := negative)
    (fun k => by unfold negative; split <;> simp [f, heightFactor_nonneg])
    (fun k => by unfold negative; split <;> simp [f, heightFactor_le_one _ _ _ _ he hy hscale])
  have hsigned : HasProd f ((∏' k, positive k) * ∏' k, negative k) :=
    (hpos.hasProd.mul hneg.hasProd).congr_fun (fun k => by
      by_cases hk : 0 < γ k <;> simp [positive, negative, hk])
  have hreindexed := reflection.hasProd_iff.mpr hneg.hasProd
  have hpair := hpos.hasProd.mul hreindexed
  have hcomplex := shifted_quotient_hasProd ε ((t : ℂ) + y * I) (by
    simp [Complex.add_im, Complex.mul_im]
    linarith)
  have hnorm := hcomplex.norm.mul hcomplex.norm
  have hinf : HasProd (fun k => positive k * (negative ∘ reflection) k)
      (‖B ε ((t : ℂ) + y * I)‖ ^ 2) := by
    rw [pow_two]
    convert hnorm using 1
    · ext k
      rw [← pow_two]
      by_cases hk : 0 < γ k
      · have hnegk : ¬ 0 < γ (reflection k) := by rw [href]; linarith
        simp only [positive, negative, Function.comp_apply, ite_eq_left hk, ite_eq_right hnegk]
        have hg := (gamma_im_eq_zero_iff_zero_on_critical_line zetaZeroData k.1).mpr
          (rh_iff_nontrivial_zeros_on_line.mp riemannHypothesis _ (zetaZeroData_isNontrivial k.1))
        have hc : zetaZeroData.gamma k.1 = (γ k : ℂ) := by
          apply Complex.ext <;> simp [γ, hg]
        unfold squareReciprocal
        rw [ite_eq_left hk, hc, height_paired_factor_norm_sq ε y t (γ k) (ne_of_gt hk)]
        simp only [f, href]
      · have hg : γ k ≠ 0 := gamma_real_nonzero zetaZeroData k.1
        have hposk : 0 < γ (reflection k) := by
          rw [href]
          exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hk) hg)
        simp [positive, negative, Function.comp_apply, squareReciprocal, γ, hk, hposk]
  have heq := hpair.unique hinf
  rwa [heq] at hsigned



private theorem height_energy_positive (ε y : ℝ) (he : 0 ≤ ε) (hy : 0 ≤ y)
    (hs : 0 < y + ε) (a : NNReal) (ha : 0 < a) :
    (∫ t : ℝ, ‖1 - shiftedXiScattering (ε : ℂ) ((t : ℂ) + y * I)‖ ^ 2
      ∂cauchyMeasure 0 a) =
      2 * (1 - (shiftedXiScattering (ε : ℂ) (I * (a : ℝ) + y * I)).re) -
        (∫ t : ℝ, (1 - ∏' k : repeatedIndex zetaZeroData,
          ((t - (zetaZeroData.gamma k.1).re) ^ 2 + (y - ε) ^ 2) /
            ((t - (zetaZeroData.gamma k.1).re) ^ 2 + (y + ε) ^ 2)) ∂cauchyMeasure 0 a) := by
  have him (z : ℂ) : (z + y * I).im = z.im + y := by
    simp [Complex.add_im, Complex.mul_im]
  let F (z : ℂ) := B ε (z + y * I)
  have hdomain (z : ℂ) (hz : 0 ≤ z.im) : -ε < (z + y * I).im := by
    rw [him]
    linarith
  have hdiff : DifferentiableOn ℂ F {z : ℂ | 0 ≤ z.im} :=
    (B_diff ε).comp (by fun_prop) hdomain
  have hbound (z : ℂ) (hz : 0 ≤ z.im) : ‖F z‖ ≤ 1 := by
    rcases lt_or_eq_of_le he with hpos | hzero
    · exact B_bound ε hpos _ (by rw [him]; positivity)
    · have hn := denominator_ne_zero ε (z + y * I) (hdomain z hz)
      have hF : F z = 1 := by
        dsimp [F, B]
        subst ε
        simp only [ofReal_zero, zero_mul, add_zero, sub_zero] at hn ⊢
        exact div_self hn
      simp [hF]
  have h := cauchy_poisson_energy a ha (f := F)
    (hdiff.mono (fun z hz => (show 0 < z.im from hz).le)) hdiff.continuousOn hbound
  have hp (t : ℝ) : ‖F (t : ℂ)‖ ^ 2 = ∏' k : repeatedIndex zetaZeroData,
      heightFactor ε y t (zetaZeroData.gamma k.1).re :=
    (height_quotient_norm_sq_hasProd ε y t he hy hs).tprod_eq.symm
  simp only [hp] at h
  simpa only [F, B_eq_scattering, heightFactor] using h

/-- At every admissible observation height, the Poisson energy subtracts
the deficit of the product over all signed zeros with analytic multiplicity. -/
theorem shifted_xi_height_energy (ε y : ℝ) (he : 0 ≤ ε) (hy : 0 ≤ y)
    (hs : 0 < y + ε) (a : NNReal) :
    (∫ t : ℝ, ‖1 - shiftedXiScattering (ε : ℂ) ((t : ℂ) + y * I)‖ ^ 2
      ∂cauchyMeasure 0 a) =
      2 * (1 - (shiftedXiScattering (ε : ℂ) (I * (a : ℝ) + y * I)).re) -
        (∫ t : ℝ, (1 - ∏' k : repeatedIndex zetaZeroData,
          ((t - (zetaZeroData.gamma k.1).re) ^ 2 + (y - ε) ^ 2) /
            ((t - (zetaZeroData.gamma k.1).re) ^ 2 + (y + ε) ^ 2)) ∂cauchyMeasure 0 a) := by
  rcases eq_or_lt_of_le (show 0 ≤ a from zero_le) with ha | ha
  · subst a
    have hp := (height_quotient_norm_sq_hasProd ε y 0 he hy hs).tprod_eq
    have hprod :
        (∏' k : repeatedIndex zetaZeroData,
          ((0 - (zetaZeroData.gamma k.1).re) ^ 2 + (y - ε) ^ 2) /
            ((0 - (zetaZeroData.gamma k.1).re) ^ 2 + (y + ε) ^ 2)) =
          ‖shiftedXiScattering (ε : ℂ) (y * I)‖ ^ 2 := by
      simpa only [heightFactor, ofReal_zero, zero_add, ← B_eq_scattering] using hp
    rw [cauchyMeasure_zero_scale, integral_dirac, integral_dirac]
    simp only [NNReal.coe_zero, ofReal_zero, zero_add, mul_zero, hprod, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  · exact height_energy_positive ε y he hy hs a ha

private theorem uniformDifference {f : ℂ → ℂ} {s d : ℂ} (hd : HasDerivAt f d s) :
    TendstoUniformlyOn
      (fun h c : ℝ => (h : ℂ)⁻¹ * (f (s + (h : ℂ)) - f (s + (c : ℂ) * (h : ℂ))))
      (fun c : ℝ => (1 - (c : ℂ)) * d)
      (𝓝[>] (0 : ℝ)) (Icc (-1 : ℝ) 1) := by
  let R (z : ℂ) := f (s + z) - f s - z * d
  have hl : R =o[𝓝 (0 : ℂ)] fun z : ℂ => z := by
    simpa only [R, smul_eq_mul] using hasDerivAt_iff_isLittleO_nhds_zero.mp hd
  refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp (hl.bound (show 0 < η / 4 by positivity))
  filter_upwards [(nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      (eventually_lt_nhds hδ), self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hhδ hh
  intro c hc
  have hpos : 0 < h := hh
  have hcabs : |c| ≤ 1 := abs_le.mpr hc
  have hnorm : ‖(h : ℂ)‖ = h := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hnormc : ‖(c : ℂ) * (h : ℂ)‖ ≤ h := by
    rw [norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left hpos.le hcabs
  have hR₁ : ‖R (h : ℂ)‖ ≤ (η / 4) * h := by
    have H := hsmall (y := (h : ℂ)) (by rwa [dist_zero_right, hnorm])
    rwa [hnorm] at H
  have hR₂ : ‖R ((c : ℂ) * (h : ℂ))‖ ≤ (η / 4) * h :=
    (hsmall (y := (c : ℂ) * (h : ℂ))
      (by simpa only [dist_zero_right] using hnormc.trans_lt hhδ)).trans
      (mul_le_mul_of_nonneg_left hnormc (by positivity))
  rw [dist_comm, dist_eq_norm]
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have heq :
      (h : ℂ)⁻¹ * (f (s + (h : ℂ)) - f (s + (c : ℂ) * (h : ℂ))) - (1 - (c : ℂ)) * d =
        (h : ℂ)⁻¹ * (R (h : ℂ) - R ((c : ℂ) * (h : ℂ))) := by
    dsimp [R]
    field_simp
    ring
  rw [heq, norm_mul, norm_inv, hnorm]
  calc
    h⁻¹ * ‖R (h : ℂ) - R ((c : ℂ) * (h : ℂ))‖ ≤ h⁻¹ * ((η / 4) * h + (η / 4) * h) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hR₁ hR₂))
        (inv_nonneg.mpr hpos.le)
    _ = η / 2 := by field_simp; norm_num
    _ < η := by linarith

private theorem uniform_mul_const_limit {A : ℝ → ℝ → ℂ} {L : ℝ → ℂ} {g : ℝ → ℂ}
    {w : ℂ} {S : Set ℝ} {p : Filter ℝ} {M : ℝ}
    (hA : TendstoUniformlyOn A L p S) (hg : Tendsto g p (𝓝 w))
    (hM : ∀ c ∈ S, ‖L c‖ ≤ M) (hM₀ : 0 ≤ M) :
    TendstoUniformlyOn (fun h c => A h c * g h) (fun c => L c * w) p S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
  have hk : 0 < ‖w‖ + 1 := by positivity
  have hm : 0 < M + 1 := by positivity
  have hk' : 0 < η / (2 * (‖w‖ + 1)) := by positivity
  have hm' : 0 < η / (2 * (M + 1)) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA _ hk',
    Metric.tendsto_nhds.mp hg 1 (by norm_num),
    Metric.tendsto_nhds.mp hg _ hm'] with h hA' hbound hg'
  intro c hc
  have hA₁ : ‖A h c - L c‖ < η / (2 * (‖w‖ + 1)) := by
    simpa only [dist_comm, dist_eq_norm] using hA' c hc
  have hbound' : ‖g h‖ ≤ ‖w‖ + 1 := by
    rw [dist_eq_norm] at hbound
    have h := norm_sub_norm_le (g h) w
    linarith
  have hg₁ : ‖g h - w‖ < η / (2 * (M + 1)) := by simpa only [dist_eq_norm] using hg'
  rw [dist_comm, dist_eq_norm, show A h c * g h - L c * w =
    (A h c - L c) * g h + L c * (g h - w) by ring]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul, norm_mul]
  have hb₁ : ‖A h c - L c‖ * ‖g h‖ < η / 2 := by
    refine (mul_le_mul_of_nonneg_left hbound' (norm_nonneg _)).trans_lt ?_
    apply (lt_div_iff₀ (by positivity : 0 < 2 * (‖w‖ + 1))).mp at hA₁
    linarith
  have hb₂ : ‖L c‖ * ‖g h - w‖ < η / 2 := by
    refine (mul_le_mul_of_nonneg_right (show ‖L c‖ ≤ M + 1 by linarith [hM c hc])
      (norm_nonneg _)).trans_lt ?_
    apply (lt_div_iff₀ (by positivity : 0 < 2 * (M + 1))).mp at hg₁
    linarith
  linarith

private theorem uniformQuotient {f : ℂ → ℂ} {s d : ℂ} (hd : HasDerivAt f d s)
    (hn : f s ≠ 0) :
    TendstoUniformlyOn
      (fun h c : ℝ => (h : ℂ)⁻¹ * (1 - f (s + (c : ℂ) * (h : ℂ)) / f (s + (h : ℂ))))
      (fun c : ℝ => (1 - (c : ℂ)) * (d / f s))
      (𝓝[>] (0 : ℝ)) (Icc (-1 : ℝ) 1) := by
  have hf : Tendsto (fun h : ℝ => f (s + (h : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (f s)) := by
    have ht : Tendsto (fun h : ℝ => s + (h : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
      simpa only [ofReal_zero, add_zero] using
        (tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
    exact hd.continuousAt.tendsto.comp ht
  have hinv := hf.inv₀ hn
  have hL (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) : ‖(1 - (c : ℂ)) * d‖ ≤ 2 * ‖d‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_le.mpr hc]
  have h := uniform_mul_const_limit (uniformDifference hd) hinv hL (by positivity)
  have hEq (c : ℝ) : (1 - (c : ℂ)) * d * (f s)⁻¹ =
      (1 - (c : ℂ)) * (d / f s) := by rw [div_eq_mul_inv, mul_assoc]
  simp only [hEq] at h
  refine (Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h η hη,
    hf.eventually_ne hn] with t hmetric ht
  intro c hc
  convert hmetric c hc using 2
  field_simp

private def depth (ratio : ℝ) : ℝ := 4 * ratio * (1 - ratio)

private theorem depth_mem (ratio : ℝ) (hratio : ratio ∈ Icc (0 : ℝ) 1) :
    depth ratio ∈ Icc 0 1 := by
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) hratio.1) (sub_nonneg.mpr hratio.2), ?_⟩
  dsimp [depth]
  nlinarith [sq_nonneg (2 * ratio - 1)]

private theorem grouped_height_product (h ratio t : ℝ) (hh : 0 < h)
    (hratio : ratio ∈ Icc (0 : ℝ) 1) :
    (∏' k : repeatedIndex actualData,
      ((t - (actualData.gamma k.1).re) ^ 2 + (ratio * h - (1 - ratio) * h) ^ 2) /
        ((t - (actualData.gamma k.1).re) ^ 2 + (ratio * h + (1 - ratio) * h) ^ 2)) =
    ∏' n : ℕ, (1 - deficit (actualData.multiplicity n) (depth ratio)
      ((t - (actualData.gamma n).re) / h)) := by
  have he : 0 ≤ (1 - ratio) * h := mul_nonneg (sub_nonneg.mpr hratio.2) hh.le
  have hy : 0 ≤ ratio * h := mul_nonneg hratio.1 hh.le
  have hs : ratio * h + (1 - ratio) * h = h := by ring
  let f (n : ℕ) := ((t - (actualData.gamma n).re) ^ 2 + (ratio * h - (1 - ratio) * h) ^ 2) /
    ((t - (actualData.gamma n).re) ^ 2 + (ratio * h + (1 - ratio) * h) ^ 2)
  have hf (n : ℕ) : f n ≤ 1 := by
    unfold f
    apply (div_le_one (by rw [hs]; positivity)).mpr
    nlinarith only [mul_nonneg hy he]
  calc
    _ = ∏' n : ℕ, f n ^ actualData.multiplicity n :=
      group_fibers actualData.multiplicity f (fun n => by unfold f; positivity) hf
    _ = _ := tprod_congr fun n => by
      rw [deficit, sub_sub_cancel]
      congr 1
      dsimp [f, depth]
      rw [hs]
      have hden : (t - (actualData.gamma n).re) ^ 2 + h ^ 2 ≠ 0 := by positivity
      field_simp [hh.ne', hden]
      ring

private theorem anchor_eq (a h ratio : ℝ) :
    shiftedXiScattering (((1 - ratio) * h : ℝ) : ℂ)
        (I * (a : ℂ) + ((ratio * h : ℝ) : ℂ) * I) =
      xiReading ((1 / 2 : ℂ) + (a : ℂ) + (2 * ratio - 1 : ℝ) * (h : ℂ)) /
        xiReading ((1 / 2 : ℂ) + (a : ℂ) + (h : ℂ)) := by
  unfold shiftedXiScattering
  push_cast
  rw [show I * (I * (a : ℂ) + (ratio : ℂ) * (h : ℂ) * I) =
      -(a : ℂ) - (ratio : ℂ) * (h : ℂ) by
    ring_nf
    simp [Complex.I_sq]
    ring]
  congr 2 <;> ring

private theorem uniform_anchor (a : ℝ≥0) :
    TendstoUniformlyOn
      (fun h ratio : ℝ => (h : ℂ)⁻¹ * (1 -
        shiftedXiScattering (((1 - ratio) * h : ℝ) : ℂ)
          (I * (a : ℝ) + ((ratio * h : ℝ) : ℂ) * I)))
      (fun ratio : ℝ => (1 - ((2 * ratio - 1 : ℝ) : ℂ)) *
        logDeriv xiReading ((1 / 2 : ℂ) + (a : ℝ)))
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  let s : ℂ := (1 / 2 : ℂ) + (a : ℝ)
  have hn : xiReading s ≠ 0 := by
    by_cases ha : a = 0
    · simpa [s, ha] using xi_center_nonzero
    · exact rh_iff_xi_right_half_plane.mp riemannHypothesis s (by
        dsimp [s]
        simp
        exact pos_iff_ne_zero.mpr ha)
  have H := (uniformQuotient (xi_reading_differentiable s).hasDerivAt hn).comp
    (fun ratio : ℝ => 2 * ratio - 1)
  have hsub : Icc (0 : ℝ) 1 ⊆ (fun ratio : ℝ => 2 * ratio - 1) ⁻¹' Icc (-1 : ℝ) 1 := by
    intro ratio hratio
    exact ⟨by linarith [hratio.1], by linarith [hratio.2]⟩
  simpa only [Function.comp_def, anchor_eq, s, logDeriv, Pi.div_apply] using H.mono hsub

private theorem uniform_anchor_re (a : ℝ≥0) :
    TendstoUniformlyOn
      (fun h ratio : ℝ => h⁻¹ * (2 * (1 -
        (shiftedXiScattering (((1 - ratio) * h : ℝ) : ℂ)
          (I * (a : ℝ) + ((ratio * h : ℝ) : ℂ) * I)).re)))
      (fun ratio : ℝ => 4 * (1 - ratio) * (logDeriv xiReading ((1 / 2 : ℂ) + (a : ℝ))).re)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  have hre : UniformContinuous (fun z : ℂ => 2 * z.re) := by
    exact (uniformContinuous_const_smul (2 : ℝ)).comp Complex.uniformContinuous_re
  convert hre.comp_tendstoUniformlyOn (uniform_anchor a) using 1
  · funext h ratio
    simp only [Function.comp_apply, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re]
    ring
  · funext ratio
    simp only [Function.comp_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul]
    ring

private def scaledEnergy (a : ℝ≥0) (h ratio : ℝ) : ℝ :=
  h⁻¹ * (∫ t : ℝ, ‖1 - shiftedXiScattering (((1 - ratio) * h : ℝ) : ℂ)
    ((t : ℂ) + ((ratio * h : ℝ) : ℂ) * I)‖ ^ 2 ∂cauchyMeasure 0 a)

private theorem uniform_dirac :
    TendstoUniformlyOn (scaledEnergy 0) (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) := by
  have H := uniform_anchor 0
  simp only [NNReal.coe_zero, Complex.ofReal_zero, add_zero, center_logDeriv_zero,
    mul_zero, zero_add] at H
  refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp H 1 zero_lt_one,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (eventually_lt_nhds hη)] with h hbound hh hsmall
  intro ratio hratio
  change 0 < h at hh
  let q := 1 - shiftedXiScattering (((1 - ratio) * h : ℝ) : ℂ)
    (((ratio * h : ℝ) : ℂ) * I)
  have hb : ‖(h : ℂ)⁻¹ * q‖ < 1 := by
    simpa [q, dist_comm, dist_eq_norm] using hbound ratio hratio
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at hb
  have hq : ‖q‖ ≤ h := by
    rw [inv_mul_eq_div, div_lt_iff₀ hh, one_mul] at hb
    exact hb.le
  have heval : scaledEnergy 0 h ratio = h⁻¹ * ‖q‖ ^ 2 := by
    simp only [scaledEnergy, cauchyMeasure_zero_scale, integral_dirac, ofReal_zero, zero_add, q]
  rw [heval, dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc
    _ ≤ h⁻¹ * h ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2) (inv_nonneg.mpr hh.le)
    _ = h := by field_simp
    _ < η := hsmall

private theorem uniform_positive (a : ℝ≥0) (ha : 0 < a) :
    TendstoUniformlyOn (scaledEnergy a)
      (fun ratio : ℝ => 4 * Real.pi * (1 - ratio) *
        (∑' n : ℕ, (actualData.multiplicity n : ℝ) * cauchyPDFReal 0 a (actualData.gamma n).re) -
        ∑' n : ℕ, cauchyPDFReal 0 a (actualData.gamma n).re *
          ∫ u : ℝ, deficit (actualData.multiplicity n) (depth ratio) u)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  have H := (poisson_deficit_first_order ha _ actual_ordin_injective
    actualData.multiplicity (actual_weight_summable a)).comp depth
  have H' := H.mono (show Icc (0 : ℝ) 1 ⊆ depth ⁻¹' Icc 0 1 from fun r hr => depth_mem r hr)
  have hlog := (anchor_hasSum a ha).tsum_eq
  rw [tsum_mul_left] at hlog
  refine ((uniform_anchor_re a).sub H').congr_right (fun r _ => ?_) |>.congr ?_
  · simp only [Pi.sub_apply, Function.comp_apply, ← hlog]
    ring
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
    intro r hr
    change 0 < h at hh
    have he := mul_nonneg (sub_nonneg.mpr hr.2) hh.le
    have hy := mul_nonneg hr.1 hh.le
    have hs : 0 < r * h + (1 - r) * h := by linarith
    dsimp only [scaledEnergy, Pi.sub_apply, Function.comp_apply]
    rw [shifted_xi_height_energy _ _ he hy hs a]
    simp only [show zetaZeroData = actualData from rfl, grouped_height_product h r _ hh hr]
    ring

/-- The first-order Poisson energy of the actual shifted xi quotient converges uniformly
over the ratio of observation height to total height, at each nonnegative Cauchy scale. -/
theorem shifted_xi_height_energy_first_order (a : ℝ≥0) :
    TendstoUniformlyOn
      (fun h ratio : ℝ => h⁻¹ * (∫ t : ℝ, ‖1 - shiftedXiScattering (((1 - ratio) * h : ℝ) : ℂ)
        ((t : ℂ) + ((ratio * h : ℝ) : ℂ) * I)‖ ^ 2 ∂cauchyMeasure 0 a))
      (fun ratio : ℝ => 4 * Real.pi * (1 - ratio) *
        (∑' n : ℕ, (actualData.multiplicity n : ℝ) * cauchyPDFReal 0 a (actualData.gamma n).re) -
        ∑' n : ℕ, cauchyPDFReal 0 a (actualData.gamma n).re *
          ∫ u : ℝ, deficit (actualData.multiplicity n) (4 * ratio * (1 - ratio)) u)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  by_cases ha : a = 0
  · subst a
    exact uniform_dirac.congr_right (fun ratio _ => by simp [cauchyPDFReal_scale_zero])
  · exact uniform_positive a (pos_iff_ne_zero.mpr ha)

#print axioms shifted_xi_height_energy
#print axioms shifted_xi_height_energy_first_order

end

end D5.S3.Analytic.ShiftedXiPoisson.ActualXiHeightEnergy
