/-
Splice inside SignedPrimePrimitiveCriterion after normalizedPrimitive_kernel,
with the splice from PrimitiveLaplaceBoundary already in scope. Add
D5.S3.Analytic.Laplace.TwoHarmonicBoundaryBudget to the owning file's imports.

The preceding boundary draft supplies IntegrableOn of the complete kernel on
Ioi (log 2) for Re s > β, together with its scaled limits on the real and
nonreal rays. The proofs below use those two parts of its statement. Ray
restriction, finite-prefix decay, the prime-power and anchor error, and the
withDensity integrability and integrals all have separate proofs here.
-/

open ProbabilityTheory

private def primitiveGapArgument (w δ : ℝ) : ℂ :=
  (δ : ℂ) + (w : ℂ) * Complex.I

private lemma primitiveGapArgument_re (w δ : ℝ) : (primitiveGapArgument w δ).re = δ := by
  simp [primitiveGapArgument, Complex.add_re, Complex.mul_re]

private lemma primitiveGap_cast_tendsto :
    Tendsto (fun δ : ℝ => (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have h := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
  simpa only [Complex.ofReal_zero] using h.tendsto.mono_left nhdsWithin_le_nhds

private lemma primitiveGap_kernel_norm_le {S : Set ℝ} {g : ℝ → ℝ} {w δ : ℝ}
    (hS : ∀ t ∈ S, 0 ≤ t) (hδ : 0 ≤ δ) (hSm : MeasurableSet S) :
    ∀ᵐ t ∂(volume.restrict S),
      ‖EulerPoleObstruction.kernel g (primitiveGapArgument w δ) t‖ ≤ ‖g t‖ := by
  filter_upwards [ae_restrict_mem hSm] with t ht
  rw [kernel_norm, primitiveGapArgument_re]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (hS t ht)))

/-- One bound for both the omitted prefix and the normalized arithmetic error. -/
private lemma primitiveGap_scaled_error {S : Set ℝ} {g : ℝ → ℝ}
    (hS : ∀ t ∈ S, 0 ≤ t) (hSm : MeasurableSet S) (hg : IntegrableOn g S) (w : ℝ) :
    (∀ δ : ℝ, 0 < δ →
      IntegrableOn (EulerPoleObstruction.kernel g (primitiveGapArgument w δ)) S) ∧
    Tendsto (fun δ : ℝ => (δ : ℂ) *
      (∫ t in S, EulerPoleObstruction.kernel g (primitiveGapArgument w δ) t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  constructor
  · intro δ hδ
    apply hg.norm.mono' _ (primitiveGap_kernel_norm_le hS hδ.le hSm)
    exact (show Continuous (fun t : ℝ =>
      Complex.exp (-(primitiveGapArgument w δ) * (t : ℂ))) by fun_prop).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let M := ∫ t in S, ‖g t‖
    have hmajor : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        ‖(δ : ℂ) * (∫ t in S, EulerPoleObstruction.kernel g (primitiveGapArgument w δ) t)‖
          ≤ δ * M := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_le_of_norm_le hg.norm (primitiveGap_kernel_norm_le hS hδ.le hSm)) hδ.le
    have hzero : Tendsto (fun δ : ℝ => δ * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using hδ.mul (tendsto_const_nhds (x := M))
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hmajor hzero

private lemma primitiveGap_affine_integrable {q D B R : ℝ}
    (hq : 0 < q) (hD : 0 ≤ D) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ => Real.exp (-q * t) * (D * t + B)) (Ioi R) := by
  let a := q / 2
  have ha : 0 < a := by dsimp [a]; positivity
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) R).const_mul (D / a + B)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 := hR.trans ht.le
  have htExp : t ≤ Real.exp (a * t) / a := by
    apply (le_div_iff₀ ha).mpr
    linarith [Real.add_one_le_exp (a * t)]
  have h1 : 1 ≤ Real.exp (a * t) := Real.one_le_exp (mul_nonneg ha.le ht0)
  have hpos : 0 ≤ Real.exp (-q * t) * (D * t + B) := by positivity
  rw [Real.norm_of_nonneg hpos]
  calc
    _ ≤ Real.exp (-q * t) * (D * (Real.exp (a * t) / a) + B * Real.exp (a * t)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left htExp hD)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hB)
    _ = (D / a + B) * (Real.exp (-q * t) * Real.exp (a * t)) := by ring
    _ = (D / a + B) * Real.exp (-a * t) := by
      rw [← Real.exp_add, show -q * t + a * t = -a * t by dsimp [a]; ring]

private lemma primitiveGap_scaled_constant (R c w : ℝ) :
    Tendsto (fun δ : ℝ => (δ : ℂ) *
      (∫ t in Ioi R, EulerPoleObstruction.kernel (fun _ => c) (primitiveGapArgument w δ) t))
      (𝓝[>] (0 : ℝ)) (𝓝 (if w = 0 then (c : ℂ) else 0)) := by
  have hformula :
      (fun δ : ℝ => (δ : ℂ) *
        (∫ t in Ioi R, EulerPoleObstruction.kernel (fun _ => c) (primitiveGapArgument w δ) t))
        =ᶠ[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ => (δ : ℂ) * (Complex.exp (-(primitiveGapArgument w δ) * (R : ℂ)) /
        primitiveGapArgument w δ) * (c : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    let z := primitiveGapArgument w δ
    have hre : (-z).re < 0 := by
      rw [z, Complex.neg_re, primitiveGapArgument_re]
      exact neg_lt_zero.mpr hδ
    change (δ : ℂ) * (∫ t in Ioi R, Complex.exp (-z * (t : ℂ)) * (c : ℂ)) = _
    rw [integral_mul_const, integral_exp_mul_complex_Ioi hre, neg_div_neg_eq, ← mul_assoc]
  have hz : Tendsto (primitiveGapArgument w) (𝓝[>] (0 : ℝ))
      (𝓝 ((w : ℂ) * Complex.I)) := by
    simpa only [primitiveGapArgument, zero_add] using
      primitiveGap_cast_tendsto.add (tendsto_const_nhds (x := (w : ℂ) * Complex.I))
  have he := (hz.neg.mul (tendsto_const_nhds (x := (R : ℂ)))).cexp
  by_cases hw : w = 0
  · subst w
    simp only [if_pos rfl]
    have hlim : Tendsto (fun δ : ℝ => Complex.exp (-(primitiveGapArgument 0 δ) * (R : ℂ)) *
        (c : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (c : ℂ)) := by
      simpa only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] using
        he.mul (tendsto_const_nhds (x := (c : ℂ)))
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin, hformula] with δ (hδ : 0 < δ) hδformula
    rw [hδformula]
    simp only [primitiveGapArgument, Complex.ofReal_zero, zero_mul, add_zero]
    have hne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    rw [div_eq_mul_inv, mul_left_comm (δ : ℂ), mul_inv_cancel₀ hne, mul_one]
  · rw [if_neg hw]
    have hwI : (w : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero
    have hlim := (primitiveGap_cast_tendsto.mul (he.div hz hwI)).mul
      (tendsto_const_nhds (x := (c : ℂ)))
    simpa only [zero_mul] using hlim.congr' hformula.symm

private def signedPrimitive5040 (t : ℝ) : ℝ :=
  ∫ x in (5040 : ℝ)..Real.exp t, primeTail x / Real.sqrt x

private lemma signedPrimitive5040_continuousOn {R : ℝ}
    (hR : Real.log 5040 ≤ R) (hcut : cutoff ≤ R) :
    ContinuousOn signedPrimitive5040 (Ioi R) := by
  let K : ℝ := ∫ x in 2..(5040 : ℝ), primeTail x / Real.sqrt x
  have heq (t : ℝ) (ht : t ∈ Ioi R) :
      (∫ u in cutoff..t, primeLogDensity u) - K = signedPrimitive5040 t := by
    rw [← signedPrimePrimitive_log (hcut.trans ht.le),
      signedPrimePrimitive_eq_from_5040 (hR.trans ht.le)]
    change K + signedPrimitive5040 t - K = _
    ring
  have hc : ContinuousOn (fun t => (∫ u in cutoff..t, primeLogDensity u) - K) (Ioi R) := by
    intro t ht
    have hct : cutoff < t := hcut.trans_lt ht
    have hle : cutoff ≤ t + 1 := by linarith
    have hi : IntervalIntegrable primeLogDensity volume cutoff (t + 1) :=
      (primeLogDensity_continuousOn.mono (fun _ hu =>
        (uIcc_of_le hle ▸ hu).1)).intervalIntegrable
    have hcont := intervalIntegral.continuousOn_primitive_interval' (a := cutoff) hi left_mem_uIcc
    rw [uIcc_of_le hle] at hcont
    exact (((hcont t ⟨hct.le, by linarith⟩).continuousAt
      (Icc_mem_nhds hct (by linarith : t < t + 1))).sub continuousAt_const).continuousWithinAt
  exact hc.congr (fun t ht => (heq t ht).symm)

private theorem primitiveGap_budget {β γ ε c : ℝ} {A : ℝ → ℂ}
    (hβ : 1 / 2 < β) (hγ : γ ≠ 0) (hε : ‖ε‖ = 1) (hA0 : A 0 = 0)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ‖signedPrimitive5040 t‖ ≤ C * Real.exp ((β - 1 / 2) * t))
    (hupper : ∀ᶠ t : ℝ in atTop,
      ε * (Real.exp (-(β - 1 / 2) * t) * signedPrimitive5040 t) ≤ c)
    (hfull : ∀ (w δ : ℝ), 0 < δ → IntegrableOn
      (EulerPoleObstruction.kernel (normalizedPrimitive β) (primitiveGapArgument w δ))
      (Ioi cutoff))
    (hlimits : ∀ w : ℝ, Tendsto (fun δ : ℝ => (δ : ℂ) *
      (∫ t in Ioi cutoff, EulerPoleObstruction.kernel
        (normalizedPrimitive β) (primitiveGapArgument w δ) t))
      (𝓝[>] (0 : ℝ)) (𝓝 (A w))) :
    (Real.sqrt (‖A (2 * γ)‖ ^ 2 + 8 * ‖A γ‖ ^ 2) - ‖A (2 * γ)‖) / 2 ≤ c := by
  obtain ⟨C, _, hbound⟩ := hbound
  obtain ⟨D, hD, hpower⟩ := primitive_prime_power_bound
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (((hupper.and hbound).and (eventually_ge_atTop (Real.log 5040))).and
      (eventually_ge_atTop cutoff))
  have hanchor : Real.log 5040 ≤ R := (hR R le_rfl).1.2
  have hcut : cutoff ≤ R := (hR R le_rfl).2
  have hR0 : 0 ≤ R := cutoff_nonneg.trans hcut
  let q : ℝ := β - 1 / 2
  let K : ℝ := ∫ x in 2..(5040 : ℝ), primeTail x / Real.sqrt x
  let f (t : ℝ) := Real.exp (-q * t) * signedPrimitive5040 t
  let gap (t : ℝ) := c - ε * f t
  let error (t : ℝ) := f t + normalizedPrimitive β t
  let μ : Measure ℝ := (volume.restrict (Ioi R)).withDensity (fun t => ENNReal.ofReal (gap t))
  have hp : Continuous (normalizedPrimitive β) :=
    (show Continuous (fun t : ℝ => Real.exp (-q * t)) by fun_prop).mul
      completePrimitive_continuous
  have hf : ContinuousOn f (Ioi R) :=
    (show Continuous (fun t : ℝ => Real.exp (-q * t)) by fun_prop).continuousOn.mul
      (signedPrimitive5040_continuousOn hanchor hcut)
  have hgap : ContinuousOn gap (Ioi R) :=
    continuousOn_const.sub (continuousOn_const.mul hf)
  have hεC : ‖(ε : ℂ)‖ = 1 := by rwa [Complex.norm_real]
  have hnonneg : ∀ᵐ t ∂(volume.restrict (Ioi R)), 0 ≤ gap t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sub_nonneg.mpr (hR t ht.le).1.1.1
  have hgapBound : ∀ᵐ t ∂(volume.restrict (Ioi R)), ‖gap t‖ ≤ ‖c‖ + C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnorm : ‖f t‖ ≤ C := by
      rw [f, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc
        _ ≤ Real.exp (-q * t) * (C * Real.exp (q * t)) :=
          mul_le_mul_of_nonneg_left (hR t ht.le).1.1.2 (Real.exp_nonneg _)
        _ = C := by
          rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    change ‖c - ε * f t‖ ≤ ‖c‖ + C
    calc
      _ ≤ ‖c‖ + ‖ε * f t‖ := norm_sub_le _ _
      _ ≤ ‖c‖ + C := by rw [norm_mul, hε, one_mul]; exact add_le_add_left hnorm _
  have hmeas : AEMeasurable (fun t => ENNReal.ofReal (gap t)) (volume.restrict (Ioi R)) :=
    (hgap.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal
  have hfinite : ∀ᵐ t ∂(volume.restrict (Ioi R)), ENNReal.ofReal (gap t) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hmoment (δ : ℝ) (hδ : 0 < δ) :
      Integrable (fun t : ℝ => Real.exp (-δ * t)) μ := by
    apply (integrable_withDensity_iff_integrable_smul₀' hmeas hfinite).2
    have hi : IntegrableOn (fun t : ℝ => gap t * Real.exp (-δ * t)) (Ioi R) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) R).const_mul (‖c‖ + C)).mono'
        ((hgap.mul (show Continuous (fun t : ℝ => Real.exp (-δ * t)) by fun_prop).continuousOn)
          .aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [hgapBound] with t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_right ht (Real.exp_nonneg _)
    apply hi.congr
    filter_upwards [hnonneg] with t ht
    simp [ENNReal.toReal_ofReal ht, smul_eq_mul]
  have herror : IntegrableOn error (Ioi R) := by
    refine (primitiveGap_affine_integrable (sub_pos.mpr hβ) hD (norm_nonneg K) hR0).mono'
      ((hf.add hp.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpow := hpower t (hcut.trans ht.le)
    rw [signedPrimePrimitive_eq_from_5040 (hanchor.trans ht.le)] at hpow
    change ‖completePrimitive t + (K + signedPrimitive5040 t)‖ ≤ D * t at hpow
    have herr : ‖signedPrimitive5040 t + completePrimitive t‖ ≤ D * t + ‖K‖ := by
      rw [show signedPrimitive5040 t + completePrimitive t =
        (completePrimitive t + (K + signedPrimitive5040 t)) - K by ring]
      exact (norm_sub_le _ _).trans (add_le_add_right hpow _)
    change ‖Real.exp (-q * t) * signedPrimitive5040 t +
      Real.exp (-q * t) * completePrimitive t‖ ≤ Real.exp (-q * t) * (D * t + ‖K‖)
    rw [← mul_add, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left herr (Real.exp_nonneg _)
  have hprefix : IntegrableOn (normalizedPrimitive β) (Ioc cutoff R) :=
    hp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hgapLimit (w : ℝ) :
      Tendsto (fun δ : ℝ => (δ : ℂ) * complexMGF id μ (-(primitiveGapArgument w δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((if w = 0 then (c : ℂ) else 0) + (ε : ℂ) * A w)) := by
    obtain ⟨hE, hElim⟩ := primitiveGap_scaled_error
      (fun _ ht => hR0.trans ht.le) measurableSet_Ioi herror w
    obtain ⟨hH, hHlim⟩ := primitiveGap_scaled_error
      (fun _ ht => cutoff_nonneg.trans ht.1.le) measurableSet_Ioc hprefix w
    have hscaled := (tendsto_const_nhds (x := (ε : ℂ))).mul
      (((hlimits w).sub hHlim).sub hElim)
    simp only [sub_zero] at hscaled
    apply ((primitiveGap_scaled_constant R c w).add hscaled).congr'
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    let z := primitiveGapArgument w δ
    let ker (g : ℝ → ℝ) := EulerPoleObstruction.kernel g z
    have hc : IntegrableOn (ker (fun _ => c)) (Ioi R) := by
      have hre : (-z).re < 0 := by
        change (-(primitiveGapArgument w δ)).re < 0
        rw [Complex.neg_re, primitiveGapArgument_re]
        exact neg_lt_zero.mpr hδ
      exact (integrableOn_exp_mul_complex_Ioi hre R).mul_const (c : ℂ)
    have htail := (hfull w δ hδ).mono_set (Ioi_subset_Ioi hcut)
    have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hH δ hδ) htail
    rw [Ioc_union_Ioi_eq_Ioi hcut] at hsplit
    have hmatch : complexMGF id μ (-z) =
        (∫ t in Ioi R, ker (fun _ => c) t) +
          (ε : ℂ) * ((∫ t in Ioi R, ker (normalizedPrimitive β) t) -
            (∫ t in Ioi R, ker error t)) := by
      rw [complexMGF, μ, integral_withDensity_eq_integral_toReal_smul₀ hmeas hfinite]
      rw [← integral_sub htail (hE δ hδ), ← integral_const_mul,
        ← integral_add hc ((htail.sub (hE δ hδ)).const_mul (ε : ℂ))]
      apply integral_congr_ae
      filter_upwards [hnonneg] with t ht
      simp only [ENNReal.toReal_ofReal ht, id_eq, Complex.real_smul, ker,
        EulerPoleObstruction.kernel, gap, error, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_add, Pi.add_apply, Pi.sub_apply]
      ring
    change (δ : ℂ) * (∫ t in Ioi R, ker (fun _ => c) t) + (ε : ℂ) *
      (((δ : ℂ) * (∫ t in Ioi cutoff, ker (normalizedPrimitive β) t) -
        (δ : ℂ) * (∫ t in Ioc cutoff R, ker (normalizedPrimitive β) t)) -
        (δ : ℂ) * (∫ t in Ioi R, ker error t)) = (δ : ℂ) * complexMGF id μ (-z)
    rw [hmatch, hsplit]
    ring
  have h₂γ : 2 * γ ≠ 0 := mul_ne_zero (by norm_num) hγ
  have h0 := hgapLimit 0
  simp only [primitiveGapArgument, Complex.ofReal_zero, zero_mul, add_zero, hA0, if_pos rfl] at h0
  have h1 := hgapLimit γ
  have h2 := hgapLimit (2 * γ)
  simp only [if_neg hγ, zero_add, primitiveGapArgument] at h1
  simp only [if_neg h₂γ, zero_add, primitiveGapArgument] at h2
  have hbudget := TwoHarmonicBoundaryBudget.two_harmonic_boundary_budget
    (γ := γ) hmoment h0 h1 h2
  simpa only [norm_mul, hεC, one_mul, Complex.ofReal_re] using hbudget

open scoped Classical in
/-- For every threshold below the two-harmonic bound, the normalized signed
5040 primitive crosses that threshold in both directions arbitrarily late. -/
theorem signedPrimePrimitive_two_harmonic_spikes_from_5040 {β γ : ℝ}
    (hβ : 1 / 2 < β) (hβ1 : β < 1) (hγ : γ ≠ 0)
    (hstrip : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re ≤ β)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ‖∫ x in (5040 : ℝ)..Real.exp t, primeTail x / Real.sqrt x‖ ≤
        C * Real.exp ((β - 1 / 2) * t)) :
    let A (w : ℝ) : ℂ :=
      let ρ : ℂ := (β : ℂ) + (w : ℂ) * Complex.I
      if w = 0 then 0 else if riemannZeta ρ = 0 then
        (analyticOrderNatAt riemannZeta ρ : ℂ) / (ρ * (1 - ρ) * (ρ - 1 / 2)) else 0
    ∀ c : ℝ, c < (Real.sqrt (‖A (2 * γ)‖ ^ 2 + 8 * ‖A γ‖ ^ 2) - ‖A (2 * γ)‖) / 2 →
      ∀ R : ℝ,
        (∃ t ≥ R, c < Real.exp (-(β - 1 / 2) * t) *
          (∫ x in (5040 : ℝ)..Real.exp t, primeTail x / Real.sqrt x)) ∧
        (∃ t ≥ R, Real.exp (-(β - 1 / 2) * t) *
          (∫ x in (5040 : ℝ)..Real.exp t, primeTail x / Real.sqrt x) < -c) := by
  obtain ⟨hfull, hboundary⟩ := completePrimitive_laplace_boundary hβ hβ1 hstrip hbound
  let A (w : ℝ) : ℂ :=
    let ρ : ℂ := (β : ℂ) + (w : ℂ) * Complex.I
    if w = 0 then 0 else if riemannZeta ρ = 0 then
      (analyticOrderNatAt riemannZeta ρ : ℂ) / (ρ * (1 - ρ) * (ρ - 1 / 2)) else 0
  have hA0 : A 0 = 0 := by simp [A]
  let ray (w δ : ℝ) : ℂ := ((β : ℂ) + (w : ℂ) * Complex.I) + (δ : ℂ)
  have harg (w δ : ℝ) : ray w δ - (β : ℂ) = primitiveGapArgument w δ := by
    dsimp only [ray, primitiveGapArgument]
    ring
  have hkernel (w δ : ℝ) :
      EulerPoleObstruction.kernel (normalizedPrimitive β) (primitiveGapArgument w δ) =
      EulerPoleObstruction.kernel completePrimitive (ray w δ - 1 / 2) := by
    rw [← harg, normalizedPrimitive_kernel]
  have hi (w δ : ℝ) (hδ : 0 < δ) :
      IntegrableOn
        (EulerPoleObstruction.kernel (normalizedPrimitive β) (primitiveGapArgument w δ))
        (Ioi cutoff) := by
    rw [hkernel]
    have hre : β < (ray w δ).re := by
      simpa [ray, Complex.add_re, Complex.mul_re] using lt_add_of_pos_right β hδ
    exact (hfull _ hre).1
  have hlim (w : ℝ) :
      Tendsto (fun δ : ℝ => (δ : ℂ) * (∫ t in Ioi cutoff,
        EulerPoleObstruction.kernel (normalizedPrimitive β) (primitiveGapArgument w δ) t))
        (𝓝[>] (0 : ℝ)) (𝓝 (A w)) := by
    simp_rw [hkernel]
    by_cases hw : w = 0
    · simpa only [A, if_pos hw] using (hboundary w).2 (Or.inl hw)
    · by_cases hz : riemannZeta ((β : ℂ) + (w : ℂ) * Complex.I) = 0
      · simpa only [A, if_neg hw, if_pos hz] using (hboundary w).1 hz
      · simpa only [A, if_neg hw, if_neg hz] using (hboundary w).2 (Or.inr hz)
  change ∀ c : ℝ, c < (Real.sqrt (‖A (2 * γ)‖ ^ 2 + 8 * ‖A γ‖ ^ 2) -
    ‖A (2 * γ)‖) / 2 → ∀ R : ℝ,
    (∃ t ≥ R, c < Real.exp (-(β - 1 / 2) * t) * signedPrimitive5040 t) ∧
    (∃ t ≥ R, Real.exp (-(β - 1 / 2) * t) * signedPrimitive5040 t < -c)
  intro c hc R
  have hspike (ε : ℝ) (hε : ‖ε‖ = 1) :
      ∃ t ≥ R, c < ε * (Real.exp (-(β - 1 / 2) * t) * signedPrimitive5040 t) := by
    by_contra h
    have hupper : ∀ᶠ t : ℝ in atTop,
        ε * (Real.exp (-(β - 1 / 2) * t) * signedPrimitive5040 t) ≤ c :=
      eventually_atTop.mpr ⟨R, fun t ht => le_of_not_gt (fun htc => h ⟨t, ht, htc⟩)⟩
    exact (not_le_of_gt hc) (primitiveGap_budget hβ hγ hε hA0 hbound hupper hi hlim)
  constructor
  · simpa only [one_mul] using hspike 1 norm_one
  · obtain ⟨t, ht, htc⟩ := hspike (-1) (by rw [norm_neg, norm_one])
    rw [neg_one_mul] at htc
    exact ⟨t, ht, by linarith⟩
