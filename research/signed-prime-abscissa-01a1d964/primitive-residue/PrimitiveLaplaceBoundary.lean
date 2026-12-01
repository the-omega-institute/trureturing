/-
Source splice for SignedPrimePrimitiveCriterion.lean. Insert after
`primitiveContinuation_eq` in the existing namespace and noncomputable section.
This gives the proof same-file access to `cutoff`, `completePrimitive`,
`signedPrimePrimitive_eq_from_5040`, `completePrimitive_growth`, `damped_primitive`,
`primitiveLaplace`, `primitiveLaplace_analytic`, `completeHead`, `continuedTransform`,
`continuedTransform_eq`, `zetaOne_eq`, `sub_half_re` and `primitiveContinuation`.
The public statement spells out the integral and finite head for downstream callers.

In CompleteMangoldtRealRegular.lean, replace the existing private
`continued_eq_transform` by the following public signature and retain its proof
from `have hlog` onward.

  theorem continued_eq_transform {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
      (hZ : riemannZeta₁ s ≠ 0) :
      continued s = CompleteMangoldtLaurent.transform s := by

Move the original `hs0`, `hs1` and `hZ` arguments into the third branch of
`continuation`, and finish that branch with `continued_eq_transform hs0 hs1 hZ`.
Expose the following quotient step in the same file. The real branch of
`continuation` can use it with its existing two nonvanishing proofs.

  theorem continued_analyticAt {s : ℂ} (hs0 : s ≠ 0)
      (hZ : riemannZeta₁ s ≠ 0) : AnalyticAt ℂ continued s :=
    (dividedNumerator_analytic s).div
      (analyticAt_id.mul (differentiable_riemannZeta₁.analyticAt s))
      (mul_ne_zero hs0 hZ)

Source-only draft. Integration and Lean elaboration are pending, including
the public statement's definitional reductions, cast and filter elaboration,
and denominator clearing in the Laurent branch.
-/

private lemma primitiveBoundary_normalized_zeta_ne_zero {s : ℂ}
    (hζ : riemannZeta s ≠ 0) : riemannZeta₁ s ≠ 0 := by
  by_cases hs : s = 1
  · rw [hs, riemannZeta₁_one]
    exact one_ne_zero
  · rw [zetaOne_eq hs]
    exact mul_ne_zero (sub_ne_zero.mpr hs) hζ

private lemma primitiveBoundary_head_analytic (s : ℂ) : AnalyticAt ℂ completeHead s :=
  (EulerPoleObstruction.finiteHead_entire
    (U_exp_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).analyticAt s

private lemma primitiveBoundary_shift_ne {s : ℂ} (hs : 1 / 2 < s.re) :
    s - 1 / 2 ≠ 0 :=
  Complex.ne_zero_of_re_pos (by rw [sub_half_re]; exact sub_pos.mpr hs)

private lemma primitiveBoundary_continuation_analytic {s : ℂ} (hs : 1 / 2 < s.re)
    (h : AnalyticAt ℂ CompleteMangoldtRealRegular.continued s) :
    AnalyticAt ℂ primitiveContinuation s := by
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - 1 / 2) s :=
    analyticAt_id.sub analyticAt_const
  exact (h.sub (primitiveBoundary_head_analytic s)).div hshift
    (primitiveBoundary_shift_ne hs)

private lemma primitiveBoundary_eq_on {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β < 1)
    (hstrip : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re ≤ β)
    (hgrowth : HasExponentBound β completePrimitive) :
    EqOn primitiveLaplace primitiveContinuation {s : ℂ | β < s.re} := by
  have hcont : AnalyticOnNhd ℂ primitiveContinuation {s : ℂ | β < s.re} := by
    intro s hs
    have hre : 1 / 2 < s.re := hβ.trans_lt hs
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hζ : riemannZeta s ≠ 0 := fun hzero => (not_lt_of_ge (hstrip s hzero)) hs
    exact primitiveBoundary_continuation_analytic hre
      (CompleteMangoldtRealRegular.continued_analyticAt hs0
        (primitiveBoundary_normalized_zeta_ne_zero hζ))
  have htwo : 1 < (2 : ℂ).re := by norm_num
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hlocal : primitiveLaplace =ᶠ[𝓝 (2 : ℂ)] primitiveContinuation := by
    filter_upwards [hopen.mem_nhds htwo] with s hs
    change 1 < s.re at hs
    symm
    apply (div_eq_iff (primitiveBoundary_shift_ne (by linarith : 1 / 2 < s.re))).mpr
    rw [CompleteMangoldtRealRegular.continuation.2.2 s hs,
      ← continuedTransform_eq hβ1.le hgrowth hs]
    dsimp [continuedTransform]
    ring
  exact (primitiveLaplace_analytic hgrowth).eqOn_of_preconnected_of_eventuallyEq hcont
    (convex_halfSpace_re_gt β).isPreconnected (hβ1.trans htwo) hlocal

/-- The complete primitive has a convergent Laplace integral to the right of the
zero strip. At the boundary its scaled integral tends to the zeta residue at a
zero and to zero at a regular point, including the real point. -/
theorem completePrimitive_laplace_boundary {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β < 1)
    (hstrip : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re ≤ β)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ‖∫ x in (5040 : ℝ)..Real.exp T, primeTail x / Real.sqrt x‖ ≤
        C * Real.exp ((β - 1 / 2) * T)) :
    let P : ℝ → ℝ := fun T => ∫ t in Real.log 2..T, Real.exp (-t / 2) * U (Real.exp t)
    let L : ℂ → ℂ := fun s =>
      ∫ t in Ioi (Real.log 2), EulerPoleObstruction.kernel P (s - 1 / 2) t
    (∀ s : ℂ, β < s.re →
      IntegrableOn (EulerPoleObstruction.kernel P (s - 1 / 2)) (Ioi (Real.log 2)) ∧
      L s = (CompleteMangoldtRealRegular.continued s -
        EulerPoleObstruction.finiteHead (fun t => U (Real.exp t)) 0 (Real.log 2) s) /
        (s - 1 / 2)) ∧
    ∀ w : ℝ,
      let ρ : ℂ := (β : ℂ) + (w : ℂ) * Complex.I
      let scaled : ℝ → ℂ := fun δ => (δ : ℂ) * L (ρ + (δ : ℂ))
      (riemannZeta ρ = 0 → Tendsto scaled (𝓝[>] (0 : ℝ))
        (𝓝 ((analyticOrderNatAt riemannZeta ρ : ℂ) / (ρ * (1 - ρ) * (ρ - 1 / 2))))) ∧
      (w = 0 ∨ riemannZeta ρ ≠ 0 → Tendsto scaled (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  obtain ⟨C, hC, hbound⟩ := hbound
  have hgrowth : HasExponentBound β completePrimitive := by
    apply completePrimitive_growth hβ.le
    intro ε hε
    let K : ℝ := ∫ x in 2..(5040 : ℝ), primeTail x / Real.sqrt x
    refine ⟨‖K‖ + C, add_nonneg (norm_nonneg _) hC, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop (Real.log 5040), eventually_ge_atTop (0 : ℝ)]
      with T hT hAnchor hT0
    have hrate : Real.exp ((β - 1 / 2) * T) ≤ Real.exp ((β + ε - 1 / 2) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hT0)
    have hone : 1 ≤ Real.exp ((β + ε - 1 / 2) * T) :=
      (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hβ.le) hT0)).trans hrate
    rw [signedPrimePrimitive_eq_from_5040 hAnchor, add_mul]
    change ‖K + (∫ x in (5040 : ℝ)..Real.exp T, primeTail x / Real.sqrt x)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (norm_nonneg K))
      (hT.trans (mul_le_mul_of_nonneg_left hrate hC)))
  have hIdent := primitiveBoundary_eq_on hβ hβ1 hstrip hgrowth
  dsimp only
  refine ⟨fun s hs => ⟨(damped_primitive hgrowth hs).1, hIdent hs⟩, ?_⟩
  intro w
  let ρ : ℂ := (β : ℂ) + (w : ℂ) * Complex.I
  let ray (δ : ℝ) : ℂ := ρ + (δ : ℂ)
  let scaled (δ : ℝ) : ℂ := (δ : ℂ) * primitiveLaplace (ray δ)
  change (riemannZeta ρ = 0 → Tendsto scaled (𝓝[>] (0 : ℝ))
    (𝓝 ((analyticOrderNatAt riemannZeta ρ : ℂ) / (ρ * (1 - ρ) * (ρ - 1 / 2))))) ∧
    (w = 0 ∨ riemannZeta ρ ≠ 0 → Tendsto scaled (𝓝[>] (0 : ℝ)) (𝓝 0))
  have hρre : ρ.re = β := by simp [ρ, Complex.add_re, Complex.mul_re]
  have hρhalf : 1 / 2 < ρ.re := by rw [hρre]; exact hβ
  have hρshift : ρ - 1 / 2 ≠ 0 := primitiveBoundary_shift_ne hρhalf
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hRight (δ : ℝ) (hδ : 0 < δ) : β < (ray δ).re := by
    simpa only [ray, Complex.add_re, Complex.ofReal_re, hρre] using lt_add_of_pos_right β hδ
  have hCast : Tendsto (fun δ : ℝ => (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hRay : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 ρ) := by
    simpa only [ray, add_zero] using (tendsto_const_nhds (x := ρ)).add hCast
  constructor
  · intro hζ
    obtain ⟨_, _, H, hH, hLaurent⟩ :=
      CompleteMangoldtLaurent.transform_integral_and_zero_germs.2 ρ hζ
    let residue : ℂ := (analyticOrderNatAt riemannZeta ρ : ℂ) / (ρ * (1 - ρ))
    have hPunctured : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝[≠] ρ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hRay, ?_⟩
      filter_upwards [hPos] with δ hδ
      change ray δ ≠ ρ
      intro heq
      have h := hRight δ hδ
      rw [heq, hρre] at h
      exact (lt_irrefl β) h
    have hNumerator : Tendsto
        (fun δ : ℝ => residue + (δ : ℂ) * (H (ray δ) - completeHead (ray δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 residue) := by
      have hRemainder := (hH.sub (primitiveBoundary_head_analytic ρ)).continuousAt.tendsto.comp hRay
      simpa only [Function.comp_apply, Pi.sub_apply, zero_mul, add_zero] using
        (tendsto_const_nhds (x := residue)).add (hCast.mul hRemainder)
    have hDenominator : Tendsto (fun δ : ℝ => ray δ - 1 / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (ρ - 1 / 2)) :=
      hRay.sub (tendsto_const_nhds (x := (1 / 2 : ℂ)))
    have hScaled := hNumerator.div hDenominator hρshift
    have hCoefficient : residue / (ρ - 1 / 2) =
        (analyticOrderNatAt riemannZeta ρ : ℂ) / (ρ * (1 - ρ) * (ρ - 1 / 2)) := by
      dsimp only [residue]
      rw [div_div]
    rw [← hCoefficient]
    apply hScaled.congr'
    have hFormula : ∀ᶠ δ in 𝓝[>] (0 : ℝ), CompleteMangoldtLaurent.transform (ray δ) =
        residue / (ray δ - ρ) + H (ray δ) := hPunctured.eventually hLaurent
    have hSmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 - β :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hβ1))
    filter_upwards [hPos, hSmall, hFormula] with δ hδ hδsmall hFormulaδ
    have hright := hRight δ hδ
    have hhalf : 1 / 2 < (ray δ).re := hβ.trans_lt hright
    have hs0 : ray δ ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hs1 : ray δ ≠ 1 := by
      intro hs1
      have hre := congrArg Complex.re hs1
      simp only [ray, Complex.add_re, hρre, Complex.ofReal_re, Complex.one_re] at hre
      linarith
    have hζray : riemannZeta (ray δ) ≠ 0 :=
      fun hzero => (not_lt_of_ge (hstrip _ hzero)) hright
    have hTransform := CompleteMangoldtRealRegular.continued_eq_transform hs0 hs1
      (primitiveBoundary_normalized_zeta_ne_zero hζray)
    have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hshift : ray δ - ρ = (δ : ℂ) := by dsimp only [ray]; ring
    have hden := primitiveBoundary_shift_ne hhalf
    change (residue + (δ : ℂ) * (H (ray δ) - completeHead (ray δ))) / (ray δ - 1 / 2) =
      (δ : ℂ) * primitiveLaplace (ray δ)
    rw [hIdent hright, primitiveContinuation, hTransform, hFormulaδ, hshift]
    field_simp [hδ0, hden] <;> ring
  · intro hregular
    have hρpos : 0 < ρ.re := by rw [hρre]; linarith
    have hA : AnalyticAt ℂ CompleteMangoldtRealRegular.continued ρ := by
      rcases hregular with hw | hζ
      · have hreal : ρ = (β : ℂ) := by simp [ρ, hw]
        rw [hreal]
        exact CompleteMangoldtRealRegular.continuation.2.1 β (by linarith)
      · exact CompleteMangoldtRealRegular.continued_analyticAt
          (Complex.ne_zero_of_re_pos hρpos) (primitiveBoundary_normalized_zeta_ne_zero hζ)
    have hPrimitive := primitiveBoundary_continuation_analytic hρhalf hA
    have hLimit : Tendsto (fun δ : ℝ => (δ : ℂ) * primitiveContinuation (ray δ))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_apply, zero_mul] using
        hCast.mul (hPrimitive.continuousAt.tendsto.comp hRay)
    apply hLimit.congr'
    filter_upwards [hPos] with δ hδ
    change (δ : ℂ) * primitiveContinuation (ray δ) = (δ : ℂ) * primitiveLaplace (ray δ)
    rw [hIdent (hRight δ hδ)]
