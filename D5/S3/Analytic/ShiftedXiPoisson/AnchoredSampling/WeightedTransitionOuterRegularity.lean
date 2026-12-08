/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Slope]
   utility: none
   digest: The actual scale-one outer-depth derivative is continuous with distinct one-sided slopes. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold

/-!
# Sharp outer-depth regularity at the weighted threshold

The analytic signed root vanishes linearly. Squaring makes the physical depth
tangent to the constant endpoint branch with a jump in the second derivative.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity

open Filter Set
open scoped Topology ContDiff

private theorem analytic_root_hasDeriv {Q q : ℝ → ℝ} {C : ℝ}
    (hQ : DifferentiableAt ℝ Q 0) (hQ₀ : Q 0 = 0)
    (he : Q =ᶠ[𝓝[>] (0 : ℝ)] q)
    (hlimit : Tendsto (fun δ => q δ / δ) (𝓝[>] (0 : ℝ)) (𝓝 C)) :
    HasDerivAt Q C 0 := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope'
    (f := Q) (s := Ioi (0 : ℝ)) (by simp)).1 hQ.hasDerivAt.hasDerivWithinAt
  have hlim' : Tendsto (fun δ => q δ / δ) (𝓝[>] (0 : ℝ)) (𝓝 (deriv Q 0)) := by
    apply hlim.congr'
    filter_upwards [he] with δ hδ
    simp [slope_def_field, hQ₀, hδ]
  have hC : deriv Q 0 = C := tendsto_nhds_unique hlim' hlimit
  exact hC ▸ hQ.hasDerivAt

private theorem squared_root_slope {Q : ℝ → ℝ} {C : ℝ}
    (hQ : ContDiffAt ℝ ω Q 0) (hQ₀ : Q 0 = 0) (hQC : HasDerivAt Q C 0) :
    HasDerivAt (fun δ => 1 - Q δ ^ 2) 0 0 ∧
      HasDerivAt (deriv (fun δ => 1 - Q δ ^ 2)) (-2 * C ^ 2) 0 := by
  have hd₀ : HasDerivAt (fun δ => 1 - Q δ ^ 2) 0 0 := by
    simpa [hQ₀] using (hQC.fun_pow 2).const_sub (1 : ℝ)
  have hderivQ : DifferentiableAt ℝ (deriv Q) 0 :=
    (hQ.derivWithin (m := 1) (by simp)).differentiableAt_one
  have hdQ := (hQC.mul hderivQ.hasDerivAt).const_mul (-2 : ℝ)
  have hd : HasDerivAt (fun δ => -2 * (Q δ * deriv Q δ)) (-2 * C ^ 2) 0 := by
    simpa [hQ₀, hQC.deriv, pow_two] using hdQ
  refine ⟨hd₀, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [(hQ.of_le (show (1 : ℕ∞ω) ≤ ω from le_top)).eventually (by simp)] with δ hδ
  have h := ((hδ.differentiableAt_one.hasDerivAt).fun_pow 2).const_sub (1 : ℝ)
  rw [h.deriv]
  simp only [Nat.reduceSubDiff, Nat.cast_ofNat, pow_one]
  ring

private theorem distinct_one_sided_derivatives {d : ℝ → ℝ} {L R : ℝ}
    (hl : HasDerivWithinAt d L (Iio 0) 0) (hr : HasDerivWithinAt d R (Ioi 0) 0)
    (hne : L ≠ R) :
    ¬ DifferentiableAt ℝ d 0 := by
  intro hd
  have hl' := hl.derivWithin (uniqueDiffWithinAt_Iio _)
  have hr' := hr.derivWithin (uniqueDiffWithinAt_Ioi _)
  have hdl := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)
  have hdr := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
  exact hne (hl'.symm.trans (hdl.trans (hdr.symm.trans hr')))
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter (weightedCost weighted_outer_endpoint_criterion)
open AnchoredSamplingStability (triplePositiveFactor)
open WeightedTransitionAnalytic (weighted_optimizer_root_analytic)
open WeightedTransitionQuadratic (weighted_outer_quadratic_gap weighted_optimal_right_parameters)
open WeightedTransitionInnerThreshold (contDiffAt_one_of_sides eventually_local_eq_on_side)

/-- The actual scale-one outer depth is C¹ at the threshold with a nonzero
jump in its one-sided second derivatives. -/
theorem weighted_outer_depth_sharp_regularity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ≤ α, opt δ ∈ legalRatios ∧
      IsMinOn (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x := (opt 0).1
    let A := (α + β) * triplePositiveFactor 1 x - α / (4 * x)
    let C := (1 - x) / (4 * A + α * (2 - x))
    let V := fun δ => (opt δ).2
    ContDiffAt ℝ 1 V 0 ∧ HasDerivAt V 0 0 ∧
    HasDerivWithinAt (deriv V) 0 (Iio 0) 0 ∧
    HasDerivWithinAt (deriv V) (-2 * C ^ 2) (Ioi 0) 0 ∧
    ¬ DifferentiableAt ℝ (deriv V) 0 := by
  dsimp only
  let x := (opt 0).1
  let A := (α + β) * triplePositiveFactor 1 x - α / (4 * x)
  let C := (1 - x) / (4 * A + α * (2 - x))
  let V := fun δ : ℝ => (opt δ).2
  have hoptR : ∀ δ ∈ Icc (0 : ℝ) α, opt δ ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ) :=
    fun δ hδ => hopt δ hδ.2
  obtain ⟨hC, hlim, _⟩ := weighted_outer_quadratic_gap hα hβ opt hoptR
  obtain ⟨P, hP, hP₀, hPR⟩ := weighted_optimizer_root_analytic hα hβ opt hoptR
  let Q := fun δ : ℝ => (P δ).2
  have hQ : ContDiffAt ℝ ω Q 0 := contDiffAt_snd.comp 0 hP.contDiffAt
  have hQ₀ : Q 0 = 0 := congrArg Prod.snd hP₀
  have hQR : Q =ᶠ[𝓝[>] (0 : ℝ)] fun δ => Real.sqrt (1 - V δ) :=
    hPR.mono (fun _ h => congrArg Prod.snd h)
  have hdQ : HasDerivAt Q C 0 :=
    analytic_root_hasDeriv (hQ.differentiableAt (by simp)) hQ₀ hQR hlim
  let R := fun δ : ℝ => 1 - Q δ ^ 2
  have hR : ContDiffAt ℝ 1 R 0 := by
    have hQ' : ContDiffAt ℝ 1 Q 0 := hQ.of_le le_top
    dsimp [R]
    fun_prop
  have hRs := squared_root_slope hQ hQ₀ hdQ
  have hR₀ : R 0 = 1 := by simp [R, hQ₀]
  have hVR : V =ᶠ[𝓝[>] (0 : ℝ)] R := by
    filter_upwards [hQR, weighted_optimal_right_parameters hα] with δ hq hδ
    have hdom := (hopt δ hδ.2).1
    have hv : (opt δ).2 ≤ 1 := hdom.2.2
    dsimp only [R]
    rw [hq, Real.sq_sqrt (sub_nonneg.mpr hv)]
    simp [V]
  have hVleft (δ : ℝ) (hδ : δ ≤ 0) : V δ = 1 := by
    have htol : α ≤ α - δ := by linarith
    exact (weighted_outer_endpoint_criterion hα.le hβ (hα.le.trans htol)).2.1.mpr htol
      1 ⟨zero_lt_one, le_rfl⟩ (opt δ) (hopt δ (hδ.trans hα.le))
  have hVL : V =ᶠ[𝓝[<] (0 : ℝ)] (fun _ => 1) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hVleft δ hδ.le
  have hdL : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
  obtain ⟨hVC, hvd⟩ := contDiffAt_one_of_sides hVL hVR (hVleft 0 le_rfl)
    ((hVleft 0 le_rfl).trans hR₀.symm) contDiffAt_const hR
    (hdL.deriv.trans hRs.1.deriv.symm)
  have hv₀ : HasDerivAt V 0 0 := by simpa only [deriv_const] using hvd
  have hdl : HasDerivWithinAt (deriv V) 0 (Iio 0) 0 := by
    refine (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ hv₀.deriv
    filter_upwards [eventually_local_eq_on_side isOpen_Iio hVL] with δ he
    rw [he.deriv_eq, deriv_const]
  have hdr : HasDerivWithinAt (deriv V) (-2 * C ^ 2) (Ioi 0) 0 :=
    hRs.2.hasDerivWithinAt.congr_of_eventuallyEq
      ((eventually_local_eq_on_side isOpen_Ioi hVR).mono fun _ he => he.deriv_eq)
      (hv₀.deriv.trans hRs.1.deriv.symm)
  have hne : (0 : ℝ) ≠ -2 * C ^ 2 := by
    have hc : 0 < C := hC
    nlinarith [sq_pos_of_pos hc]
  exact ⟨hVC, hv₀, hdl, hdr, distinct_one_sided_derivatives hdl hdr hne⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity
