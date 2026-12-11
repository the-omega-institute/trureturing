/- GID: D5/S3/Quantum/Analysis/Hankel/AnalysisInjectivity
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Completeness of the exponential test functions by polynomial moment separation. -/

import D5.S3.Quantum.Analysis.Hankel.WeightedAnalysis
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! Polynomial moment separation for the exponential analysis map. -/

section

open MeasureTheory Filter Set ContinuousMap
open scoped unitInterval Topology

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private def continuousMomentLinear (t : X → I) (ht : Measurable t)
    (g : X → ℂ) (hg : Integrable g μ) : C(I, ℝ) →ₗ[ℝ] ℂ where
  toFun f := ∫ x, f (t x) • g x ∂μ
  map_add' f k := by
    change (∫ x, (f (t x) + k (t x)) • g x ∂μ) = _
    simp only [add_smul]
    apply integral_add
    · exact hg.bdd_smul (𝕜 := ℝ) ‖f‖ (f.continuous.measurable.comp ht).aestronglyMeasurable
        (Eventually.of_forall fun x => f.norm_coe_le_norm (t x))
    · exact hg.bdd_smul (𝕜 := ℝ) ‖k‖ (k.continuous.measurable.comp ht).aestronglyMeasurable
        (Eventually.of_forall fun x => k.norm_coe_le_norm (t x))
  map_smul' c f := by
    change (∫ x, (c * f (t x)) • g x ∂μ) = _
    simp only [mul_smul]
    exact integral_smul c _

private def continuousMoment (t : X → I) (ht : Measurable t)
    (g : X → ℂ) (hg : Integrable g μ) : C(I, ℝ) →L[ℝ] ℂ :=
  (continuousMomentLinear t ht g hg).mkContinuous (∫ x, ‖g x‖ ∂μ) fun f => by
    change ‖∫ x, f (t x) • g x ∂μ‖ ≤ _
    rw [mul_comm _ ‖f‖, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hg.norm.const_mul ‖f‖)
    exact Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (t x)) (norm_nonneg _)

private theorem continuousMoments_zero (t : X → I) (ht : Measurable t) (g : X → ℂ)
    (hg : Integrable g μ)
    (h : ∀ n : ℕ, (∫ x, ((t x : ℝ) ^ n) • g x ∂μ) = 0)
    (f : C(I, ℝ)) :
    (∫ x, f (t x) • g x ∂μ) = 0 := by
  classical
  let F := continuousMoment t ht g hg
  have hclosed : IsClosed {f : C(I, ℝ) | F f = 0} :=
    isClosed_eq F.continuous continuous_const
  have poly : (polynomialFunctions I : Set C(I, ℝ)) ⊆ {f : C(I, ℝ) | F f = 0} := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    change (∫ x, p.eval (t x : ℝ) • g x ∂μ) = 0
    simp only [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_smul, mul_smul]
    rw [integral_finsetSum]
    · simp only [integral_smul, h, smul_zero, Finset.sum_const_zero]
    · intro n _
      apply Integrable.smul (𝕜 := ℝ)
      apply hg.bdd_smul (𝕜 := ℝ) 1 ((continuous_subtype_val.measurable.comp ht).pow_const n).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        change ‖(t x : ℝ) ^ n‖ ≤ 1
        rw [Real.norm_of_nonneg (pow_nonneg (t x).2.1 _)]
        exact pow_le_one₀ (t x).2.1 (t x).2.2
  apply closure_minimal poly hclosed
  change f ∈ (polynomialFunctions I).topologicalClosure
  rw [polynomialFunctions_closure_eq_top']
  trivial

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Filter Set ContinuousMap
open scoped unitInterval Topology NNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem ae_zero_of_compactInterval_moments {X : Type*}
    [TopologicalSpace X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (t : X → I) (ht : Continuous t) (g : X → ℂ) (hg : Integrable g μ)
    (hinj : ∀ K : Set X, IsCompact K → ∀ᵐ x ∂μ, t x ∈ t '' K ↔ x ∈ K)
    (hmoments : ∀ n : ℕ, (∫ x, ((t x : ℝ) ^ n) • g x ∂μ) = 0) :
    g =ᵐ[μ] 0 := by
  classical
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hg
  intro K hK
  have hclosed : IsClosed (t '' K) := (hK.image ht).isClosed
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity
  let bumps (n : ℕ) : C(I, ℝ) :=
    ⟨fun i => (thickenedIndicator (hp n) (t '' K) i : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hp n) (t '' K)).continuous⟩
  have hbumps (n : ℕ) : (∫ x, bumps n (t x) • g x ∂μ) = 0 :=
    continuousMoments_zero t ht.measurable g hg hmoments _
  have hconv := thickenedIndicator_tendsto_indicator_closure hp
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto radius atTop (𝓝 0)) (t '' K)
  rw [hclosed.closure_eq, tendsto_pi_nhds] at hconv
  have hlim : Tendsto (fun n => ∫ x, bumps n (t x) • g x ∂μ) atTop
      (𝓝 (∫ x, K.indicator g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    · intro n
      exact ((bumps n).continuous.comp ht).measurable.aestronglyMeasurable.smul hg.aestronglyMeasurable
    · exact hg.norm
    · intro n
      exact Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_of_nonneg (by exact (thickenedIndicator (hp n) (t '' K) (t x)).2)]
        have h1 : bumps n (t x) ≤ 1 := by
          exact_mod_cast thickenedIndicator_le_one (hp n) (t '' K) (t x)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (g x))
    · filter_upwards [hinj K hK] with x hx
      let scalar : ℝ≥0 := indicator (t '' K) (fun _ => (1 : ℝ≥0)) (t x)
      have hreal : Tendsto (fun n => bumps n (t x)) atTop (𝓝 (scalar : ℝ)) := by
        exact (NNReal.continuous_coe.tendsto scalar).comp (hconv (t x))
      have hscale := hreal.smul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)))
      convert hscale using 1
      unfold scalar
      by_cases hmem : x ∈ K
      · simp [Set.indicator_of_mem, hx.mpr hmem, hmem]
      · simp [Set.indicator_of_notMem, mt hx.mp hmem, hmem]
  rw [integral_indicator hK.isClosed.measurableSet] at hlim
  simp_rw [hbumps, tendsto_const_nhds_iff] at hlim
  exact hlim.symm

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Real Set Filter InnerProductSpace
open scoped unitInterval InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private def expCoordinate (x : ℝ) : I :=
  ⟨min (exp (-x)) 1, le_min (exp_pos _).le zero_le_one, min_le_right _ _⟩

private theorem expCoordinate_continuous : Continuous expCoordinate :=
  (continuous_neg.rexp.min continuous_const).subtype_mk _

private theorem expCoordinate_of_pos {x : ℝ} (hx : 0 < x) :
    (expCoordinate x : ℝ) = exp (-x) :=
  min_eq_left (exp_lt_one_iff.mpr (neg_neg_of_pos hx)).le

private theorem expCoordinate_eq_iff_of_pos {x y : ℝ} (hx : 0 < x) :
    expCoordinate x = expCoordinate y ↔ x = y := by
  constructor
  · intro hh
    have hc := congrArg Subtype.val hh
    change (expCoordinate x : ℝ) = (expCoordinate y : ℝ) at hc
    have hy : 0 < y := by
      by_contra! h
      have : (expCoordinate y : ℝ) = 1 :=
        min_eq_right (one_le_exp_iff.mpr (neg_nonneg.mpr h))
      rw [expCoordinate_of_pos hx, this] at hc
      exact (exp_lt_one_iff.mpr (neg_neg_of_pos hx)).ne hc
    rw [expCoordinate_of_pos hx, expCoordinate_of_pos hy] at hc
    exact neg_injective (exp_injective hc)
  · rintro rfl
    rfl

private theorem expProfile_inner {α : ℝ} (hα : 0 < α) (u : H) :
    (fun x : ℝ => ⟪expVector hα x, u x⟫_ℂ) =ᵐ[μ]
      (fun x : ℝ => exp (-(α * x)) • u x) := by
  filter_upwards [(expProfile_mem hα).coeFn_toLp] with x hx
  change ⟪(expProfile_mem hα).toLp (expProfile α) x, u x⟫_ℂ = _
  rw [hx, expProfile]
  change u x * (starRingEnd ℂ) (↑(exp (-(α * x))) : ℂ) = _
  rw [Complex.conj_ofReal, Complex.real_smul, mul_comm]

private theorem expMoment_smul (n : ℕ) {x : ℝ} (hx : 0 < x) (u : H) :
    ((expCoordinate x : ℝ) ^ n) • (exp (-(1 / 2 * x)) • u x) =
      exp (-(rate n * x)) • u x := by
  rw [smul_smul, expCoordinate_of_pos hx, ← exp_nat_mul, ← exp_add]
  congr 2
  unfold rate
  ring

private theorem expVectors_total (u : H)
    (hu : ∀ q : ℕ, ⟪expVector (rate_pos q), u⟫_ℂ = 0) : u = 0 := by
  let g : ℝ → ℂ := fun x => exp (-(1 / 2 * x)) • u x
  have hg : Integrable g μ := (L2.integrable_inner (expVector (by norm_num : 0 < (1 / 2 : ℝ))) u).congr
    (expProfile_inner (by norm_num) u)
  have hfull := ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hsep (K : Set ℝ) (_ : IsCompact K) :
      ∀ᵐ x ∂μ, expCoordinate x ∈ expCoordinate '' K ↔ x ∈ K := by
    filter_upwards [hfull] with x hx
    constructor
    · rintro ⟨y, hy, hxy⟩
      have := (expCoordinate_eq_iff_of_pos hx).mp hxy.symm
      rwa [this]
    · intro h
      exact mem_image_of_mem _ h
  have hmoments (n : ℕ) :
      (∫ x, ((expCoordinate x : ℝ) ^ n) • g x ∂μ) = 0 := by
    have hh := hu n
    rw [L2.inner_def] at hh
    rw [integral_congr_ae (expProfile_inner (rate_pos n) u)] at hh
    refine (integral_congr_ae ?_).trans hh
    filter_upwards [hfull] with x hx using expMoment_smul n hx u
  have hz := ae_zero_of_compactInterval_moments expCoordinate expCoordinate_continuous g hg hsep hmoments
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero ℂ 2 μ] with x hx h0
  change exp (-(1 / 2 * x)) • u x = 0 at hx
  rw [h0]
  exact (smul_eq_zero.mp hx).resolve_left (exp_pos _).ne'

theorem weightedAnalysis_injective : Function.Injective weightedAnalysis := by
  apply (injective_iff_map_eq_zero weightedAnalysis).2
  intro u hu
  apply expVectors_total u
  intro q
  have hc := congrArg (fun z : CoefficientSpace => (z q).fst) hu
  change ⟪weightedExp q, u⟫_ℂ = 0 at hc
  rw [weightedExp, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left] at hc
  exact (smul_eq_zero.mp hc).resolve_left (inv_ne_zero (sqrt_pos.mpr (rate_pos q)).ne')

end
end D5.S3.Quantum.Analysis.Hankel

end
