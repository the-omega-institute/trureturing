/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass
   mirror-E: none(waiver:noncomputational-analytic-identity)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas]
   utility: none
   digest: Evaluate the finite gap defect mass by a confluent simplex integral. -/

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Exponential
import D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
import D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound

/-! The rational gap defect is a Laplace deficit for a weighted sum of independent
exponentials. Its spectral integral evaluates a square-root moment. Radial
factorization gives the Genocchi–Hermite simplex formula, including zero knots. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass

open MeasureTheory Set Filter
open scoped BigOperators Topology

open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplexCoords_isClosed simplexMeasure exponential_radial_integral
    radialCoordinateMap
    simplexLinear_radial_identity exponentialTailMeasure exponentialTail_ae_domain
    exponential_snoc_split_map simplexPoint_continuous normalizedGamma_integral
    gamma_nat_density unnormalizedGammaMeasure simplexCoords_eq_Ak
    normalizedGammaMeasure_probability simplexMeasure_probability
    expMeasure_one_density)

private noncomputable def kernel (t u : ℝ) : ℝ := (u ^ 2)⁻¹ * Real.exp (-t / u ^ 2)

private lemma kernel_reciprocal (t u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
    kernel t u = (|(-1 : ℝ)| * u ^ ((-1 : ℝ) - 1)) •
      Real.exp (-t * (u ^ (-1 : ℝ)) ^ 2) := by
  have hu0 : 0 ≤ u := le_of_lt (mem_Ioi.mp hu)
  unfold kernel
  rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hu0, Real.rpow_two,
    Real.rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul, inv_pow, div_eq_mul_inv]

private lemma kernel_integral (t : ℝ) :
    (∫ u : ℝ in Ioi 0, kernel t u) = √(Real.pi / t) / 2 := by
  have hsub := integral_comp_rpow_Ioi (fun v : ℝ => Real.exp (-t * v ^ 2))
    (p := (-1 : ℝ)) (by norm_num)
  rw [← integral_gaussian_Ioi t, ← hsub]
  exact setIntegral_congr_fun measurableSet_Ioi (kernel_reciprocal t)

private lemma kernel_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (kernel t) (Ioi 0) := by
  have hsub := (integrableOn_Ioi_comp_rpow_iff (fun v : ℝ => Real.exp (-t * v ^ 2))
    (p := (-1 : ℝ)) (by norm_num)).mpr (integrable_exp_neg_mul_sq ht).integrableOn
  exact (integrableOn_congr_fun (kernel_reciprocal t) measurableSet_Ioi).mpr hsub

private lemma kernel_integral_time (y u : ℝ) (hy : 0 ≤ y) :
    (∫ t in Ioc 0 y, kernel t u) = 1 - Real.exp (-y / u ^ 2) := by
  rw [← intervalIntegral.integral_of_le hy]
  have hexp : ∀ t : ℝ, HasDerivAt (fun z : ℝ => -Real.exp (-z / u ^ 2)) (kernel t u) t := by
    intro t
    convert (((hasDerivAt_id t).neg.div_const (u ^ 2)).exp).neg using 1
    · rfl
    · change kernel t u = -(Real.exp (-t / u ^ 2) * (-1 / u ^ 2))
      rw [kernel, div_eq_mul_inv (-1 : ℝ)]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hexp t)]
  · simp [sub_eq_add_neg, add_comm]
  · unfold kernel
    exact (by fun_prop : Continuous fun t : ℝ =>
      (u ^ 2)⁻¹ * Real.exp (-t / u ^ 2)).intervalIntegrable 0 y

private lemma gaussian_profile (t : ℝ) (ht : 0 < t) :
    √(Real.pi / t) / 2 = (√Real.pi / 2) * t ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_div Real.pi_nonneg, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  ring

theorem integral_deficit :
    let M := fun y : ℝ => √(Real.pi * y)
    ∀ (y : ℝ), 0 ≤ y → (∫ u : ℝ in Ioi 0, (1 - Real.exp (-y / u ^ 2))) = M y := by
  dsimp only
  intro y hy
  let mt := (volume : Measure ℝ).restrict (Ioc 0 y)
  let mu := (volume : Measure ℝ).restrict (Ioi 0)
  let f : ℝ × ℝ → ℝ := fun p => kernel p.1 p.2
  let g : ℝ → ℝ := fun t => (√Real.pi / 2) * t ^ (-(1 / 2) : ℝ)
  have hg : Integrable g mt := by
    apply Integrable.const_mul
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hae : ∀ᵐ t ∂mt, 0 < t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ht.1
  have hgf : ∀ᵐ t ∂mt, (∫ u, f (t, u) ∂mu) = g t := by
    filter_upwards [hae] with t ht
    exact (kernel_integral t).trans (gaussian_profile t ht)
  have hfmeas : Measurable f := by
    unfold f kernel
    fun_prop
  have hf : Integrable f (mt.prod mu) := by
    refine (integrable_prod_iff hfmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hae] with t ht
      exact kernel_integrable ht
    · refine hg.congr ?_
      filter_upwards [hgf] with t ht
      rw [← ht]
      exact integral_congr_ae (ae_of_all _ fun u => (Real.norm_of_nonneg (by
        change 0 ≤ kernel t u
        unfold kernel
        positivity)).symm)
  calc
    (∫ u : ℝ in Ioi 0, (1 - Real.exp (-y / u ^ 2)))
        = ∫ u, ∫ t, f (t, u) ∂mt ∂mu :=
      integral_congr_ae (ae_of_all _ fun u => (kernel_integral_time y u hy).symm)
    _ = ∫ t, ∫ u, f (t, u) ∂mu ∂mt := (integral_integral_swap hf).symm
    _ = ∫ t, g t ∂mt := integral_congr_ae hgf
    _ = √(Real.pi * y) := by
      change (∫ t in Ioc 0 y, (√Real.pi / 2) * t ^ (-(1 / 2) : ℝ)) = _
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hy,
        integral_rpow (Or.inl (by norm_num)), Real.sqrt_mul Real.pi_nonneg]
      rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num]
      norm_num [Real.sqrt_eq_rpow]
      ring

private theorem integrated_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hm : Measurable Y) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hi : IntegrableOn (fun u : ℝ => ∫ ω, (1 - Real.exp (-Y ω / u ^ 2)) ∂μ) (Ioi 0)) :
    (∫ u : ℝ in Ioi 0, ∫ ω, (1 - Real.exp (-Y ω / u ^ 2)) ∂μ) =
      √Real.pi * ∫ ω, √(Y ω) ∂μ := by
  let mu := (volume : Measure ℝ).restrict (Ioi 0)
  let f : ℝ × Ω → ℝ := fun p => 1 - Real.exp (-Y p.2 / p.1 ^ 2)
  have hfmeas : Measurable f := by
    unfold f
    fun_prop
  have hsub (u : ℝ) : ∀ᵐ ω ∂μ, 0 ≤ f (u, ω) ∧ f (u, ω) ≤ 1 := by
    filter_upwards [hy] with ω hω
    have harg : -Y ω / u ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) (sq_nonneg u)
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr harg),
      sub_le_self 1 (Real.exp_pos _).le⟩
  have hf : Integrable f (mu.prod μ) := by
    refine (integrable_prod_iff hfmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · apply ae_of_all
      intro u
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · exact (hfmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · filter_upwards [hsub u] with ω hω
        simpa only [Real.norm_of_nonneg hω.1] using hω.2
    · refine hi.congr (ae_of_all _ fun u => integral_congr_ae ?_)
      filter_upwards [hsub u] with ω hω
      exact (Real.norm_of_nonneg hω.1).symm
  change (∫ u, ∫ ω, f (u, ω) ∂μ ∂mu) = _
  rw [integral_integral_swap hf, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hy] with ω hω
  rw [show (∫ u, f (u, ω) ∂mu) = √(Real.pi * Y ω) from integral_deficit (Y ω) hω,
    Real.sqrt_mul Real.pi_nonneg]

open ProbabilityTheory

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private lemma laplace_exponential (a : ℝ) (ha : 0 ≤ a) :
    (∫ t, Real.exp (-a * t) ∂expMeasure 1) = (1 + a)⁻¹ := by
  rw [expMeasure_one_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)]
  · simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
    calc
      _ = ∫ t : ℝ in Ioi 0, Real.exp (-(1 + a) * t) := by
        congr 1
        ext t
        congr 1
        ring
      _ = (1 + a)⁻¹ := by
        rw [integral_exp_mul_Ioi (by linarith : -(1 + a) < 0) 0]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)

open D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
open D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation (nodeFactor)

theorem weighted_exp_ae_pos (r : ℕ) :
    ∀ᵐ x : Fin (r + 1) → ℝ ∂Measure.pi (fun _ : Fin (r + 1) => expMeasure 1),
      ∀ i, 0 < x i := by
  let μ := Measure.pi (fun _ : Fin (r + 1) => expMeasure 1)
  have hy (i : Fin (r + 1)) : ∀ᵐ x ∂μ, 0 < x i := by
    have hm : μ.map (fun x => x i) = expMeasure 1 :=
      (measurePreserving_eval (fun _ : Fin (r + 1) => expMeasure 1) i).map_eq
    rw [← ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioi, hm,
      expMeasure_one_density]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (self_mem_ae_restrict measurableSet_Ioi)
  exact ae_all_iff.mpr hy

theorem weighted_exp_deficit (r : ℕ) :
    let M := gapDefect (L := r + 1)
    ∀ (p : Fin (r + 1) → ℝ) {u : ℝ}, 0 < u →
      (∫ x : Fin (r + 1) → ℝ, (1 - Real.exp (-(∑ i, (p i) ^ 2 * x i) / u ^ 2))
        ∂Measure.pi (fun _ : Fin (r + 1) => expMeasure 1)) = M p u := by
  dsimp only
  intro p u hu
  let μ := Measure.pi (fun _ : Fin (r + 1) => expMeasure 1)
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let Y (x : Fin (r + 1) → ℝ) := ∑ i, (p i)^2 * x i
  have hYm : Measurable Y :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hY : ∀ᵐ x ∂μ, 0 ≤ Y x := by
    filter_upwards [weighted_exp_ae_pos r] with x hx
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx i).le
  have hlap (u : ℝ) (hu : 0 < u) :
      (∫ x, Real.exp (-Y x / u ^ 2) ∂μ) = nodeFactor p u := by
    change (∫ x, Real.exp (-Y x / u ^ 2) ∂μ) = ∏ i, u ^ 2 / (u ^ 2 + (p i) ^ 2)
    have heq (x : Fin (r + 1) → ℝ) :
        -Y x / u ^ 2 = ∑ i, -((p i)^2 / u ^ 2) * x i := by
      unfold Y
      simp only [← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [heq, Real.exp_sum]
    rw [show (∫ x : Fin (r + 1) → ℝ, ∏ i, Real.exp (-((p i)^2 / u ^ 2) * x i) ∂μ) =
      ∏ i, ∫ t, Real.exp (-((p i)^2 / u ^ 2) * t) ∂expMeasure 1 from
        integral_fintype_prod_eq_prod (μ := fun _ : Fin (r + 1) => expMeasure 1)
          (fun i t => Real.exp (-((p i)^2 / u ^ 2) * t))]
    apply Finset.prod_congr rfl
    intro i _
    rw [laplace_exponential _ (by positivity)]
    have hu' : u ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
    have hp : u ^ 2 + (p i)^2 ≠ 0 := (by positivity : 0 < u ^ 2 + (p i)^2).ne'
    field_simp
  have hdef (u : ℝ) (hu : 0 < u) :
      (∫ x, (1 - Real.exp (-Y x / u ^ 2)) ∂μ) = gapDefect p u := by
    have hle : ∀ᵐ x ∂μ, Real.exp (-Y x / u ^ 2) ≤ 1 := by
      filter_upwards [hY] with x hx
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (sq_nonneg u)
    have hint : Integrable (fun x => Real.exp (-Y x / u ^ 2)) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (Real.measurable_exp.comp (hYm.neg.div measurable_const)).aestronglyMeasurable ?_
      filter_upwards [hle] with x hx
      exact (Real.norm_of_nonneg (Real.exp_pos _).le).symm ▸ hx
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ,
      one_smul, hlap u hu]
    rfl
  exact hdef u hu

private theorem mass_fractional_moment (r : ℕ) (p : Fin (r + 1) → ℝ) :
    gapDefectMass p = (2 / √Real.pi) *
      ∫ x : Fin (r + 1) → ℝ, √(∑ i, (p i)^2 * x i)
        ∂Measure.pi (fun _ : Fin (r + 1) => expMeasure 1) := by
  let μ := Measure.pi (fun _ : Fin (r + 1) => expMeasure 1)
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let Y (x : Fin (r + 1) → ℝ) := ∑ i, (p i)^2 * x i
  have hYm : Measurable Y :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hY : ∀ᵐ x ∂μ, 0 ≤ Y x := by
    filter_upwards [weighted_exp_ae_pos r] with x hx
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx i).le
  have heq : (fun u : ℝ => ∫ x, (1 - Real.exp (-Y x / u ^ 2)) ∂μ)
      =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] gapDefect p := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact weighted_exp_deficit r p hu
  have hint := ((gap_defect_mass_properties r) p).1.congr heq.symm
  have hm := integrated_expectation μ Y hYm hY hint
  unfold gapDefectMass
  rw [← integral_congr_ae heq, hm]
  have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs' : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  field_simp
  rw [hs']

open D5.S3.Geometry.AlphaGeometry.PositiveSimplexGeometryAndMixing (chart chart_last chart_castSucc)

private lemma gamma_sqrt (n : ℕ) :
    (∫ t : ℝ, √t ∂gammaMeasure (n + 1) 1) =
      (n.factorial : ℝ)⁻¹ * Real.Gamma ((n : ℝ) + 3 / 2) := by
  rw [normalizedGamma_integral, Real.Gamma_eq_integral (by positivity)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  dsimp only
  have ht' : 0 < t := mem_Ioi.mp ht
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
  rw [show (n : ℝ) + 3 / 2 - 1 = n + 1 / 2 by ring, Real.rpow_add ht']
  ring

private lemma gamma_positive_ae (n : ℕ) :
    ∀ᵐ t ∂gammaMeasure (n + 1) 1, 0 < t := by
  rw [gamma_nat_density]
  apply Measure.ae_smul_measure
  unfold unnormalizedGammaMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (self_mem_ae_restrict measurableSet_Ioi)

/-- Positive radial homogeneity separates the exponential moment into two integrals. -/
theorem weighted_exponential_integral_factorization (n : ℕ) (a : Fin (n + 1) → ℝ)
    (profile radial : ℝ → ℝ) (hprofile : Continuous profile) (hradial : Continuous radial)
    (hmul : ∀ (t : ℝ), 0 < t → ∀ z, profile (t * z) = radial t * profile z) :
    (∫ x : Fin (n + 1) → ℝ, profile (∑ i, a i * x i)
      ∂Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)) =
      (∫ t : ℝ, radial t ∂gammaMeasure (n + 1) 1) *
        ∫ w, profile (∑ i, a i * (chart (n := n + 1)) w i) ∂simplexMeasure (n + 1) := by
  let _ := normalizedGammaMeasure_probability n
  let _ := simplexMeasure_probability n
  let G (p : (Fin n → ℝ) × ℝ) : ℝ :=
    profile ((∑ i : Fin n, a i.castSucc * p.1 i) + a (Fin.last n) * p.2)
  let L (w : Fin n → ℝ) : ℝ := ∑ i, a i * (chart (n := n + 1)) w i
  let F (p : ℝ × (Fin n → ℝ)) : ℝ := profile (p.1 * L p.2)
  have hG : Continuous G := hprofile.comp
    ((continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp
      continuous_fst)).add (continuous_const.mul continuous_snd))
  have hL : Continuous L :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (simplexPoint_continuous _ i))
  have hF : Measurable F :=
    (hprofile.comp (continuous_fst.mul (hL.comp continuous_snd))).measurable
  have hsplit : (∫ x : Fin (n + 1) → ℝ, profile (∑ i, a i * x i)
      ∂Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)) = ∫ p, G p ∂exponentialTailMeasure n := by
    rw [← exponential_snoc_split_map n, integral_map (by fun_prop) hG.aestronglyMeasurable]
    apply integral_congr_ae (ae_of_all _ ?_)
    intro x
    change profile (∑ i, a i * x i) =
      profile ((∑ i : Fin n, a i.castSucc * x i.castSucc) + a (Fin.last n) * x (Fin.last n))
    rw [Fin.sum_univ_castSucc]
  have hrad : (∫ p, G p ∂exponentialTailMeasure n) =
      ∫ p, F (radialCoordinateMap n p) ∂exponentialTailMeasure n := by
    refine integral_congr_ae ?_
    filter_upwards [exponentialTail_ae_domain n] with p hp
    have ht : p.2 + ∑ i, p.1 i ≠ 0 :=
      (add_pos_of_pos_of_nonneg hp.2 (Finset.sum_nonneg fun i _ => hp.1 i)).ne'
    exact (congrArg profile
      (simplexLinear_radial_identity n a p.1 p.2 ht)).symm
  rw [hsplit, hrad, exponential_radial_integral n F hF, ← integral_prod_mul]
  apply integral_congr_ae
  refine (Measure.ae_prod_iff_ae_ae (p := fun p => F p = radial p.1 * profile (L p.2))
    (measurableSet_eq_fun hF (hradial.measurable.comp measurable_fst
      |>.mul (hprofile.measurable.comp (hL.measurable.comp measurable_snd))))).mpr ?_
  filter_upwards [gamma_positive_ae n] with t ht
  exact ae_of_all _ (fun w => hmul t ht (L w))

private lemma weighted_exponential_sqrt (n : ℕ) (a : Fin (n + 1) → ℝ) :
    (∫ x : Fin (n + 1) → ℝ, √(∑ i, a i * x i)
      ∂Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)) =
      (∫ t : ℝ, √t ∂gammaMeasure (n + 1) 1) *
        ∫ w, √(∑ i, a i * (chart (n := n + 1)) w i) ∂simplexMeasure (n + 1) := by
  exact weighted_exponential_integral_factorization n a Real.sqrt Real.sqrt
    Real.continuous_sqrt Real.continuous_sqrt (fun t ht z => Real.sqrt_mul ht.le z)

private theorem mass_eq_simplex_sqrt (n : ℕ) (p : Fin (n + 1) → ℝ) :
    gapDefectMass p =
      (2 * Real.Gamma ((n : ℝ) + 3 / 2) / √Real.pi) *
        ∫ w in simplexCoords (n + 1), √(∑ i, (p i)^2 * (chart (n := n + 1)) w i) := by
  rw [mass_fractional_moment, weighted_exponential_sqrt, gamma_sqrt]
  unfold simplexMeasure
  rw [← simplexCoords_eq_Ak, integral_smul_measure]
  simp only [Nat.add_sub_cancel, ENNReal.toReal_natCast, smul_eq_mul]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

private lemma hasDerivAt_clamped_rpow (p x : ℝ) (hp : 1 < p) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ p)
      (p * (max x 0) ^ (p - 1)) x := by
  have hpos (hx : 0 ≤ x) :
      HasDerivWithinAt (fun t : ℝ => (max t 0) ^ p)
        (p * (max x 0) ^ (p - 1)) (Ici 0) x := by
    rw [max_eq_left hx]
    exact ((Real.hasDerivAt_rpow_const (x := x) (Or.inr hp.le)).hasDerivWithinAt
      (s := Ici 0)).congr_of_mem (fun t ht => by rw [max_eq_left (mem_Ici.mp ht)]) hx
  have hneg (hx : x ≤ 0) :
      HasDerivWithinAt (fun t : ℝ => (max t 0) ^ p)
        (p * (max x 0) ^ (p - 1)) (Iic 0) x := by
    rw [max_eq_right hx, Real.zero_rpow (sub_ne_zero.mpr hp.ne'), mul_zero]
    exact (hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr_of_mem
      (fun t ht => by rw [max_eq_right (mem_Iic.mp ht), Real.zero_rpow (by linarith)]) hx
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (hneg hx.le).hasDerivAt (mem_of_superset (Iio_mem_nhds hx) Iio_subset_Iic_self)
  · have h := (hneg le_rfl).union (hpos le_rfl)
    rw [Iic_union_Ici] at h
    exact hasDerivWithinAt_univ.mp h
  · exact (hpos hx.le).hasDerivAt (mem_of_superset (Ioi_mem_nhds hx) Ioi_subset_Ici_self)

theorem iteratedDeriv_clamped_rpow_add (n : ℕ) :
    let D := fun q : ℝ => iteratedDeriv n (fun t : ℝ => (max t 0) ^ ((n : ℝ) + q))
    ∀ {q : ℝ}, 0 < q → D q =
      fun t => (Real.Gamma ((n : ℝ) + q + 1) / Real.Gamma (q + 1)) * (max t 0) ^ q := by
  dsimp only
  intro q hq
  induction n with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)).ne']
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hd :
        deriv (fun t : ℝ => (max t 0) ^ (((n + 1 : ℕ) : ℝ) + q)) =
          fun t => ((n : ℝ) + q + 1) * (max t 0) ^ ((n : ℝ) + q) := by
      funext t
      have hp : 1 < ((n + 1 : ℕ) : ℝ) + q := by
        push_cast
        linarith [show (0 : ℝ) ≤ n by positivity]
      rw [(hasDerivAt_clamped_rpow _ t hp).deriv]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show (n : ℝ) + 1 + q = n + q + 1 by ring,
        show (n : ℝ) + q + 1 - 1 = n + q by ring]
    rw [hd]
    funext t
    rw [iteratedDeriv_const_mul_field, congrFun ih t]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + q + 1 = (n + q + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity : (n : ℝ) + q + 1 ≠ 0)]
    ring

private lemma iteratedDeriv_clamped_rpow (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (max t 0) ^ ((n : ℝ) + 1 / 2)) =
      fun t => (2 * Real.Gamma ((n : ℝ) + 3 / 2) / √Real.pi) * √(max t 0) := by
  have hd := iteratedDeriv_clamped_rpow_add n (q := 1 / 2) (by norm_num)
  dsimp only at hd
  rw [hd]
  have hg := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  rw [Real.Gamma_one_half_eq] at hg
  funext t
  simp only [hg, show (n : ℝ) + 1 / 2 + 1 = n + 3 / 2 by ring, Real.sqrt_eq_rpow]
  ring

/-- The Genocchi–Hermite simplex integral for every nonempty family of real gaps. -/
theorem mass_eq_simplex_integral (n : ℕ) :
    let M := gapDefectMass (L := n + 1)
    ∀ p : Fin (n + 1) → ℝ, M p =
      ∫ w in simplexCoords (n + 1),
        iteratedDeriv n (fun t : ℝ => (max t 0) ^ ((n : ℝ) + 1 / 2))
          (∑ i, (p i)^2 * (chart (n := n + 1)) w i) := by
  dsimp only
  intro p
  rw [mass_eq_simplex_sqrt, ← integral_const_mul, iteratedDeriv_clamped_rpow]
  refine setIntegral_congr_fun (simplexCoords_isClosed (n + 1)).measurableSet ?_
  intro w hw
  change Fin n → ℝ at w
  have hp : ∀ i, 0 ≤ (chart (n := n + 1)) w i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [chart_last]
      exact sub_nonneg.mpr hw.2
    · rw [chart_castSucc]
      exact hw.1 j
  have hs : 0 ≤ ∑ i, (p i)^2 * (chart (n := n + 1)) w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hp i)
  simp only [max_eq_left hs]

end D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
