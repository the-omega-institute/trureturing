/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/WindowVariance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/WindowVariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Monotone slice gaps bound the variance by moments of the insertion window. -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped Interval NNReal ENNReal

namespace AiresKahn

section Covariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The double-integral covariance inequality on a finite measure, with an explicit
full-measure set on which the two observables are similarly ordered. -/
private theorem integral_covariance_nonneg {s : Set Ω} {f g : Ω → ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ s)
    (horder : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f x - f y) * (g x - g y))
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤
      μ.real Set.univ * ∫ x, f x * g x ∂μ := by
  let a : Ω × Ω → ℝ := fun p => (f p.1 * g p.1) * 1
  let b : Ω × Ω → ℝ := fun p => 1 * (f p.2 * g p.2)
  let c : Ω × Ω → ℝ := fun p => f p.1 * g p.2
  let d : Ω × Ω → ℝ := fun p => g p.1 * f p.2
  have hOne : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have ha : Integrable a (μ.prod μ) := hfg.mul_prod hOne
  have hb : Integrable b (μ.prod μ) := hOne.mul_prod hfg
  have hc : Integrable c (μ.prod μ) := hf.mul_prod hg
  have hd : Integrable d (μ.prod μ) := hg.mul_prod hf
  have hpair : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ s ∧ p.2 ∈ s :=
    ((Measure.quasiMeasurePreserving_fst (ν := μ)).ae hs).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ)).ae hs)
  have hnn : 0 ≤ᵐ[μ.prod μ] fun p => (a p + b p) - (c p + d p) := by
    filter_upwards [hpair] with p hp
    have h := horder p.1 hp.1 p.2 hp.2
    dsimp [a, b, c, d]
    nlinarith only [h]
  have h : 0 ≤ ∫ p, ((a + b) p - (c + d) p) ∂(μ.prod μ) :=
    integral_nonneg_of_ae hnn
  rw [integral_sub (ha.add hb) (hc.add hd)] at h
  simp only [Pi.add_apply] at h
  rw [integral_add ha hb, integral_add hc hd] at h
  simp only [a, b, c, d] at h
  rw [integral_prod_mul (fun x => f x * g x) (fun _ : Ω => 1),
    integral_prod_mul (fun _ : Ω => 1) (fun x => f x * g x),
    integral_prod_mul f g, integral_prod_mul g f] at h
  simp only [integral_const, smul_eq_mul, mul_one] at h
  nlinarith only [h]

end Covariance

/-- The two gap inequalities and the insertion-interval second moment imply
the normalized variance bound (1). -/
private theorem variance_le_window_moment {H W M₂ L₂ lower upper : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) (hW : 0 < W)
    (hlower : (W / 2) * (M₂ / H) ≤ lower)
    (hupper : upper ≤ (W / 2) * ((H - M₂) / (1 - H)))
    (hdiff : lower - upper = L₂ / 6) :
    (M₂ - H ^ 2) / (H * (1 - H)) ≤ L₂ / (3 * W) := by
  have hden : 0 < 1 - H := sub_pos.mpr hH₁
  have hexpand : (W / 2) * ((M₂ - H ^ 2) / (H * (1 - H))) =
      (W / 2) * (M₂ / H) - (W / 2) * ((H - M₂) / (1 - H)) := by
    field_simp
    ring
  have hcompare : (W / 2) * ((M₂ - H ^ 2) / (H * (1 - H))) ≤ L₂ / 6 := by
    rw [hexpand, ← hdiff]
    exact sub_le_sub hlower hupper
  apply (le_div_iff₀ (mul_pos (by norm_num) hW)).2
  nlinarith only [hcompare]

/-- Fiber integrals for the two gap means and their quadratic difference.
These are unnormalized so that they can be used directly under Fubini. -/
theorem insertion_interval_integrals (q r : ℝ) :
    (∫ x in q..r, x - q) = (r - q)^2 / 2 ∧
      (∫ x in q..r, r - x) = (r - q)^2 / 2 ∧
      (∫ x in q..r, x * (x - q) - x * (r - x)) = (r - q)^3 / 6 := by
  have hid : IntervalIntegrable (fun x : ℝ => x) volume q r :=
    continuous_id.intervalIntegrable _ _
  have hsq : IntervalIntegrable (fun x : ℝ => x^2) volume q r :=
    (continuous_id.pow _).intervalIntegrable _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_sub hid (intervalIntegrable_const), integral_id,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  · rw [intervalIntegral.integral_sub (intervalIntegrable_const) hid, integral_id,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  · have heq : (fun x : ℝ => x * (x - q) - x * (r - x)) =
        fun x => 2 * x^2 - (q + r) * x := by
      funext x
      ring
    rw [heq, intervalIntegral.integral_sub (hsq.const_mul 2) (hid.const_mul (q + r)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
    ring


section WeightedCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The covariance inequality under a nonnegative density, with unnormalized integrals. -/
private theorem integral_weighted_covariance_nonneg {s : Set Ω} {f g : Ω → ℝ} {p : Ω → ℝ≥0}
    (hs : ∀ᵐ x ∂μ, x ∈ s)
    (horder : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f x - f y) * (g x - g y))
    (hpmeas : Measurable p) (hp : Integrable (fun x => (p x : ℝ)) μ)
    (hf : Integrable (fun x => (p x : ℝ) * f x) μ)
    (hg : Integrable (fun x => (p x : ℝ) * g x) μ)
    (hfg : Integrable (fun x => (p x : ℝ) * (f x * g x)) μ) :
    (∫ x, (p x : ℝ) * f x ∂μ) * (∫ x, (p x : ℝ) * g x ∂μ) ≤
      (∫ x, (p x : ℝ) ∂μ) * ∫ x, (p x : ℝ) * (f x * g x) ∂μ := by
  let ν := μ.withDensity fun x => (p x : ℝ≥0∞)
  have hfin : ∫⁻ x, (p x : ℝ≥0∞) ∂μ ≠ ∞ := by
    have h := hasFiniteIntegral_iff_enorm.1 hp.2
    simpa using h.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity hfin
  have hs' : ∀ᵐ x ∂ν, x ∈ s := (withDensity_absolutelyContinuous _ _).ae_le hs
  have hc := integral_covariance_nonneg hs' horder
    ((integrable_withDensity_iff_integrable_smul hpmeas).2 hf)
    ((integrable_withDensity_iff_integrable_smul hpmeas).2 hg)
    ((integrable_withDensity_iff_integrable_smul hpmeas).2 hfg)
  have hν : ν.real Set.univ = ∫ x, (p x : ℝ) ∂μ := by
    calc
      ν.real Set.univ = ∫ _ : Ω, (1 : ℝ) ∂ν := by simp
      _ = ∫ x, (p x : ℝ) ∂μ := by
        rw [integral_withDensity_eq_integral_smul hpmeas]
        simp [NNReal.smul_def]
  rw [hν] at hc
  simpa only [ν, integral_withDensity_eq_integral_smul hpmeas, NNReal.smul_def, smul_eq_mul] using hc

private theorem integral_pos_of_ae_pos {f : Ω → ℝ} [NeZero μ]
    (hf : Integrable f μ) (hpos : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ hx => hx.le) hf).2
  have hs : ∀ᵐ x ∂μ, x ∈ Function.support f :=
    hpos.mono fun _ h => h.ne'
  have heq : Function.support f =ᵐ[μ] Set.univ := by
    filter_upwards [hs] with x hx
    simp [hx]
  rw [measure_congr heq]
  exact pos_iff_ne_zero.mpr (fun h => NeZero.ne μ (Measure.measure_univ_eq_zero.mp h))

/-- Positivity of the mean window and the two strict coordinate-mean bounds
from almost-sure strictness under a probability law. -/
theorem window_and_coordinate_mean_bounds [IsProbabilityMeasure μ] {X L : Ω → ℝ}
    (hX : Integrable X μ) (hL : Integrable L μ)
    (hXa : ∀ᵐ x ∂μ, X x ∈ Set.Ioo 0 1)
    (hLa : ∀ᵐ x ∂μ, 0 < L x) :
    0 < (∫ x, L x ∂μ) ∧ (∫ x, X x ∂μ) ∈ Set.Ioo 0 1 := by
  refine ⟨integral_pos_of_ae_pos hL hLa, ?_, ?_⟩
  · exact integral_pos_of_ae_pos hX (hXa.mono fun _ hx => hx.1)
  · have hone : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
    have h := integral_pos_of_ae_pos (hone.sub hX) (hXa.mono fun _ hx => sub_pos.mpr hx.2)
    simpa [integral_sub hone hX, sub_pos] using h

end WeightedCovariance


section GapMoments

open Set

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem coordinate_weighted_covariance
    (hunit : ∀ᵐ x ∂μ, x ∈ Ioo 0 1)
    {p g : ℝ → ℝ} (hpm : Measurable p) (hgm : Measurable g)
    (hp : ∀ᵐ x ∂μ, p x ∈ Icc 0 1) (hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1)
    (hgmono : MonotoneOn g (Ioo 0 1)) :
    (∫ x, p x * x ∂μ) * (∫ x, p x * g x ∂μ) ≤
      (∫ x, p x ∂μ) * ∫ x, p x * (x * g x) ∂μ := by
  let q : ℝ → ℝ≥0 := fun x => (p x).toNNReal
  have hqm : Measurable q := hpm.real_toNNReal
  have hqp : (fun x => (q x : ℝ)) =ᵐ[μ] p :=
    hp.mono fun x hx => Real.coe_toNNReal _ hx.1
  have hq : ∀ᵐ x ∂μ, ‖(q x : ℝ)‖ ≤ 1 := by
    filter_upwards [hp, hqp] with x hx heq
    rw [heq, Real.norm_of_nonneg hx.1]
    exact hx.2
  have hX : ∀ᵐ x : ℝ ∂μ, ‖x‖ ≤ 1 :=
    hunit.mono fun _ hx => (Real.norm_of_nonneg hx.1.le).trans_le hx.2.le
  have horder : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      0 ≤ (x - y) * (g x - g y) := by
    intro x hx y hy
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hgmono hx hy h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hgmono hy hx h))
  have hint {u v : ℝ → ℝ}
      (huB : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) (hvB : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1) :
      ∀ᵐ x ∂μ, ‖u x * v x‖ ≤ 1 := by
    filter_upwards [huB, hvB] with x h₁ h₂
    rw [norm_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one
  have hqr := hqm.coe_nnreal_real
  have h := integral_weighted_covariance_nonneg hunit horder hqm
    (Integrable.of_bound hqr.aestronglyMeasurable 1 hq)
    (Integrable.of_bound (hqr.mul measurable_id).aestronglyMeasurable 1
      (hint hq hX))
    (Integrable.of_bound (hqr.mul hgm).aestronglyMeasurable 1 (hint hq hg))
    (Integrable.of_bound (hqr.mul (measurable_id.mul hgm)).aestronglyMeasurable 1
      (hint hq (hint hX hg)))
  have heq (u : ℝ → ℝ) :
      (∫ x, (q x : ℝ) * u x ∂μ) = ∫ x, p x * u x ∂μ :=
    integral_congr_ae (hqp.mono fun x hx => congrArg (· * u x) hx)
  rw [heq (fun x => x), heq g, integral_congr_ae hqp, heq (fun x => x * g x)] at h
  exact h

/-- From monotone conditional gaps on `(0,1)` and the fiber moment identities,
derive the exact normalized variance bound. Here `μ` is the marginal law of the mark. -/
theorem variance_le_window_of_monotone_gaps {A B : ℝ → ℝ} {W L₂ : ℝ}
    (hunit : ∀ᵐ x ∂μ, x ∈ Ioo 0 1)
    (hAm : Measurable A) (hBm : Measurable B)
    (hAb : ∀ᵐ x ∂μ, ‖A x‖ ≤ 1) (hBb : ∀ᵐ x ∂μ, ‖B x‖ ≤ 1)
    (hA : MonotoneOn A (Ioo 0 1)) (hB : AntitoneOn B (Ioo 0 1))
    (hW : 0 < W)
    (hleft : (∫ x, x * A x ∂μ) = W / 2)
    (hright : (∫ x, (1 - x) * B x ∂μ) = W / 2)
    (hdiff : (∫ x, x * (x * A x) ∂μ) - (∫ x, (1 - x) * (x * B x) ∂μ) = L₂ / 6) :
    let H := ∫ x, x ∂μ
    ((∫ x, x ^ 2 ∂μ) - H ^ 2) / (H * (1 - H)) ≤ L₂ / (3 * W) := by
  let H := ∫ x, x ∂μ
  let M₂ := ∫ x, x ^ 2 ∂μ
  have hbox : ∀ᵐ x ∂μ, x ∈ Icc 0 1 := hunit.mono fun _ hx => Ioo_subset_Icc_self hx
  have hX : Integrable (fun x : ℝ => x) μ := Integrable.of_bound measurable_id.aestronglyMeasurable 1
    (hbox.mono fun _ hx => (Real.norm_of_nonneg hx.1).trans_le hx.2)
  have hH : H ∈ Ioo 0 1 :=
    (window_and_coordinate_mean_bounds hX (integrable_const 1) hunit
      (Eventually.of_forall fun _ => zero_lt_one)).2
  have hl := coordinate_weighted_covariance hunit measurable_id hAm hbox hAb hA
  simp only [id_eq, hleft] at hl
  have hl' : M₂ * (W / 2) ≤ H * ∫ x, x * (x * A x) ∂μ := by
    simpa only [M₂, H, pow_two] using hl
  have hpm : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
  have hbox' : ∀ᵐ x ∂μ, 1 - x ∈ Icc 0 1 :=
    hbox.mono fun _ hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hBneg : MonotoneOn (fun x => -B x) (Ioo 0 1) :=
    fun _ hx _ hy hxy => neg_le_neg (hB hx hy hxy)
  have hu := coordinate_weighted_covariance (g := fun x => -B x) hunit hpm hBm.neg hbox'
    (by simpa only [norm_neg] using hBb) hBneg
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  have hx2 : Integrable (fun x : ℝ => x ^ 2) μ :=
    Integrable.of_bound (measurable_id.pow_const _).aestronglyMeasurable 1
      (hbox.mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ hx.1 hx.2)
  have hcomp : (∫ x, 1 - x ∂μ) = 1 - H := by
    rw [integral_sub hone hX, integral_const]
    simp [H]
  have hcross : (∫ x, (1 - x) * x ∂μ) = H - M₂ := by
    have heq (x : ℝ) : (1 - x) * x = x - x ^ 2 := by ring
    simp only [heq, integral_sub hX hx2, H, M₂]
  simp only [mul_neg, integral_neg, hright, hcomp, hcross] at hu
  have hlu : (W / 2) * (M₂ / H) ≤ ∫ x, x * (x * A x) ∂μ := by
    rw [← mul_div_assoc, div_le_iff₀ hH.1]
    simpa only [mul_comm] using hl'
  have huu : (∫ x, (1 - x) * (x * B x) ∂μ) ≤ (W / 2) * ((H - M₂) / (1 - H)) := by
    rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hH.2)]
    nlinarith only [hu]
  exact variance_le_window_moment hH.1 hH.2 hW hlu huu hdiff

end GapMoments

end AiresKahn
