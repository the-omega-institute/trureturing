/- GID: D5/S3/Geometry/ProbabilityTransport/CompactSignedProfileTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CompactSignedProfileTransfer
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Feasible signed profiles transfer with a uniform Lipschitz test bound. -/

import D5.S3.Geometry.ProbabilityTransport.CostCoupling
import Mathlib.MeasureTheory.Measure.WithDensity
import D5.S3.Analytic.Probability.CompactQuantile
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import D5.S3.Geometry.ProbabilityTransport.BoundedDensityDifference

/-! # Feasible signed profiles under a compact reference change -/

namespace CostTransport.CompactSignedProfileTransfer

open Set Filter MeasureTheory ENNReal
open scoped NNReal

private noncomputable def liftWeight {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) (g : X → ℝ≥0∞) : Measure (X × Y) :=
  π.withDensity (g ∘ Prod.fst)

private theorem weighted_projections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) (P : Measure X) (Q : Measure Y)
    (hπ : CostTransport.IsCoupling π P Q) {g : X → ℝ≥0∞}
    (hg : Measurable g) {lo hi : ℝ≥0∞}
    (hb : ∀ᵐ x ∂P, lo ≤ g x ∧ g x ≤ hi) :
    (liftWeight π g).map Prod.fst = P.withDensity g ∧
    lo • Q ≤ (liftWeight π g).map Prod.snd ∧
    (liftWeight π g).map Prod.snd ≤ hi • Q := by
  obtain ⟨hfst, hsnd⟩ := hπ
  have hbπ : ∀ᵐ z ∂π, lo ≤ g z.1 ∧ g z.1 ≤ hi := by
    apply (ae_map_iff measurable_fst.aemeasurable
      ((measurableSet_le measurable_const hg).inter (measurableSet_le hg measurable_const))).mp
    rwa [hfst]
  have hmap (c : ℝ≥0∞) : (π.withDensity (fun _ => c)).map Prod.snd = c • Q := by
    rw [withDensity_const, Measure.map_smul _ measurable_snd.aemeasurable, hsnd]
  refine ⟨?_, ?_, ?_⟩
  · ext s hs
    change ((π.withDensity (g ∘ Prod.fst)).map Prod.fst) s = (P.withDensity g) s
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
      withDensity_apply _ hs, ← hfst, setLIntegral_map hs hg measurable_fst]
    rfl
  · rw [← hmap lo]
    exact Measure.map_mono (withDensity_mono (hbπ.mono fun z hz => hz.1)) measurable_snd
  · rw [← hmap hi]
    exact Measure.map_mono (withDensity_mono (hbπ.mono fun z hz => hz.2)) measurable_snd

private theorem rnDeriv_mono_finite {X : Type*} [MeasurableSpace X]
    {P Q R : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (h : P ≤ Q) :
    ∀ᵐ x ∂R, P.rnDeriv R x ≤ Q.rnDeriv R x := by
  let : IsFiniteMeasure (Q - P) := isFiniteMeasure_of_le Q Measure.sub_le
  have hsum := Measure.rnDeriv_add (Q - P) P R
  rw [Measure.sub_add_cancel_of_le h] at hsum
  filter_upwards [hsum] with x hx
  change Q.rnDeriv R x = (Q - P).rnDeriv R x + P.rnDeriv R x at hx
  rw [hx]
  exact le_add_left le_rfl

private theorem rnDeriv_interval {X : Type*} [MeasurableSpace X]
    (P R : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure R] {lo hi : ℝ≥0}
    (hlo : lo • R ≤ P) (hhi : P ≤ hi • R) :
    ∀ᵐ x ∂R, (lo : ℝ≥0∞) ≤ P.rnDeriv R x ∧ P.rnDeriv R x ≤ (hi : ℝ≥0∞) := by
  filter_upwards [rnDeriv_mono_finite (R := R) hlo, rnDeriv_mono_finite (R := R) hhi,
    Measure.rnDeriv_smul_left R R lo, Measure.rnDeriv_smul_left R R hi,
    Measure.rnDeriv_self R] with x hl hh hrl hrh hr
  rw [hrl] at hl
  rw [hrh] at hh
  change R.rnDeriv R x = 1 at hr
  simpa [Pi.smul_apply, ENNReal.smul_def, hr] using And.intro hl hh


private theorem transfer_weight {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) (P : Measure X) (Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hπ : CostTransport.IsCoupling π P Q) (g : X → ℝ) (hg : Measurable g)
    {lo hi : ℝ≥0} (hb : ∀ᵐ x ∂P, (lo : ℝ) ≤ g x ∧ g x ≤ (hi : ℝ)) :
    ∃ k : Y → ℝ, Measurable k ∧ (∀ᵐ y ∂Q, (lo : ℝ) ≤ k y ∧ k y ≤ (hi : ℝ)) ∧
      (∫ y, k y ∂Q) = ∫ x, g x ∂P ∧
      ∀ f : Y → ℝ, Measurable f →
        (∫ y, k y * f y ∂Q) = ∫ z : X × Y, g z.1 * f z.2 ∂π := by
  let w : X → ℝ≥0∞ := ENNReal.ofReal ∘ g
  let lift := liftWeight π w
  let T := lift.map Prod.snd
  have hw : Measurable w := hg.ennreal_ofReal
  have hbw : ∀ᵐ x ∂P, (lo : ℝ≥0∞) ≤ w x ∧ w x ≤ (hi : ℝ≥0∞) := by
    filter_upwards [hb] with x hx
    simpa only [w, Function.comp_apply, ENNReal.ofReal_coe_nnreal] using
      And.intro (ENNReal.ofReal_le_ofReal hx.1) (ENNReal.ofReal_le_ofReal hx.2)
  obtain ⟨hfirst, hlow, hhigh⟩ := weighted_projections π P Q hπ hw hbw
  change lift.map Prod.fst = P.withDensity w at hfirst
  change lo • Q ≤ T at hlow
  change T ≤ hi • Q at hhigh
  let : IsFiniteMeasure T := isFiniteMeasure_of_le _ hhigh
  have hAc : T ≪ Q :=
    (Measure.absolutelyContinuous_of_le hhigh).trans Measure.smul_absolutelyContinuous
  have hk := Measure.measurable_rnDeriv T Q
  have hbound := rnDeriv_interval T Q hlow hhigh
  have hLiftNonneg : ∀ᵐ z : X × Y ∂π, 0 ≤ g z.1 := by
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_le measurable_const hg)).mp
    rw [hπ.1]
    exact hb.mono fun x hx => (NNReal.coe_nonneg lo).trans hx.1
  have hweight : Measurable (w ∘ (Prod.fst : X × Y → X)) := hw.comp measurable_fst
  have hwt : ∀ᵐ z : X × Y ∂π, w z.1 < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  refine ⟨fun y => (T.rnDeriv Q y).toReal, hk.ennreal_toReal, ?_, ?_, ?_⟩
  · filter_upwards [hbound, Measure.rnDeriv_lt_top T Q] with y hy hyTop
    exact ⟨by simpa using ENNReal.toReal_mono hyTop.ne hy.1,
      by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hy.2⟩
  · rw [Measure.integral_toReal_rnDeriv hAc]
    have heq : T.real univ = (P.withDensity w).real univ := by
      rw [← hfirst, Measure.real_def, Measure.real_def,
        Measure.map_apply measurable_snd MeasurableSet.univ,
        Measure.map_apply measurable_fst MeasurableSet.univ]
      simp
    rw [heq, Measure.real_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (g x) ∂P).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [ENNReal.toReal_ofReal]
      apply integral_nonneg_of_ae
      exact hb.mono fun x hx => (NNReal.coe_nonneg lo).trans hx.1
    · apply Integrable.of_bound hg.aestronglyMeasurable (hi : ℝ)
      filter_upwards [hb] with x hx
      simpa [Real.norm_eq_abs, abs_of_nonneg ((NNReal.coe_nonneg lo).trans hx.1)] using hx.2
    · exact hb.mono fun x hx => (NNReal.coe_nonneg lo).trans hx.1
  · intro f hf
    rw [integral_toReal_rnDeriv_mul hAc]
    change (∫ y, f y ∂lift.map Prod.snd) = _
    rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    change (∫ z : X × Y, f z.2 ∂π.withDensity (w ∘ Prod.fst)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hweight hwt]
    apply integral_congr_ae
    filter_upwards [hLiftNonneg] with z hz
    simp [w, ENNReal.toReal_ofReal hz, smul_eq_mul]

private theorem weighted_test_error (π : Measure (ℝ × ℝ)) (h f : ℝ → ℝ) {L δ m : ℝ}
    (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hsource : Integrable (fun z : ℝ × ℝ => h z.1) π)
    (htv : ∫ z : ℝ × ℝ, |h z.1| ∂π ≤ 2 * m)
    (htest : ∀ᵐ z : ℝ × ℝ ∂π, |f z.1 - f z.2| ≤ L * δ)
    (hInt : Integrable (fun z : ℝ × ℝ => h z.1 * (f z.1 - f z.2)) π) :
    |∫ z : ℝ × ℝ, h z.1 * (f z.1 - f z.2) ∂π| ≤ 2 * m * L * δ := by
  have hc : 0 ≤ L * δ := mul_nonneg hL hδ
  calc
    _ ≤ ∫ z : ℝ × ℝ, |h z.1 * (f z.1 - f z.2)| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ × ℝ, |h z.1| * (L * δ) ∂π := by
      apply integral_mono_ae hInt.abs (hsource.abs.mul_const _)
      filter_upwards [htest] with z hz
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    _ = (∫ z : ℝ × ℝ, |h z.1| ∂π) * (L * δ) := integral_mul_const _ _
    _ ≤ (2 * m) * (L * δ) := mul_le_mul_of_nonneg_right htv hc
    _ = 2 * m * L * δ := by ring


private theorem integrable_bounded_weight {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p f : X → ℝ} (hp : Measurable p) (hf : Integrable f μ)
    {b : ℝ} (hbound : ∀ᵐ x ∂μ, |p x| ≤ b) :
    Integrable (fun x => p x * f x) μ := by
  refine (hf.abs.const_mul b).mono' (hp.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hbound] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem integral_abs_eq_twice_positive {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {h : X → ℝ}
    (hi : Integrable h μ) (h0 : ∫ x, h x ∂μ = 0) :
    (∫ x, |h x| ∂μ) = 2 * (∫ x, max (h x) 0 ∂μ) := by
  have hpos : Integrable (fun x => max (h x) 0) μ := hi.sup (integrable_const 0)
  have heq (x : X) : |h x| = 2 * max (h x) 0 - h x := by
    rcases le_total 0 (h x) with hh | hh
    · rw [abs_of_nonneg hh, max_eq_left hh]
      ring
    · rw [abs_of_nonpos hh, max_eq_right hh, mul_zero, zero_sub]
  simp_rw [heq]
  rw [integral_sub (hpos.const_mul _) hi, integral_const_mul, h0, sub_zero]

private theorem transfer_feasible (π : Measure (ℝ × ℝ)) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hπ : CostTransport.IsCoupling π P Q) (h : ℝ → ℝ) (hm : Measurable h)
    (lo hi : ℝ≥0)
    (h0 : ∫ x, h x ∂P = 0) (hcap : ∀ᵐ x ∂P, |h x| ≤ (hi : ℝ) - (lo : ℝ))
    (hpos : (∫ x, max (h x) 0 ∂P) ≤ min (1 - (lo : ℝ)) ((hi : ℝ) - 1)) :
    ∃ k : ℝ → ℝ, Measurable k ∧ (∫ x, k x ∂Q) = 0 ∧
      (∀ᵐ x ∂Q, |k x| ≤ (hi : ℝ) - (lo : ℝ)) ∧
      (∫ x, max (k x) 0 ∂Q) ≤ min (1 - (lo : ℝ)) ((hi : ℝ) - 1) ∧
      ∀ f : ℝ → ℝ, Measurable f → Integrable f P → Integrable f Q →
        ∀ {e : ℝ}, 0 ≤ e → (∀ᵐ z : ℝ × ℝ ∂π, |f z.1 - f z.2| ≤ e) →
        |(∫ x, h x * f x ∂P) - ∫ y, k y * f y ∂Q| ≤
          2 * min (1 - (lo : ℝ)) ((hi : ℝ) - 1) * e := by
  obtain ⟨p, q, hp, hq, hp1, hq1, hb, hdiff⟩ :=
    (CostTransport.exists_bounded_density_difference_iff P h hm).2 ⟨h0, hcap, hpos⟩
  have hpb := hb.mono (fun _ h => h.1)
  have hqb := hb.mono (fun _ h => h.2)
  obtain ⟨p', hp', hBp, hp'1, hp'T⟩ := transfer_weight π P Q hπ p hp hpb
  obtain ⟨q', hq', hBq, hq'1, hq'T⟩ := transfer_weight π P Q hπ q hq hqb
  let k : ℝ → ℝ := fun y => p' y - q' y
  have hk := hp'.sub hq'
  have hfeas := (CostTransport.exists_bounded_density_difference_iff Q k hk).1
    ⟨p', q', hp', hq', hp'1.trans hp1, hq'1.trans hq1,
      by filter_upwards [hBp, hBq] with x hx hy using And.intro hx hy,
      ae_of_all _ fun _ => rfl⟩
  refine ⟨k, hk, hfeas.1, hfeas.2.1, hfeas.2.2, ?_⟩
  intro f hf hfP hfQ e he hE
  have habs (g : ℝ → ℝ) {R : Measure ℝ}
      (hb' : ∀ᵐ x ∂R, (lo : ℝ) ≤ g x ∧ g x ≤ (hi : ℝ)) :
      ∀ᵐ x ∂R, |g x| ≤ (hi : ℝ) := by
    filter_upwards [hb'] with x hx
    simpa only [abs_of_nonneg ((NNReal.coe_nonneg lo).trans hx.1)] using hx.2
  have hkp := integrable_bounded_weight hp' hfQ (habs p' hBp)
  have hkq := integrable_bounded_weight hq' hfQ (habs q' hBq)
  have hkIdentity :
      (∫ y, k y * f y ∂Q) = ∫ z : ℝ × ℝ, h z.1 * f z.2 ∂π := by
    have hcompQ : Integrable (fun z : ℝ × ℝ => f z.2) π := by
      apply (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).1
      rwa [hπ.2]
    have hlift :
        ∀ᵐ z : ℝ × ℝ ∂π, ((lo : ℝ) ≤ p z.1 ∧ p z.1 ≤ (hi : ℝ)) ∧
          ((lo : ℝ) ≤ q z.1 ∧ q z.1 ≤ (hi : ℝ)) := by
      have hmeas : MeasurableSet {x | ((lo : ℝ) ≤ p x ∧ p x ≤ (hi : ℝ)) ∧
          ((lo : ℝ) ≤ q x ∧ q x ≤ (hi : ℝ))} :=
        ((measurableSet_le measurable_const hp).inter (measurableSet_le hp measurable_const)).inter
          ((measurableSet_le measurable_const hq).inter (measurableSet_le hq measurable_const))
      apply (ae_map_iff measurable_fst.aemeasurable hmeas).mp
      rwa [hπ.1]
    have hP : Integrable (fun z : ℝ × ℝ => p z.1 * f z.2) π :=
      integrable_bounded_weight (hp.comp measurable_fst) hcompQ
        (by filter_upwards [hlift] with z hz using
          (abs_of_nonneg ((NNReal.coe_nonneg lo).trans hz.1.1)).trans_le hz.1.2)
    have hQ : Integrable (fun z : ℝ × ℝ => q z.1 * f z.2) π :=
      integrable_bounded_weight (hq.comp measurable_fst) hcompQ
        (by filter_upwards [hlift] with z hz using
          (abs_of_nonneg ((NNReal.coe_nonneg lo).trans hz.2.1)).trans_le hz.2.2)
    have hMeasDiff : MeasurableSet {x | p x - q x = h x} :=
      measurableSet_eq_fun (hp.sub hq) hm
    have hdiffLift := (ae_map_iff measurable_fst.aemeasurable hMeasDiff).mp (hπ.1.symm ▸ hdiff)
    simp only [k, sub_mul]
    rw [integral_sub hkp hkq, hp'T f hf, hq'T f hf, ← integral_sub hP hQ]
    apply integral_congr_ae
    filter_upwards [hdiffLift] with z hz
    rw [← sub_mul, hz]
  have hOld : (∫ x, h x * f x ∂P) = ∫ z : ℝ × ℝ, h z.1 * f z.1 ∂π := by
    rw [← hπ.1]
    exact integral_map (μ := π) (f := fun x : ℝ => h x * f x)
      measurable_fst.aemeasurable (hm.mul hf).aestronglyMeasurable
  have hHi : Integrable h P := Integrable.of_bound hm.aestronglyMeasurable _ (by
    simpa only [Real.norm_eq_abs] using hcap)
  have hH : Integrable (fun z : ℝ × ℝ => h z.1) π := by
    apply (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).1
    rwa [hπ.1]
  have hTV : (∫ z : ℝ × ℝ, |h z.1| ∂π) ≤ 2 * min (1 - (lo : ℝ)) ((hi : ℝ) - 1) := by
    have hmap := integral_map (μ := π) (f := fun x : ℝ => |h x|)
      measurable_fst.aemeasurable (continuous_abs.measurable.comp hm).aestronglyMeasurable
    change (∫ x, |h x| ∂π.map Prod.fst) = ∫ z : ℝ × ℝ, |h z.1| ∂π at hmap
    rw [← hmap, hπ.1, integral_abs_eq_twice_positive hHi h0]
    linarith
  have hCalcP : Integrable (fun z : ℝ × ℝ => h z.1 * f z.1) π := by
    have hmProduct : Measurable (fun x => h x * f x) := hm.mul hf
    apply (integrable_map_measure hmProduct.aestronglyMeasurable
      measurable_fst.aemeasurable).1
    rw [hπ.1]
    exact integrable_bounded_weight hm hfP hcap
  have hCalcQ : Integrable (fun z : ℝ × ℝ => h z.1 * f z.2) π := by
    have hcompQ : Integrable (fun z : ℝ × ℝ => f z.2) π := by
      apply (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).1
      rwa [hπ.2]
    have hset : MeasurableSet {x | |h x| ≤ (hi : ℝ) - (lo : ℝ)} :=
      measurableSet_le (continuous_abs.measurable.comp hm) measurable_const
    have hcapπ := (ae_map_iff measurable_fst.aemeasurable hset).mp (hπ.1.symm ▸ hcap)
    exact integrable_bounded_weight (hm.comp measurable_fst) hcompQ hcapπ
  rw [hOld, hkIdentity, ← integral_sub hCalcP hCalcQ]
  simp_rw [← mul_sub]
  simpa only [one_mul, mul_one] using weighted_test_error π h f zero_le_one he hH
    hTV (by simpa only [one_mul] using hE)
    (by
      simp_rw [mul_sub]
      exact hCalcP.sub hCalcQ)

private theorem compact_quantile_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {A ε t : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hsupp : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) A)
    (hCDF : ∀ x ∈ Icc (0 : ℝ) A, |μ.real (Iic x) - x / A| ≤ ε) :
    |μ.quantile t - A * t| ≤ A * ε := by
  have htop : μ.real (Iic A) = 1 := by
    have hae : Iic A =ᵐ[μ] (univ : Set ℝ) := hsupp.mono (fun x hx => by simp [hx.2])
    simp [Measure.real, measure_congr hae]
  have hneg : ∀ v < 0, μ.real (Iic v) = 0 := by
    intro v hv
    have hae : Iic v =ᵐ[μ] (∅ : Set ℝ) :=
      hsupp.mono (fun x hx => by simp [not_le_of_gt (hv.trans_le hx.1)])
    simp [Measure.real, measure_congr hae]
  let q := μ.quantile t
  have hrank : ∀ x, q ≤ x ↔ t ≤ μ.real (Iic x) := fun x => Measure.quantile_le_iff ht
  have hqA : q ≤ A := (hrank A).2 (htop ▸ ht.2.le)
  have hq0 : 0 ≤ q := by
    by_contra! hb
    have hn := (hrank q).1 le_rfl
    rw [hneg q hb] at hn
    exact (not_le_of_gt ht.1) hn
  have hq := (abs_le.mp (hCDF q ⟨hq0, hqA⟩)).2
  have hlow : A * t - A * ε ≤ q := by
    have h := (le_div_iff₀ hA).1 (show t - ε ≤ q / A by
      linarith [(hrank q).1 le_rfl, hq])
    convert h using 1
    ring
  have hupp : q ≤ A * t + A * ε := by
    let z := A * t + A * ε
    by_cases hzA : z ≤ A
    · apply (hrank z).2
      have hz0 : 0 ≤ z := add_nonneg (mul_nonneg hA.le ht.1.le) (mul_nonneg hA.le hε)
      have hc := (abs_le.mp (hCDF z ⟨hz0, hzA⟩)).1
      have hz : z / A = t + ε := by
        dsimp [z]
        field_simp [hA.ne']
      linarith
    · exact hqA.trans (le_of_lt (lt_of_not_ge hzA))
  exact abs_le.mpr ⟨by linarith, by linarith⟩


noncomputable section

private def rankLaw : Measure ℝ := volume.restrict (Ioo 0 1)

private def compactUniform (A : ℝ) : Measure ℝ := rankLaw.map (fun t => A * t)

private theorem compact_coupling (μ : Measure ℝ) [IsProbabilityMeasure μ] {A ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) (hsupp : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) A)
    (hCDF : ∀ x ∈ Icc (0 : ℝ) A, |μ.real (Iic x) - x / A| ≤ ε) :
    ∃ π : Measure (ℝ × ℝ),
      CostTransport.IsCoupling π μ (compactUniform A) ∧
      ∀ᵐ z : ℝ × ℝ ∂π, |z.1 - z.2| ≤ A * ε := by
  let coords (t : ℝ) : ℝ × ℝ := (μ.quantile t, A * t)
  let π := rankLaw.map coords
  have hq : AEMeasurable (μ.quantile) rankLaw := Measure.aemeasurable_quantile_restrict_Ioo
  have hscale : Measurable (fun t : ℝ => A * t) := measurable_const.mul measurable_id
  have hcoords : AEMeasurable coords rankLaw := hq.prodMk hscale.aemeasurable
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · change (rankLaw.map coords).map Prod.fst = μ
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hcoords]
    exact Measure.map_quantile_volume_Ioo
  · change (rankLaw.map coords).map Prod.snd = compactUniform A
    exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hcoords
  · have hm : MeasurableSet {z : ℝ × ℝ | |z.1 - z.2| ≤ A * ε} :=
      measurableSet_le (by fun_prop) measurable_const
    apply (ae_map_iff hcoords hm).2
    exact (ae_restrict_mem measurableSet_Ioo).mono
      (fun t ht => compact_quantile_bound μ hA hε ht hsupp hCDF)

private theorem compactUniform_eq {A : ℝ} (hA : 0 < A) :
    compactUniform A =
      ENNReal.ofReal (A⁻¹) • volume.restrict (Icc 0 A) := by
  have hscale : Measurable (fun t : ℝ => A * t) := measurable_const.mul measurable_id
  have hpre : (fun t : ℝ => A * t) ⁻¹' Ioo 0 A = Ioo 0 1 := by
    ext t
    change (0 < A * t ∧ A * t < A) ↔ (0 < t ∧ t < 1)
    conv_lhs => rw [← mul_zero A]
    have heq : A * t < A ↔ t < 1 := by
      nth_rw 2 [← mul_one A]
      exact mul_lt_mul_iff_right₀ hA
    rw [mul_lt_mul_iff_right₀ hA, heq]
  rw [compactUniform, rankLaw, ← hpre, ← Measure.restrict_map hscale measurableSet_Ioo,
    Real.map_volume_mul_left hA.ne', Measure.restrict_smul,
    abs_of_nonneg (inv_nonneg.mpr hA.le), Measure.restrict_congr_set Ioo_ae_eq_Icc]

private theorem compactUniform_probability (A : ℝ) : IsProbabilityMeasure (compactUniform A) := by
  refine ⟨?_⟩
  have hscale : Measurable (fun t : ℝ => A * t) := measurable_const.mul measurable_id
  rw [compactUniform, Measure.map_apply hscale MeasurableSet.univ, preimage_univ, rankLaw,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  norm_num

private theorem reversed_coupling (π : Measure (ℝ × ℝ)) {P Q : Measure ℝ}
    {δ : ℝ} (hπ : CostTransport.IsCoupling π P Q)
    (hd : ∀ᵐ z : ℝ × ℝ ∂π, |z.1 - z.2| ≤ δ) :
    CostTransport.IsCoupling (π.map Prod.swap) Q P ∧
      ∀ᵐ z : ℝ × ℝ ∂π.map Prod.swap, |z.1 - z.2| ≤ δ := by
  have hswap : Measurable (Prod.swap : ℝ × ℝ → ℝ × ℝ) := measurable_swap
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hswap]
    exact hπ.2
  · rw [Measure.map_map measurable_snd hswap]
    exact hπ.1
  · have hset : MeasurableSet {z : ℝ × ℝ | |z.1 - z.2| ≤ δ} :=
      measurableSet_le (by fun_prop) measurable_const
    apply (ae_map_iff hswap.aemeasurable hset).2
    exact hd.mono fun z hz => by simpa [abs_sub_comm] using hz

private theorem compactUniform_ae_mem {A : ℝ} (hA : 0 < A) :
    ∀ᵐ x ∂compactUniform A, x ∈ Icc (0 : ℝ) A := by
  have hm : Measurable (fun t : ℝ => A * t) := measurable_const.mul measurable_id
  apply (ae_map_iff hm.aemeasurable measurableSet_Icc).2
  exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
    ⟨mul_nonneg hA.le ht.1.le, by
      simpa using mul_le_mul_of_nonneg_left ht.2.le hA.le⟩

/-- A single feasible profile on the other carrier controls every Lipschitz test.
The CDF bound uses closed rays, so it also applies to reference measures with atoms. -/
theorem exists_feasible_transfer_of_uniform_cdf_error
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {A ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) (hsupp : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) A)
    (hCDF : ∀ x ∈ Icc (0 : ℝ) A, |μ.real (Iic x) - x / A| ≤ ε)
    (P Q : Measure ℝ)
    (hPQ : (P = μ ∧ Q = ENNReal.ofReal (A⁻¹) • volume.restrict (Icc 0 A)) ∨
      (P = ENNReal.ofReal (A⁻¹) • volume.restrict (Icc 0 A) ∧ Q = μ))
    (h : ℝ → ℝ) (hm : Measurable h) (lo hi : ℝ≥0)
    (h0 : ∫ x, h x ∂P = 0) (hcap : ∀ᵐ x ∂P, |h x| ≤ (hi : ℝ) - (lo : ℝ))
    (hpos : (∫ x, max (h x) 0 ∂P) ≤ min (1 - (lo : ℝ)) ((hi : ℝ) - 1)) :
    ∃ k : ℝ → ℝ, Measurable k ∧ (∫ x, k x ∂Q) = 0 ∧
      (∀ᵐ x ∂Q, |k x| ≤ (hi : ℝ) - (lo : ℝ)) ∧
      (∫ x, max (k x) 0 ∂Q) ≤ min (1 - (lo : ℝ)) ((hi : ℝ) - 1) ∧
      ∀ (f : ℝ → ℝ), ∀ L ≥ 0,
        (∀ x ∈ Icc (0 : ℝ) A, ∀ y ∈ Icc (0 : ℝ) A, |f x - f y| ≤ L * |x - y|) →
        |(∫ x, h x * f x ∂P) - ∫ y, k y * f y ∂Q| ≤
          2 * min (1 - (lo : ℝ)) ((hi : ℝ) - 1) * L * A * ε := by
  obtain ⟨π₀, hπ₀, hd₀⟩ := compact_coupling μ hA hε hsupp hCDF
  have hsU := compactUniform_ae_mem hA
  rw [← compactUniform_eq hA] at hPQ
  let : IsProbabilityMeasure P := by
    rcases hPQ with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · infer_instance
    · exact compactUniform_probability A
  let : IsProbabilityMeasure Q := by
    rcases hPQ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact compactUniform_probability A
    · infer_instance
  have hcoupling : ∃ π : Measure (ℝ × ℝ),
      CostTransport.IsCoupling π P Q ∧ (∀ᵐ z : ℝ × ℝ ∂π, |z.1 - z.2| ≤ A * ε) ∧
        (∀ᵐ x ∂P, x ∈ Icc (0 : ℝ) A) ∧ (∀ᵐ x ∂Q, x ∈ Icc (0 : ℝ) A) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨π₀, hπ₀, hd₀, hsupp, hsU⟩
    · obtain ⟨hr, hrd⟩ := reversed_coupling π₀ hπ₀ hd₀
      exact ⟨π₀.map Prod.swap, hr, hrd, hsU, hsupp⟩
  obtain ⟨π, hπ, hdist, hPs, hQs⟩ := hcoupling
  obtain ⟨k, hk, hkzero, hkcap, hkpos, htrans⟩ := transfer_feasible π P Q hπ h hm lo hi h0 hcap hpos
  refine ⟨k, hk, hkzero, hkcap, hkpos, ?_⟩
  intro rawTest L hL rawLip
  let clamp (x : ℝ) := max (min x A) 0
  let f : ℝ → ℝ := rawTest ∘ clamp
  have clamp_mem (x : ℝ) : clamp x ∈ Icc 0 A := by
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) hA.le⟩
  have clamp_eq {x : ℝ} (hx : x ∈ Icc 0 A) : clamp x = x := by
    simp [clamp, min_eq_left hx.2, max_eq_left hx.1]
  have clamp_dist (x y : ℝ) : |clamp x - clamp y| ≤ |x - y| := by
    calc
      _ ≤ |min x A - min y A| := abs_max_sub_max_le_abs _ _ _
      _ ≤ _ := by simpa using abs_min_sub_min_le_max x A y A
  have fLip : LipschitzWith ⟨L, hL⟩ f := LipschitzWith.of_dist_le_mul (fun x y => by
    simp only [Real.dist_eq, f, Function.comp_apply]
    exact (rawLip _ (clamp_mem x) _ (clamp_mem y)).trans
      (mul_le_mul_of_nonneg_left (clamp_dist x y) hL))
  have hf : Measurable f := fLip.continuous.measurable
  have hLip (x : ℝ) (_ : x ∈ Icc 0 A) (y : ℝ) (_ : y ∈ Icc 0 A) :
      |f x - f y| ≤ L * |x - y| := by
    have hdist := fLip.dist_le_mul x y
    change dist (f x) (f y) ≤ L * dist x y at hdist
    simpa only [Real.dist_eq] using hdist
  have hIntP : (∫ x, h x * rawTest x ∂P) = ∫ x, h x * f x ∂P := by
    apply integral_congr_ae
    filter_upwards [hPs] with x hx using by simp [f, clamp_eq hx]
  have hIntQ : (∫ y, k y * rawTest y ∂Q) = ∫ y, k y * f y ∂Q := by
    apply integral_congr_ae
    filter_upwards [hQs] with y hy using by simp [f, clamp_eq hy]
  rw [hIntP, hIntQ]
  have h0mem : (0 : ℝ) ∈ Icc 0 A := ⟨le_rfl, hA.le⟩
  have fInt (R : Measure ℝ) [IsFiniteMeasure R] (hRs : ∀ᵐ x ∂R, x ∈ Icc (0 : ℝ) A) :
      Integrable f R := by
    apply Integrable.of_bound hf.aestronglyMeasurable (|f 0| + L * A)
    filter_upwards [hRs] with x hx
    have hfx : |f x - f 0| ≤ L * x := by
      simpa [abs_of_nonneg hx.1] using hLip x hx 0 h0mem
    rw [Real.norm_eq_abs, ← sub_add_cancel (f x) (f 0)]
    exact (abs_add_le _ _).trans
      (add_le_add (hfx.trans (mul_le_mul_of_nonneg_left hx.2 hL)) le_rfl |>.trans_eq (by ring))
  have hPsπ := (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1 (hπ.1.symm ▸ hPs)
  have hQsπ := (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).1 (hπ.2.symm ▸ hQs)
  have hfπ : ∀ᵐ z : ℝ × ℝ ∂π, |f z.1 - f z.2| ≤ L * (A * ε) := by
    filter_upwards [hPsπ, hQsπ, hdist] with z hz1 hz2 hzd
    exact (hLip z.1 hz1 z.2 hz2).trans (mul_le_mul_of_nonneg_left hzd hL)
  convert htrans f hf (fInt P hPs) (fInt Q hQs) (mul_nonneg hL (mul_nonneg hA.le hε)) hfπ
    using 1
  ring

end

end CostTransport.CompactSignedProfileTransfer
