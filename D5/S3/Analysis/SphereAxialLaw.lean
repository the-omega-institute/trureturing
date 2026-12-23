/- GID: D5/S3/Analysis/SphereAxialLaw
   generality: G
   mirror-B: D5/B/S3/Analysis/SphereAxialLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Constructions.HaarToSphere]
   utility: none
   digest: Axial projection of the normalized Euclidean two-sphere gives constant interval density. -/

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The axial projection of normalized Euclidean surface measure in dimension three. -/

open Set MeasureTheory Metric
open scoped ENNReal Real InnerProductSpace Pointwise
namespace D5.S3.Analysis.SphereAxialLaw

noncomputable section
set_option autoImplicit false

private abbrev Space := WithLp 2 (ℝ × ℂ)
private abbrev Sphere := sphere (0 : Space) 1
private def axial (p : Space) : ℝ := (WithLp.ofLp p).1

private theorem axial_measurable : Measurable axial :=
  measurable_fst.comp (WithLp.volume_preserving_ofLp ℝ ℂ).measurable

private theorem norm_sq (p : Space) :
    ‖p‖ ^ 2 = axial p ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 := by
  simpa [axial, Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 p

private def radius (z ρ : ℝ) : ℝ := √(z ^ 2 + ρ ^ 2)

private theorem radius_image (z : ℝ) : radius z '' Ioi 0 = Ioi |z| := by
  ext r
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hρ' : 0 < ρ := hρ
    have hs : radius z ρ ^ 2 = z ^ 2 + ρ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hr : 0 ≤ radius z ρ := Real.sqrt_nonneg _
    have hz : 0 ≤ |z| := abs_nonneg z
    have hz' : |z| ^ 2 = z ^ 2 := sq_abs z
    change |z| < radius z ρ
    nlinarith [sq_pos_of_pos hρ']
  · intro hr
    have hr' : |z| < r := hr
    have hpos : 0 ≤ r := (abs_nonneg z).trans hr'.le
    have hdiff : 0 < r ^ 2 - z ^ 2 := by
      have := sq_abs z
      nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < r + |z| by linarith [abs_nonneg z])]
    refine ⟨√(r ^ 2 - z ^ 2), Real.sqrt_pos.mpr hdiff, ?_⟩
    dsimp [radius]
    rw [Real.sq_sqrt hdiff.le, show z ^ 2 + (r ^ 2 - z ^ 2) = r ^ 2 by ring,
      Real.sqrt_sq hpos]

private theorem radius_injOn (z : ℝ) : InjOn (radius z) (Ioi 0) := by
  intro ρ hρ σ hσ h
  change 0 < ρ at hρ
  change 0 < σ at hσ
  have h₁ : radius z ρ ^ 2 = z ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  have h₂ : radius z σ ^ 2 = z ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  rw [h] at h₁
  nlinarith

private theorem radius_deriv (z ρ : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (radius z) (ρ / radius z ρ) ρ := by
  have hd : HasDerivAt (fun t : ℝ => z ^ 2 + t ^ 2) (2 * ρ) ρ := by
    convert (hasDerivAt_const ρ (z ^ 2)).add ((hasDerivAt_id ρ).pow 2) using 1
    · rfl
    · simp
  have hp : 0 < z ^ 2 + ρ ^ 2 := by positivity
  have hvalue : 2 * ρ / (2 * √(z ^ 2 + ρ ^ 2)) = ρ / radius z ρ := by
    unfold radius
    exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
  rw [← hvalue]
  exact hd.sqrt hp.ne'

private def withinBall (g : ℝ → ℝ≥0∞) (z r : ℝ) : ℝ≥0∞ :=
  if r < 1 then g (z / r) else 0

private theorem cylindrical_integral (g : ℝ → ℝ≥0∞) (z : ℝ) :
    (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * withinBall g z (radius z ρ)) =
      ∫⁻ r in Ioo |z| 1, ENNReal.ofReal r * g (z / r) := by
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul (f := radius z)
    (f' := fun ρ => ρ / radius z ρ) measurableSet_Ioi
    (fun ρ hρ => (radius_deriv z ρ hρ).hasDerivWithinAt)
    (radius_injOn z) (fun r => ENNReal.ofReal r * withinBall g z r)
  rw [radius_image] at hchange
  calc
    _ = ∫⁻ r in Ioi |z|, ENNReal.ofReal r * withinBall g z r := by
      rw [hchange]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro ρ hρ
      change 0 < ρ at hρ
      have hpos : 0 < radius z ρ := Real.sqrt_pos.mpr (by positivity)
      dsimp
      rw [abs_of_pos (div_pos hρ hpos), ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hρ.le hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    _ = _ := by
      simp only [withinBall, mul_ite, mul_zero]
      change (∫⁻ r in Ioi |z|, (Iio (1 : ℝ)).indicator
          (fun r => ENNReal.ofReal r * g (z / r)) r) = _
      rw [setLIntegral_indicator measurableSet_Iio]
      rw [inter_comm]
      rfl

private theorem plane_integral (g : ℝ → ℝ≥0∞) (hg : Measurable g) (z : ℝ) :
    (∫⁻ w : ℂ, withinBall g z (radius z ‖w‖)) =
      ENNReal.ofReal (2 * π) *
        ∫⁻ r in Ioo |z| 1, ENNReal.ofReal r * g (z / r) := by
  rw [← Complex.lintegral_comp_polarCoord_symm (fun w => withinBall g z (radius z ‖w‖))]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
    ENNReal.ofReal p.1 * withinBall g z (radius z ‖Complex.polarCoord.symm p‖)) := by
    have hcont : Continuous (fun p : ℝ × ℝ => radius z |p.1|) := by
      unfold radius
      fun_prop
    simp only [Complex.norm_polarCoord_symm, withinBall]
    exact (measurable_fst.ennreal_ofReal).mul
      ((hg.comp (measurable_const.div hcont.measurable)).ite
        (measurableSet_lt hcont.measurable measurable_const) measurable_const)
  change (∫⁻ p : ℝ × ℝ in (Ioi (0 : ℝ) ×ˢ Ioo (-π) π),
    ENNReal.ofReal p.1 * withinBall g z (radius z ‖Complex.polarCoord.symm p‖)
      ∂(volume : Measure ℝ).prod (volume : Measure ℝ)) = _
  rw [setLIntegral_prod _ hmeas.aemeasurable, ← cylindrical_integral]
  calc
    _ = ∫⁻ ρ in Ioi (0 : ℝ),
          (ENNReal.ofReal ρ * withinBall g z (radius z ρ)) * ENNReal.ofReal (2 * π) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro ρ hρ
      simp [abs_of_pos (show 0 < ρ from hρ), Real.volume_Ioo, sub_eq_add_neg,
        two_mul]
    _ = _ := by
      rw [lintegral_mul_const]
      · rw [mul_comm]
      · have hcont : Continuous (radius z) := by
          unfold radius
          fun_prop
        exact measurable_id.ennreal_ofReal.mul
          ((hg.comp (measurable_const.div hcont.measurable)).ite
            (measurableSet_lt hcont.measurable measurable_const) measurable_const)

private theorem band_integral (g : ℝ → ℝ≥0∞) (hg : Measurable g) (r : ℝ) (hr : 0 < r) :
    (∫⁻ z in Ioo (-r) r, ENNReal.ofReal r * g (z / r)) =
      ENNReal.ofReal (r ^ 2) * ∫⁻ z in Ioo (-1 : ℝ) 1, g z := by
  have himage : (fun z : ℝ => r * z) '' Ioo (-1 : ℝ) 1 = Ioo (-r) r := by
    simpa only [← Set.image_smul, smul_eq_mul, mul_neg, mul_one] using (LinearOrderedField.smul_Ioo (r := r) (a := (-1 : ℝ)) (b := 1) hr)
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul
    (f' := fun _ => r) measurableSet_Ioo
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul r).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ hr.ne' h)]
  simp only [abs_of_pos hr, mul_div_cancel_left₀ _ hr.ne', ← mul_assoc,
    ← ENNReal.ofReal_mul hr.le, ← pow_two]
  rw [lintegral_const_mul _ hg]

private theorem cylinder_swap (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : ℝ, ∫⁻ r in Ioo |z| 1, ENNReal.ofReal r * g (z / r)) =
      ENNReal.ofReal (1 / 3 : ℝ) * ∫⁻ z in Ioo (-1 : ℝ) 1, g z := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    if |p.1| < p.2 ∧ p.2 < 1 then ENNReal.ofReal p.2 * g (p.1 / p.2) else 0
  have hm : Measurable F :=
    ((measurable_snd.ennreal_ofReal).mul (hg.comp (measurable_fst.div measurable_snd))).ite
      ((measurableSet_lt (continuous_abs.comp continuous_fst).measurable measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)) measurable_const
  calc
    _ = ∫⁻ p, F p ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
      rw [lintegral_prod _ hm.aemeasurable]
      apply lintegral_congr
      intro z
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro r
      simp [F, Set.indicator]
    _ = ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (-r) r, ENNReal.ofReal r * g (z / r) := by
      rw [lintegral_prod_symm' _ hm]
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro r
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hr, ← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro z
        simp [F, hr.2, Set.indicator, abs_lt]
      · rw [indicator_of_notMem hr]
        have hzero : ∀ z : ℝ, F (z, r) = 0 := by
          intro z
          have hz : ¬ (|z| < r ∧ r < 1) := fun h => hr ⟨(abs_nonneg z).trans_lt h.1, h.2⟩
          simp [F, hz]
        simp [hzero]
    _ = _ := by
      have hband : (∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (-r) r,
          ENNReal.ofReal r * g (z / r)) = ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r ^ 2) * ∫⁻ z in Ioo (-1 : ℝ) 1, g z :=
        setLIntegral_congr_fun measurableSet_Ioo (fun r hr => band_integral g hg r hr.1)
      rw [hband]
      rw [lintegral_mul_const _ (by fun_prop)]
      have hpow :
          (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) = ENNReal.ofReal (1 / 3 : ℝ) := by
        have h := Measure.volumeIoiPow_apply_Iio 2 (⟨1, by norm_num⟩ : Ioi (0 : ℝ))
        rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
          setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ => ENNReal.ofReal (r ^ 2)),
          image_subtype_val_Ioi_Iio] at h
        norm_num at h
        simpa using h
      rw [hpow]

private theorem cone_integral (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p : Space, withinBall g (axial p) ‖p‖) =
      ENNReal.ofReal (2 * π / 3) * ∫⁻ z in Ioo (-1 : ℝ) 1, g z := by
  let F : ℝ × ℂ → ℝ≥0∞ := fun p => withinBall g p.1 (radius p.1 ‖p.2‖)
  have hnorm : ∀ p : Space, ‖p‖ = radius (axial p) ‖(WithLp.ofLp p).2‖ := by
    intro p
    rw [radius, ← norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hm : Measurable F := by
    have hc : Continuous (fun p : ℝ × ℂ => radius p.1 ‖p.2‖) := by
      unfold radius
      fun_prop
    exact (hg.comp (measurable_fst.div hc.measurable)).ite
      (measurableSet_lt hc.measurable measurable_const) measurable_const
  have hmap := (WithLp.volume_preserving_ofLp ℝ ℂ).lintegral_comp hm
  calc
    _ = ∫⁻ p : Space, F (WithLp.ofLp p) := by
      apply lintegral_congr
      intro p
      rw [hnorm p]
      rfl
    _ = ∫⁻ p, F p := hmap
    _ = _ := ?_
  change (∫⁻ p, F p ∂(volume : Measure ℝ).prod (volume : Measure ℂ)) = _
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [F, plane_integral g hg]
  rw [lintegral_const_mul, cylinder_swap g hg, ← mul_assoc, ← ENNReal.ofReal_mul]
  · congr 2
    ring
  · positivity
  · have hmeas : Measurable (fun p : ℝ × ℝ =>
        (Ioo |p.1| 1).indicator (fun r => ENNReal.ofReal r * g (p.1 / r)) p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2 ∧ p.2 < 1} :=
        (measurableSet_lt (continuous_abs.comp continuous_fst).measurable measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)
      have hfun : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.2 * g (p.1 / p.2)) :=
        measurable_snd.ennreal_ofReal.mul (hg.comp (measurable_fst.div measurable_snd))
      convert hfun.indicator hset using 1
      funext p
      simp [Set.indicator]
    simp_rw [← lintegral_indicator measurableSet_Ioo]
    exact hmeas.lintegral_prod_right'

private theorem sphere_product (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p : Space, withinBall g (axial p) ‖p‖) =
      ENNReal.ofReal (1 / 3 : ℝ) * ∫⁻ θ : Sphere, g (axial θ.1)
        ∂(volume : Measure Space).toSphere := by
  let μ : Measure Space := volume
  let H := homeomorphUnitSphereProd Space
  let F : Space → ℝ≥0∞ := fun p => withinBall g (axial p) ‖p‖
  have hdim : Module.finrank ℝ Space = 3 := by
    calc
      _ = Module.finrank ℝ (ℝ × ℂ) := (WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq
      _ = 3 := by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  have hball : (∫⁻ p : Space, F p ∂μ) =
      ∫⁻ p : ({0}ᶜ : Set Space), F p.1 ∂μ.comap Subtype.val := by
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : Space)).compl,
      restrict_compl_singleton]
  have hpolar := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hpolar
  change MeasurePreserving H (μ.comap Subtype.val)
    (μ.toSphere.prod (Measure.volumeIoiPow 2)) at hpolar
  have hnorm (x : Sphere × Ioi (0 : ℝ)) : ‖(H.symm x).1‖ = x.2.1 := by
    rw [homeomorphUnitSphereProd_symm_apply_coe, norm_smul,
      mem_sphere_zero_iff_norm.mp x.1.property, mul_one, Real.norm_eq_abs,
      abs_of_pos (show 0 < x.2.1 from x.2.property)]
  have hax (x : Sphere × Ioi (0 : ℝ)) : axial (H.symm x).1 / ‖(H.symm x).1‖ = axial x.1.1 := by
    rw [hnorm x, homeomorphUnitSphereProd_symm_apply_coe]
    change x.2.1 * axial x.1.1 / x.2.1 = axial x.1.1
    exact mul_div_cancel_left₀ _ (show 0 < x.2.1 from x.2.property).ne'
  have hsplit (x : Sphere × Ioi (0 : ℝ)) :
      F (H.symm x).1 = g (axial x.1.1) *
        (Iio (⟨1, by norm_num⟩ : Ioi (0 : ℝ))).indicator (fun _ => (1 : ℝ≥0∞)) x.2 := by
    unfold F withinBall
    rw [hax, hnorm]
    change (if (x.2 : ℝ) < 1 then _ else _) = _ * (if (x.2 : ℝ) < 1 then 1 else 0)
    split <;> simp
  have hmap := hpolar.lintegral_comp_emb H.measurableEmbedding (fun x => F (H.symm x).1)
  simp only [Homeomorph.symm_apply_apply] at hmap
  have hm : Measurable (fun θ : Sphere => g (axial θ.1)) :=
    hg.comp (axial_measurable.comp measurable_subtype_coe)
  change (∫⁻ p : Space, F p ∂μ) = _
  rw [hball, hmap]
  simp_rw [hsplit]
  rw [lintegral_prod_mul hm.aemeasurable
    (measurable_const.indicator measurableSet_Iio).aemeasurable,
    lintegral_indicator_const measurableSet_Iio, Measure.volumeIoiPow_apply_Iio]
  norm_num
  rw [mul_comm]

private theorem axial_surface :
    Measure.map (fun θ : Sphere => axial θ.1) (volume : Measure Space).toSphere =
      ENNReal.ofReal (2 * π) • (volume : Measure ℝ).restrict (Ioo (-1) 1) := by
  have ha : Measurable fun θ : Sphere => axial θ.1 :=
    axial_measurable.comp measurable_subtype_coe
  ext S hS
  let g : ℝ → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hS
  have h := (sphere_product g hg).symm.trans (cone_integral g hg)
  have hc : ENNReal.ofReal (1 / 3 : ℝ) ≠ 0 := by norm_num
  have hfinite : ENNReal.ofReal (1 / 3 : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hconst : ENNReal.ofReal (2 * π / 3) =
      ENNReal.ofReal (1 / 3 : ℝ) * ENNReal.ofReal (2 * π) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    congr 1
    ring
  rw [hconst, mul_assoc] at h
  have h' := (ENNReal.mul_right_inj hc hfinite).mp h
  rw [← lintegral_map hg ha] at h'
  rw [Measure.smul_apply, smul_eq_mul]
  simpa only [g, lintegral_indicator_const hS, Measure.restrict_apply hS, one_mul] using h'

private def axialUnit : Space := WithLp.toLp 2 (1, 0)
private theorem axialUnit_norm : ‖axialUnit‖ = 1 := by
  have h := norm_sq axialUnit
  have hzero : axial axialUnit = 1 := rfl
  have hc : (WithLp.ofLp axialUnit).2 = 0 := rfl
  rw [hzero, hc] at h
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at h
  nlinarith [norm_nonneg axialUnit]

private theorem axial_inner (p : Space) : axial p = ⟪axialUnit, p⟫_ℝ := by
  simp [axial, axialUnit, WithLp.prod_inner_apply]

private theorem rotate_surface (e : Space ≃ₗᵢ[ℝ] Space) :
    let es : Sphere → Sphere := fun x => ⟨e x.1, mem_sphere_zero_iff_norm.mpr
      (e.norm_map x.1 ▸ mem_sphere_zero_iff_norm.mp x.2)⟩
    Measure.map es (volume : Measure Space).toSphere = (volume : Measure Space).toSphere := by
  intro es
  have he : Measurable es := by
    apply Measurable.subtype_mk
    exact e.continuous.measurable.comp measurable_subtype_coe
  ext s hs
  rw [Measure.map_apply he hs, Measure.toSphere_apply' _ (he hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hS : MeasurableSet (Ioo (0 : ℝ) 1 • (Subtype.val '' s) : Set Space) := by
    let H := homeomorphUnitSphereProd Space
    let y : Ioi (0 : ℝ) := ⟨1, by norm_num⟩
    have haux := H.symm.measurableEmbedding.measurableSet_image' (hs.prod
      (measurableSet_Iio : MeasurableSet (Iio y)))
    have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' s) =
        Subtype.val '' (H.symm '' (s ×ˢ Iio y)) := by
      ext x
      constructor
      · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
        exact ⟨H.symm (θ, ⟨r, hr.1⟩), ⟨(θ, ⟨r, hr.1⟩), ⟨hθ, hr.2⟩, rfl⟩,
          homeomorphUnitSphereProd_symm_apply_coe Space _⟩
      · rintro ⟨_, ⟨⟨θ, r⟩, ⟨hθ, hr⟩, rfl⟩, rfl⟩
        exact ⟨r.1, ⟨r.2, hr⟩, θ.1, ⟨θ, hθ, rfl⟩,
          (homeomorphUnitSphereProd_symm_apply_coe Space (θ, r)).symm⟩
    exact hset ▸ (MeasurableEmbedding.subtype_coe
      (measurableSet_singleton (0 : Space)).compl).measurableSet_image' haux
  calc
    _ = (volume : Measure Space) (e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s))) := by
      congr 1
      ext x
      constructor
      · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, hx⟩
        exact ⟨t, ht, e z.1, ⟨es z, hz, rfl⟩, by
          change t • e z.1 = e x
          rw [← e.map_smul]
          exact congrArg e hx⟩
      · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, hx⟩
        let w : Sphere := ⟨e.symm z.1, mem_sphere_zero_iff_norm.mpr
          ((e.symm.norm_map z.1).trans (mem_sphere_zero_iff_norm.mp z.2))⟩
        have huw : es w = z := Subtype.ext (e.apply_symm_apply z.1)
        refine ⟨t, ht, w.1, ⟨w, ?_, rfl⟩, e.injective ?_⟩
        · change es w ∈ s
          rwa [huw]
        · change e (t • e.symm z.1) = e x
          simpa only [map_smul, LinearIsometryEquiv.apply_symm_apply] using hx
    _ = _ := e.measurePreserving.measure_preimage hS.nullMeasurableSet

/-- Projecting the surface law onto a unit axis gives constant interval density. -/
private theorem sphere_unit_axis_map (u : WithLp 2 (ℝ × ℂ)) (hu : ‖u‖ = 1) :
    Measure.map (fun x : sphere (0 : WithLp 2 (ℝ × ℂ)) 1 => ⟪u, x.1⟫_ℝ)
        ((ENNReal.ofReal (4 * π))⁻¹ • (volume : Measure (WithLp 2 (ℝ × ℂ))).toSphere) =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Ioo (-1) 1) := by
  let e : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ (u - axialUnit))ᗮ.reflection
  let es : Sphere → Sphere := fun x => ⟨e x.1, mem_sphere_zero_iff_norm.mpr
    ((e.norm_map x.1).trans (mem_sphere_zero_iff_norm.mp x.2))⟩
  have he : Measurable es := by
    apply Measurable.subtype_mk
    exact e.continuous.measurable.comp measurable_subtype_coe
  have hes : Measure.map es (volume : Measure Space).toSphere = (volume : Measure Space).toSphere :=
    rotate_surface e
  have heu : e u = axialUnit := Submodule.reflection_sub (hu.trans axialUnit_norm.symm)
  have hid : (fun x : Sphere => ⟪u, x.1⟫_ℝ) = (fun x : Sphere => axial x.1) ∘ es := by
    funext x
    change ⟪u, x.1⟫_ℝ = axial (e x.1)
    rw [axial_inner, ← heu, e.inner_map_map]
  have ha : Measurable (fun x : Sphere => axial x.1) :=
    axial_measurable.comp measurable_subtype_coe
  rw [hid, Measure.map_smul (ENNReal.ofReal (4 * π))⁻¹ (ha.comp he).aemeasurable,
    ← Measure.map_map ha he, hes, axial_surface, smul_smul]
  have h2 : ENNReal.ofReal (4 * π) = (2 : ℝ≥0∞) * ENNReal.ofReal (2 * π) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [h2, ENNReal.mul_inv, mul_assoc, ENNReal.inv_mul_cancel (by
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * π)).ne') ENNReal.ofReal_ne_top, mul_one]
  all_goals simp


/-- The pushforward of the uniform Euclidean surface law along a spatial covector. -/
noncomputable def axialLaw (q : WithLp 2 (ℝ × ℂ)) : Measure ℝ :=
  Measure.map (fun x : sphere (0 : WithLp 2 (ℝ × ℂ)) 1 => ⟪q, x.1⟫_ℝ)
    ((ENNReal.ofReal (4 * π))⁻¹ • (volume : Measure (WithLp 2 (ℝ × ℂ))).toSphere)

/-- The axial surface law has constant density (1/(2|q|)) on its interval. -/
theorem axialLaw_eq (q : WithLp 2 (ℝ × ℂ)) (hq : q ≠ 0) :
    axialLaw q = (ENNReal.ofReal (2 * ‖q‖))⁻¹ •
      (volume : Measure ℝ).restrict (Ioo (-‖q‖) ‖q‖) := by
  let r := ‖q‖
  have hr : 0 < r := norm_pos_iff.mpr hq
  let u : Space := r⁻¹ • q
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hq' : r • u = q := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hfun : (fun x : Sphere => ⟪q, x.1⟫_ℝ) =
      (fun z : ℝ => r * z) ∘ (fun x : Sphere => ⟪u, x.1⟫_ℝ) := by
    funext x
    rw [Function.comp_apply, ← real_inner_smul_left, hq']
  have hpre : (fun z : ℝ => r * z) ⁻¹' Ioo (-r) r = Ioo (-1) 1 := by
    ext x
    change (-r < r * x ∧ r * x < r) ↔ (-1 < x ∧ x < 1)
    constructor <;> intro h
    · constructor
      · by_contra! hx
        have hh := mul_le_mul_of_nonneg_left hx hr.le
        linarith [h.1]
      · by_contra! hx
        have hh := mul_le_mul_of_nonneg_left hx hr.le
        linarith [h.2]
    · constructor
      · have hh := mul_lt_mul_of_pos_left h.1 hr
        linarith
      · have hh := mul_lt_mul_of_pos_left h.2 hr
        linarith
  have hrestrict := (MeasurableEquiv.mulLeft₀ r hr.ne').restrict_map (volume : Measure ℝ)
    (Ioo (-r) r)
  change (Measure.map (fun z : ℝ => r * z) volume).restrict (Ioo (-r) r) =
    Measure.map (fun z : ℝ => r * z)
      (volume.restrict ((fun z : ℝ => r * z) ⁻¹' Ioo (-r) r)) at hrestrict
  rw [hpre, Real.map_volume_mul_left hr.ne', Measure.restrict_smul,
    abs_of_pos (inv_pos.mpr hr)] at hrestrict
  have hscale : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal r⁻¹ = (ENNReal.ofReal (2 * r))⁻¹ := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹), ← mul_inv,
      ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [axialLaw, hfun, ← Measure.map_map (by fun_prop) (by fun_prop), sphere_unit_axis_map u hu,
    Measure.map_smul _ (by fun_prop), ← hrestrict, smul_smul, hscale]


end

end D5.S3.Analysis.SphereAxialLaw
