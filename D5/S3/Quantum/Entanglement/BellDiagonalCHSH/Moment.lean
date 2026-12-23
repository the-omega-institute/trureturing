/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Moment
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/Moment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact projected-area mean of the squared Bell-diagonal CHSH half-score. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution
import Mathlib.MeasureTheory.Integral.Prod

/-! The squared CHSH half-score averaged over a nondegenerate corner chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory
open scoped ENNReal

private theorem integral_slice_score_sq (c : ℝ) :
    (∫ p in slice c, (score c p)^2 ∂volume) =
      6 * ∫ p in ordered c, (score c p)^2 ∂volume := by
  let f := fun p => (score c p)^2
  have hf : Continuous f := (continuous_score c).pow 2
  have hmap : Measure.map f (volume.restrict (slice c)) =
      (6 : ℝ≥0∞) • Measure.map f (volume.restrict (ordered c)) := by
    ext S hS
    rw [Measure.smul_apply, Measure.map_apply hf.measurable hS,
      Measure.map_apply hf.measurable hS, Measure.restrict_apply (hf.measurable hS),
      Measure.restrict_apply (hf.measurable hS), inter_comm (f ⁻¹' S) (slice c),
      inter_comm (f ⁻¹' S) (ordered c)]
    exact volume_slice_inter c (hf.measurable hS) (fun j p => by
      change (score c (permute c j p))^2 ∈ S ↔ (score c p)^2 ∈ S
      unfold score
      rw [permute_score])
  have hleft := integral_map (μ := volume.restrict (slice c)) hf.measurable.aemeasurable
    (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable
  have hright := integral_map (μ := volume.restrict (ordered c)) hf.measurable.aemeasurable
    (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable
  rw [← hleft, ← hright, hmap, integral_smul_measure]
  norm_num [smul_eq_mul]

private theorem integral_ordered_score_sq {c : ℝ} (hc : 0 ≤ c) :
    (∫ p in ordered c, (score c p)^2 ∂volume) =
      ∫ p in triangle (lower c) (right c) 3, p.1^2 + p.2^2 ∂volume := by
  have hrot : Continuous rotate := by unfold rotate; fun_prop
  have hmap : Measure.map rotate (volume.restrict (ordered c)) =
      volume.restrict (triangle (lower c) (right c) 3) := by
    ext S hS
    rw [Measure.map_apply hrot.measurable hS, Measure.restrict_apply (hrot.measurable hS),
      Measure.restrict_apply hS, ← volume_rotate (rotate ⁻¹' S ∩ ordered c),
      image_inter rotate_involutive.injective, image_preimage_eq_inter_range,
      rotate_involutive.surjective.range_eq, inter_univ, image_ordered]
  rw [← hmap, integral_map hrot.measurable.aemeasurable (by fun_prop)]
  apply setIntegral_congr_fun (ordered_measurable c)
  intro p hp
  change (score c p)^2 = (rotate p).1^2 + (rotate p).2^2
  rw [score, Real.sq_sqrt (by rw [scoreSq_ordered hc hp]; positivity),
    scoreSq_ordered hc hp, rotate_score]

private theorem integral_radial_section (x h : ℝ) (hh : 0 ≤ h) :
    (∫ y in Icc 0 h, x^2 + y^2 ∂volume) = x^2*h + h^3/3 := by
  have hp : Continuous (fun y : ℝ => y^2) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_add (intervalIntegrable_const) (hp.intervalIntegrable 0 h),
    intervalIntegral.integral_const, integral_pow]
  simp
  ring

private theorem integral_radial_triangle {a b : ℝ} (hab : a ≤ b) :
    (∫ p in triangle a b 3, p.1^2 + p.2^2 ∂volume) =
      3/2 * a^2 * (b-a)^2 + 2*a*(b-a)^3 + 3*(b-a)^4 := by
  have hline : Continuous (fun x : ℝ => 3 * (x-a)) := by fun_prop
  have hm : MeasurableSet (triangle a b 3) := measurableSet_underGraph hline
  have hclosed : IsClosed (triangle a b 3) :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (hline.comp continuous_fst)))
  have hsub : triangle a b 3 ⊆ Icc a b ×ˢ Icc 0 (3*(b-a)) := by
    intro p hp
    obtain ⟨hx, hy, hz⟩ := hp
    exact ⟨hx, hy, hz.trans (by linarith [hx.2])⟩
  have hk : IsCompact (triangle a b 3) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1^2 + p.2^2) (triangle a b 3) :=
    (show Continuous (fun p : ℝ × ℝ => p.1^2 + p.2^2) by fun_prop).continuousOn.integrableOn_compact hk
  rw [← integral_indicator hm]
  change (∫ p, (triangle a b 3).indicator (fun q => q.1^2 + q.2^2) p
      ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod _ (hint.integrable_indicator hm)]
  have hsection (x : ℝ) :
      (∫ y : ℝ, (triangle a b 3).indicator (fun q => q.1^2 + q.2^2) (x,y)) =
        (Icc a b).indicator (fun u => 3*u^2*(u-a) + 9*(u-a)^3) x := by
    by_cases hx : x ∈ Icc a b
    · have he (y : ℝ) : (x,y) ∈ triangle a b 3 ↔ y ∈ Icc 0 (3*(x-a)) := by
        change (x ∈ Icc a b ∧ y ∈ Icc 0 (3*(x-a))) ↔ _
        simp [hx]
      rw [indicator_of_mem hx,
        show 3*x^2*(x-a) + 9*(x-a)^3 = x^2*(3*(x-a)) + (3*(x-a))^3/3 by ring,
        ← integral_radial_section x _]
      · rw [← integral_indicator measurableSet_Icc]
        congr 1
        funext y
        by_cases hy : y ∈ Icc 0 (3*(x-a))
        · rw [indicator_of_mem ((he y).mpr hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (fun hp => hy ((he y).mp hp)), indicator_of_notMem hy]
      · linarith [hx.1]
    · have he (y : ℝ) : (x,y) ∉ triangle a b 3 := fun h => hx h.1
      simp [indicator_of_notMem, hx, he]
  simp_rw [hsection]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  let primitive := fun x : ℝ => 3/2*a^2*(x-a)^2 + 2*a*(x-a)^3 + 3*(x-a)^4
  have hderiv (x : ℝ) : HasDerivAt primitive (3*x^2*(x-a) + 9*(x-a)^3) x := by
    have h : HasDerivAt (fun y : ℝ => y-a) 1 x := (hasDerivAt_id x).sub_const a
    convert (((h.pow 2).const_mul (3/2*a^2)).add
      ((h.pow 3).const_mul (2*a))).add ((h.pow 4).const_mul 3) using 1
    ring
  have hpoly : Continuous (fun x : ℝ => 3*x^2*(x-a) + 9*(x-a)^3) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hpoly.intervalIntegrable a b)]
  dsimp [primitive]
  ring

/-- The projected-area mean of the squared half-score. At `c = 0` the chart
describes a face and has positive projected area. -/
theorem score_second_moment {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    (∫ p in slice c, (score c p)^2 ∂volume) / volume.real (slice c) =
      (19*c^2 + 22*c + 13)/27 := by
  have hwidth := right_sub_lower c
  have hd : 0 < right c - lower c := by rw [hwidth]; positivity
  have harea : volume.real (slice c) = (1-c)^2/2 := by
    rw [measureReal_def, volume_slice hc', ENNReal.toReal_ofReal (by positivity)]
  rw [integral_slice_score_sq, integral_ordered_score_sq hc,
    integral_radial_triangle (sub_nonneg.mp hd.le), harea]
  have hs : (right c - lower c)^2 = (1-c)^2/18 := by
    rw [hwidth, div_pow, mul_pow, sqrt_two_sq]
    norm_num
  rw [show (1-c)^2 / 2 = 9 * (right c - lower c)^2 by rw [hs]; ring]
  have hmean : (6 * (3/2 * lower c^2 * (right c - lower c)^2 +
      2*lower c*(right c - lower c)^3 + 3*(right c - lower c)^4)) /
      (9 * (right c - lower c)^2) =
        lower c^2 + 4/3*lower c*(right c - lower c) + 2*(right c - lower c)^2 := by
    field_simp [hd.ne']
    ring
  rw [hmean, hs]
  have hcross : lower c * (right c - lower c) = (1+2*c)*(1-c)/9 := by
    rw [hwidth, lower]
    have hr : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hr]
    ring
  rw [mul_assoc, hcross, lower, div_pow, mul_pow, sqrt_two_sq]
  ring

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
