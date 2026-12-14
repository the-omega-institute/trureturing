/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSublevelVolume
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSublevelVolume
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Relative volume of actual Hessian sublevels across moving-cap contact. -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection

/-! The volume of sublevels near the attained joint Hessian minimum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction QuarticDepthInfima
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactJointDirection
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

open private directionDet from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection

private theorem complex_slice_volume (height : ℝ) :
    volume {z : ℂ | ‖z‖^2 < height} =
      ENNReal.ofReal height * NNReal.pi := by
  have hset : {z : ℂ | ‖z‖^2 < height} = Metric.ball (0 : ℂ) (Real.sqrt height) := by
    ext z
    simpa only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      using (Real.lt_sqrt (norm_nonneg z) : ‖z‖ < √height ↔ ‖z‖^2 < height).symm
  rw [hset, Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg height),
    Real.sq_sqrt']
  by_cases h : 0 ≤ height
  · simp [max_eq_left h]
  · simp [max_eq_right (le_of_not_ge h), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]

private theorem angular_density_bounds (t b δ : ℝ) (hBound : |t*b| ≤ δ) (hδ : δ < 1) :
    1 ≤ 1/Real.sqrt (1-(t*b)^2) ∧
    1/Real.sqrt (1-(t*b)^2) ≤ 1/Real.sqrt (1-δ^2) := by
  have hδnonneg := (abs_nonneg (t*b)).trans hBound
  have hDifference := mul_nonneg (sub_nonneg.mpr hBound) (add_nonneg hδnonneg (abs_nonneg (t*b)))
  have hSq : (t*b)^2 ≤ δ^2 := by nlinarith only [hDifference, sq_abs (t*b)]
  have hPos : 0 < 1-δ^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hδ) (show 0 < 1+δ by linarith)]
  have htPos : 0 < 1-(t*b)^2 := by linarith
  have hUpper : Real.sqrt (1-(t*b)^2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1-(t*b)^2 ≤ 1 by linarith [sq_nonneg (t*b)])
  exact ⟨(le_div_iff₀ (Real.sqrt_pos.mpr htPos)).2 (by simpa using hUpper),
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hPos) (Real.sqrt_le_sqrt (by linarith))⟩

private theorem first_arc_image (t : ℝ) (ht : 0 < t) (s : Set ℝ)
    (hArc : ∀ b ∈ s, |t*b| < 1) :
    (fun b => Real.arcsin (t*b)) '' s =
      Ioc (-(Real.pi/2)) (Real.pi/2) ∩ (fun θ => Real.sin θ/t) ⁻¹' s := by
  ext θ
  constructor
  · rintro ⟨b,hb,rfl⟩
    have hb' := abs_lt.mp (hArc b hb)
    refine ⟨⟨Real.neg_pi_div_two_lt_arcsin.mpr hb'.1,
      (Real.arcsin_lt_pi_div_two.mpr hb'.2).le⟩, ?_⟩
    change Real.sin (Real.arcsin (t*b))/t ∈ s
    rw [Real.sin_arcsin hb'.1.le hb'.2.le]
    simpa [ht.ne'] using hb
  · rintro ⟨hθ,hb⟩
    refine ⟨Real.sin θ/t, hb, ?_⟩
    change Real.arcsin (t * (Real.sin θ / t)) = θ
    rw [show t*(Real.sin θ/t) = Real.sin θ by field_simp [ht.ne']]
    exact Real.arcsin_sin hθ.1.le hθ.2

private theorem two_arc_measure (t : ℝ) (ht : 0 < t) (s : Set ℝ) (hs : MeasurableSet s)
    (hArc : ∀ b ∈ s, |t*b| < 1) (hsymmetric : ∀ b, -b ∈ s ↔ b ∈ s) :
    volume (Ioc (-(Real.pi/2)) (3*Real.pi/2) ∩ (fun θ => Real.sin θ/t) ⁻¹' s) =
      2 * volume ((fun b => Real.arcsin (t*b)) '' s) := by
  let small (u v : ℝ) := Ioc u v ∩ (fun θ => Real.sin θ/t) ⁻¹' s
  have hPi := Real.pi_pos
  have hAngles :
      small (-(Real.pi/2)) (Real.pi/2) ∪ small (Real.pi/2) (3*Real.pi/2) =
        small (-(Real.pi/2)) (3*Real.pi/2) := by
    simp only [small, ← union_inter_distrib_right]
    rw [Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have hDisjoint : Disjoint (small (-(Real.pi/2)) (Real.pi/2)) (small (Real.pi/2) (3*Real.pi/2)) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact not_lt_of_ge hx.1.2 hy.1.1
  have hMeas : MeasurableSet (small (Real.pi/2) (3*Real.pi/2)) := by
    exact measurableSet_Ioc.inter ((Real.continuous_sin.div_const t).measurable hs)
  have hTranslate :
      (fun x => x+Real.pi) ⁻¹' small (Real.pi/2) (3*Real.pi/2) =
        small (-(Real.pi/2)) (Real.pi/2) := by
    ext x
    change ((Real.pi/2 < x+Real.pi ∧ x+Real.pi ≤ 3*Real.pi/2) ∧ Real.sin (x+Real.pi)/t ∈ s) ↔
      ((-(Real.pi/2) < x ∧ x ≤ Real.pi/2) ∧ Real.sin x/t ∈ s)
    rw [Real.sin_add_pi, neg_div, hsymmetric]
    exact and_congr_left' ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hSame : volume (small (Real.pi/2) (3*Real.pi/2)) =
       volume (small (-(Real.pi/2)) (Real.pi/2)) := by
    rw [← measure_preimage_add_right volume Real.pi (small (Real.pi/2) (3*Real.pi/2)),
      hTranslate]
  change volume (small (-(Real.pi/2)) (3*Real.pi/2)) = _
  rw [← hAngles, measure_union hDisjoint hMeas, hSame]
  have hImage := first_arc_image t ht s hArc
  change (fun b => Real.arcsin (t*b)) '' s = small (-(Real.pi/2)) (Real.pi/2) at hImage
  rw [hImage, two_mul]

private theorem arc_image_density (t : ℝ) (ht : 0 < t) (s : Set ℝ) (hs : MeasurableSet s)
    (hArc : ∀ x ∈ s, |t*x| < 1) :
    volume ((fun b => Real.arcsin (t*b)) '' s) =
      ∫⁻ b in s, ENNReal.ofReal (t / Real.sqrt (1 - (t*b)^2)) := by
  have hDeriv (x : ℝ) (hx : x ∈ s) :
      HasDerivWithinAt (fun b => Real.arcsin (t*b)) (t/Real.sqrt (1-(t*x)^2)) s x := by
    have hx' := abs_lt.mp (hArc x hx)
    have hInner : HasDerivAt (fun b : ℝ => t*b) t x := by
      simpa using (hasDerivAt_id x).const_mul t
    have hOuter := (Real.hasDerivAt_arcsin (ne_of_gt hx'.1) (ne_of_lt hx'.2)).comp x hInner
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, Function.comp_def]
      using hOuter.hasDerivWithinAt (s := s)
  have hInj : InjOn (fun b => Real.arcsin (t*b)) s := by
    intro x hx y hy hxy
    have hx' := (abs_lt.mp (hArc x hx))
    have hy' := (abs_lt.mp (hArc y hy))
    exact mul_left_cancel₀ ht.ne' ((Real.arcsin_inj hx'.1.le hx'.2.le hy'.1.le hy'.2.le).1 hxy)
  calc
    _ = ∫⁻ _ in (fun b => Real.arcsin (t*b)) '' s, (1 : ℝ≥0∞) := by simp
    _ = _ := by
      rw [lintegral_image_eq_lintegral_abs_deriv_mul hs hDeriv hInj]
      apply lintegral_congr
      intro x
      rw [mul_one, abs_of_nonneg (by positivity)]

private theorem depth_image_volume (t : ℝ) (s : Set (ℝ × ℝ)) :
    volume ((fun p : ℝ × ℝ => (1-t*(p.2+p.1), 1-t*(p.2-p.1))) '' s) =
      ENNReal.ofReal (2*t^2) * volume s := by
  let b := Module.Basis.finTwoProd ℝ
  let f := Matrix.toLin b b !![-t, -t; t, -t]
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hDet : LinearMap.det f = 2*t^2 := by
    rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b f = !![-t, -t; t, -t]
      from LinearMap.toMatrix_toLin b b _, Matrix.det_fin_two_of]
    ring
  have hF (p : ℝ × ℝ) : f p = (-t*(p.2+p.1), -t*(p.2-p.1)) := by
    have hh := LinearMap.toMatrix_mulVec_repr b b f p
    change Matrix.mulVec (LinearMap.toMatrix b b f) ![p.1,p.2] = ![(f p).1,(f p).2] at hh
    rw [show LinearMap.toMatrix b b f = !![-t, -t; t, -t] from LinearMap.toMatrix_toLin b b _] at hh
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    apply Prod.ext <;> dsimp <;> linarith only [h0,h1]
  have hSet :
      (fun p : ℝ × ℝ => (1-t*(p.2+p.1), 1-t*(p.2-p.1))) '' s =
        (fun q : ℝ × ℝ => (1,1)+q) '' (f '' s) := by
    rw [Set.image_image]
    congr 1
    funext x
    rw [hF]
    ext <;> dsimp <;> ring
  have hTranslation :
      ((fun q : ℝ × ℝ => (1,1)+q) ⁻¹' ((fun q : ℝ × ℝ => (1,1)+q) '' (f '' s))) = f '' s :=
    Set.preimage_image_eq _ (add_right_injective _)
  rw [hSet, ← measure_preimage_add volume (1,1), hTranslation,
    Measure.addHaar_image_linearMap, hDet, abs_of_nonneg (by positivity)]

private theorem angular_product_volume (t : ℝ) (ht : 0 < t) (s : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet s)
    (hArc : ∀ p ∈ s, |t*p.2| < 1) (hsymmetric : ∀ z b, (z,-b) ∈ s ↔ (z,b) ∈ s) :
    let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
    let unroll (p : (ℝ × ℝ) × ℝ) := (p.1, Real.sin p.2/t)
    let weighted := (volume : Measure ℝ).withDensity
      (fun b => ENNReal.ofReal (t / Real.sqrt (1-(t*b)^2)))
    (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles) (unroll ⁻¹' s) =
      2 * (volume : Measure (ℝ × ℝ)).prod weighted s := by
  intro angles unroll weighted
  have hunroll : Measurable unroll := by fun_prop
  rw [Measure.prod_apply (hunroll hs), Measure.prod_apply hs, ← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr
  intro z
  let sectionSet := Prod.mk z ⁻¹' s
  have hMeas : MeasurableSet sectionSet := measurable_prodMk_left hs
  have hSupport : ∀ b ∈ sectionSet, |t*b| < 1 := fun b hb => hArc (z,b) hb
  have hSign : ∀ b, -b ∈ sectionSet ↔ b ∈ sectionSet := hsymmetric z
  have hSection : Prod.mk z ⁻¹' (unroll ⁻¹' s) = (fun θ => Real.sin θ/t) ⁻¹' sectionSet := rfl
  rw [hSection, Measure.restrict_apply ((Real.continuous_sin.div_const t).measurable hMeas),
    inter_comm _ angles]
  rw [two_arc_measure t ht sectionSet hMeas hSupport hSign,
    arc_image_density t ht sectionSet hMeas hSupport]
  simp [sectionSet, weighted, withDensity_apply _ hMeas]

private theorem angular_product_bounds (t δ : ℝ) (ht : 0 ≤ t) (hδ : δ < 1) (s : Set ((ℝ × ℝ) × ℝ))
    (hs : MeasurableSet s) (hSupport : ∀ p ∈ s, |t*p.2| ≤ δ) :
    let weighted := (volume : Measure ℝ).withDensity
      (fun b => ENNReal.ofReal (t / Real.sqrt (1-(t*b)^2)))
    ENNReal.ofReal t * volume s ≤ (volume : Measure (ℝ × ℝ)).prod weighted s ∧
      (volume : Measure (ℝ × ℝ)).prod weighted s ≤
        ENNReal.ofReal (t / Real.sqrt (1-δ^2)) * volume s := by
  intro weighted
  rw [Measure.volume_eq_prod, Measure.prod_apply hs, Measure.prod_apply hs,
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp)]
  have hPoint (z : ℝ × ℝ) :
      ENNReal.ofReal t * volume (Prod.mk z ⁻¹' s) ≤ weighted (Prod.mk z ⁻¹' s) ∧
      weighted (Prod.mk z ⁻¹' s) ≤
        ENNReal.ofReal (t/Real.sqrt (1-δ^2)) * volume (Prod.mk z ⁻¹' s) := by
    let cut := Prod.mk z ⁻¹' s
    have hS : MeasurableSet cut := measurable_prodMk_left hs
    change ENNReal.ofReal t * volume cut ≤ weighted cut ∧
      weighted cut ≤ ENNReal.ofReal (t/Real.sqrt (1-δ^2)) * volume cut
    dsimp only [weighted]
    rw [withDensity_apply _ hS, ← setLIntegral_const, ← setLIntegral_const]
    constructor
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with b hb
      have h := (angular_density_bounds t b δ (hSupport (z,b) hb) hδ).1
      exact ENNReal.ofReal_le_ofReal (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h ht)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with b hb
      have h := (angular_density_bounds t b δ (hSupport (z,b) hb) hδ).2
      exact ENNReal.ofReal_le_ofReal (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h ht)
  exact ⟨lintegral_mono (fun z => (hPoint z).1), lintegral_mono (fun z => (hPoint z).2)⟩

private theorem depth_product_volume (t : ℝ) (ht : 0 < t) (ν : Measure ℝ) [SFinite ν]
    (s : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet s) :
    let restore (p : ℝ × ℝ) := (1-t*(p.2+p.1), 1-t*(p.2-p.1))
    (volume : Measure (ℝ × ℝ)).prod ν ((Prod.map restore id) '' s) =
      ENNReal.ofReal (2*t^2) * (volume : Measure (ℝ × ℝ)).prod ν s := by
  intro restore
  let scale (p : ℝ × ℝ) := ((p.2-p.1)/(2*t), (2-p.1-p.2)/(2*t))
  have hLeft : Function.LeftInverse scale restore := by
    intro p
    ext <;> dsimp [scale, restore] <;> field_simp [ht.ne'] <;> ring
  have hRight : Function.RightInverse scale restore := by
    intro p
    ext <;> dsimp [scale, restore] <;> field_simp [ht.ne'] <;> ring
  have hImage : Prod.map restore id '' s = Prod.map scale id ⁻¹' s := by
    ext p
    constructor
    · rintro ⟨a,ha,rfl⟩
      change (scale (restore a.1),a.2) ∈ s
      simpa only [hLeft a.1] using ha
    · intro hp
      change (scale p.1,p.2) ∈ s at hp
      exact ⟨(scale p.1,p.2), hp, Prod.ext (hRight p.1) rfl⟩
  have hImageMeas : MeasurableSet (Prod.map restore id '' s) := by
    rw [hImage]
    exact (by fun_prop : Measurable (Prod.map scale (id : ℝ → ℝ))) hs
  rw [Measure.prod_apply_symm hImageMeas, Measure.prod_apply_symm hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  have hSlice : (fun x => (x,y)) ⁻¹' (Prod.map restore id '' s) =
      restore '' ((fun x => (x,y)) ⁻¹' s) := by
    ext a
    constructor
    · rintro ⟨⟨p,b⟩,hb,he⟩
      have hy : b = y := congrArg Prod.snd he
      subst b
      exact ⟨p,hb,congrArg Prod.fst he⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(p,y),hp,rfl⟩
  rw [hSlice]
  exact depth_image_volume t _

private theorem ellipse_slice_volume (c g h : ℝ) (hc : 0 < c) (hg : 0 < g) :
    volume {p : ℝ × ℝ | c*p.1^2+g*p.2^2 < h} =
      ENNReal.ofReal (h / (Real.sqrt c*Real.sqrt g)) * NNReal.pi := by
  let b := Module.Basis.finTwoProd ℝ
  let sc := Real.sqrt c
  let sg := Real.sqrt g
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  have hsg : 0 < sg := Real.sqrt_pos.mpr hg
  have hscPow : sc^2 = c := Real.sq_sqrt hc.le
  have hsgPow : sg^2 = g := Real.sq_sqrt hg.le
  let f := Matrix.toLin b b !![sc, 0; 0, sg]
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hDet : LinearMap.det f = sc*sg := by
    rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b f = !![sc, 0; 0, sg]
      from LinearMap.toMatrix_toLin b b _, Matrix.det_fin_two_of]
    ring
  have hF (p : ℝ × ℝ) : f p = (sc*p.1, sg*p.2) := by
    have hh := LinearMap.toMatrix_mulVec_repr b b f p
    change Matrix.mulVec (LinearMap.toMatrix b b f) ![p.1,p.2] = ![(f p).1,(f p).2] at hh
    rw [show LinearMap.toMatrix b b f = !![sc, 0; 0, sg] from LinearMap.toMatrix_toLin b b _] at hh
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exact Prod.ext h0.symm h1.symm
  let D : Set (ℝ × ℝ) := {p | p.1^2+p.2^2 < h}
  have hPre : {p : ℝ × ℝ | c*p.1^2+g*p.2^2 < h} = f ⁻¹' D := by
    ext p
    change c*p.1^2+g*p.2^2 < h ↔ (f p).1^2+(f p).2^2 < h
    rw [hF]
    simp only [mul_pow, hscPow, hsgPow]
  have hMeas : MeasurableSet D := by
    exact measurableSet_lt (f := fun p : ℝ × ℝ => p.1^2+p.2^2)
      (g := fun _ => h) (by fun_prop) measurable_const
  have hDisk : volume D = ENNReal.ofReal h * NNReal.pi := by
    rw [← (Complex.volume_preserving_equiv_real_prod.measure_preimage hMeas.nullMeasurableSet)]
    convert complex_slice_volume h using 2
    ext z
    change z.re^2 + z.im^2 < h ↔ ‖z‖^2 < h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [pow_two]
  rw [hPre, Measure.addHaar_preimage_linearMap _ (by rw [hDet]; positivity),
    hDet, hDisk, abs_of_pos (inv_pos.mpr (mul_pos hsc hsg)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hsc.le hsg.le))]
  simp [sc, sg, div_eq_mul_inv, mul_comm]

private theorem model_slice_volume (a c g multiplier slack ε : ℝ) (hc : 0 < c) (hg : 0 < g) :
    volume {p : ℝ × ℝ × ℝ | -slack ≤ p.1 ∧
      multiplier*p.1 + a*p.1^2 + c*p.2.1^2 + g*p.2.2^2 < ε} =
      ∫⁻ u in Ioi (-slack),
        ENNReal.ofReal ((ε-multiplier*u-a*u^2)/(Real.sqrt c*Real.sqrt g)) * NNReal.pi := by
  let box : Set (ℝ × ℝ × ℝ) := {p | -slack ≤ p.1 ∧
      multiplier*p.1 + a*p.1^2 + c*p.2.1^2 + g*p.2.2^2 < ε}
  have hMeas : MeasurableSet box := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_fst
    · exact measurableSet_lt (f := fun p : ℝ × ℝ × ℝ =>
        multiplier*p.1 + a*p.1^2 + c*p.2.1^2 + g*p.2.2^2)
        (g := fun _ => ε) (by fun_prop) measurable_const
  change volume box = _
  rw [Measure.volume_eq_prod, Measure.prod_apply hMeas,
    restrict_Ioi_eq_restrict_Ici, ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Ici (-slack)
  · rw [indicator_of_mem hu]
    have hSub : Prod.mk u ⁻¹' box =
        {p : ℝ × ℝ | c*p.1^2+g*p.2^2 < ε-multiplier*u-a*u^2} := by
      ext p
      change (-slack ≤ u ∧ multiplier*u+a*u^2+c*p.1^2+g*p.2^2 < ε) ↔
        c*p.1^2+g*p.2^2 < ε-multiplier*u-a*u^2
      rw [and_iff_right (show -slack ≤ u from hu)]
      constructor <;> intro h <;> linarith only [h]
    rw [hSub, ellipse_slice_volume _ _ _ hc hg]
  · rw [indicator_of_notMem hu]
    have hSub : Prod.mk u ⁻¹' box = ∅ := by
      ext p
      simp [box, show ¬ -slack ≤ u from hu]
    rw [hSub, measure_empty]

private theorem normalized_model_slice (width a c g multiplier slack ε : ℝ) (hw : 0 < width)
    (hc : 0 < c) (hg : 0 < g) (hε : 0 < ε) (hScale : a*width^2 = ε) :
    let normalizedMultiplier := multiplier*width/ε
    (∫⁻ u in Ioi (-slack),
      ENNReal.ofReal ((ε-multiplier*u-a*u^2)/(Real.sqrt c*Real.sqrt g)) * NNReal.pi) =
      ENNReal.ofReal (width*ε/(Real.sqrt c*Real.sqrt g)) * NNReal.pi *
        ∫⁻ v in Ioi (-slack/width), ENNReal.ofReal (1-v^2-normalizedMultiplier*v) := by
  intro normalizedMultiplier
  let f (u : ℝ) := ENNReal.ofReal ((ε-multiplier*u-a*u^2)/(Real.sqrt c*Real.sqrt g)) * NNReal.pi
  let s := Ioi (-slack/width)
  have hIm : (fun v : ℝ => width*v) '' s = Ioi (-slack) := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hv' : -slack/width < v := hv
      have hL := (div_lt_iff₀ hw).mp hv'
      change -slack < width*v
      simpa [mul_comm] using hL
    · intro hu
      refine ⟨u/width, (div_lt_div_iff_of_pos_right hw).mpr hu, ?_⟩
      exact mul_div_cancel₀ _ hw.ne'
  have hD (x : ℝ) (_ : x ∈ s) : HasDerivWithinAt (fun v : ℝ => width*v) width s x := by
    simpa using (hasDerivAt_id x).const_mul width |>.hasDerivWithinAt (s := s)
  have hInj : InjOn (fun v : ℝ => width*v) s :=
    fun _ _ _ _ h => mul_left_cancel₀ hw.ne' h
  change (∫⁻ u in Ioi (-slack), f u) = _
  rw [← hIm, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hD hInj,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)]
  apply lintegral_congr
  intro v
  have hDen : 0 < Real.sqrt c * Real.sqrt g := mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hg)
  have hForm : (ε-multiplier*(width*v)-a*(width*v)^2)/(Real.sqrt c*Real.sqrt g) =
      (ε/(Real.sqrt c*Real.sqrt g))*(1-v^2-normalizedMultiplier*v) := by
    dsimp [normalizedMultiplier]
    field_simp [hε.ne', hDen.ne']
    linear_combination -(v^2) * hScale
  change ENNReal.ofReal |width| * (ENNReal.ofReal
      ((ε-multiplier*(width*v)-a*(width*v)^2)/(Real.sqrt c*Real.sqrt g)) * NNReal.pi) = _
  rw [hForm, ENNReal.ofReal_mul (div_nonneg hε.le hDen.le), abs_of_pos hw, mul_div_assoc,
    ENNReal.ofReal_mul hw.le]
  ac_rfl

private theorem physical_chart_volume (t δ : ℝ) (ht : 0 < t) (hδ : δ < 1) (s : Set ((ℝ × ℝ) × ℝ))
    (hs : MeasurableSet s) (hSupport : ∀ p ∈ s, |t*p.2| ≤ δ)
    (hsymmetric : ∀ z b, (z,-b) ∈ s ↔ (z,b) ∈ s) :
    let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
    let unroll (p : (ℝ × ℝ) × ℝ) := (p.1, Real.sin p.2/t)
    let restore (p : ℝ × ℝ) := (1-t*(p.2+p.1), 1-t*(p.2-p.1))
    let physical := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
      ((Prod.map restore id) '' (unroll ⁻¹' s))
    ENNReal.ofReal (4*t^3) * volume s ≤ physical ∧
      physical ≤ ENNReal.ofReal (4*t^3 / Real.sqrt (1-δ^2)) * volume s := by
  intro angles unroll restore physical
  have hunroll : Measurable unroll := by fun_prop
  have hs' := hunroll hs
  have hslt : ∀ p ∈ s, |t*p.2| < 1 := fun p hp => (hSupport p hp).trans_lt hδ
  have h1 := depth_product_volume t ht ((volume : Measure ℝ).restrict angles) _ hs'
  have h2 := angular_product_volume t ht s hs hslt hsymmetric
  have h3 := angular_product_bounds t δ ht.le hδ s hs hSupport
  let weighted := (volume : Measure ℝ).withDensity
    (fun b => ENNReal.ofReal (t / Real.sqrt (1-(t*b)^2)))
  have hPhysical : physical = ENNReal.ofReal (2*t^2) * (2 * (volume : Measure (ℝ × ℝ)).prod weighted s) := by
    dsimp only [physical]
    rw [h1, h2]
  have hFactor :
      ENNReal.ofReal (2*t^2) * (2 : ℝ≥0∞) = ENNReal.ofReal (4*t^2) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  let factor := ENNReal.ofReal (4*t^2)
  change ENNReal.ofReal t * volume s ≤ (volume : Measure (ℝ × ℝ)).prod weighted s ∧
    (volume : Measure (ℝ × ℝ)).prod weighted s ≤
      ENNReal.ofReal (t/Real.sqrt (1-δ^2)) * volume s at h3
  have hLow : factor * (ENNReal.ofReal t * volume s) ≤
      factor * (volume : Measure (ℝ × ℝ)).prod weighted s := by
    gcongr
    exact h3.1
  have hHigh : factor * (volume : Measure (ℝ × ℝ)).prod weighted s ≤
      factor * (ENNReal.ofReal (t/Real.sqrt (1-δ^2)) * volume s) := by
    gcongr
    exact h3.2
  dsimp only [factor] at hLow hHigh
  rw [hPhysical, ← mul_assoc, hFactor]
  constructor
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show 4*t^2*t = 4*t^3 by ring] at hLow
    exact hLow
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← mul_div_assoc, show 4*t^2*t = 4*t^3 by ring] at hHigh
    exact hHigh

private theorem relativeError {m δ E M err : ℝ} (hM : m*err ≤ M)
    (hδ : 0 ≤ δ) (h : |E-M| ≤ (δ*m)*err) :
    (1-δ)*M ≤ E ∧ E ≤ (1+δ)*M := by
  have hScaled := mul_le_mul_of_nonneg_left hM hδ
  rw [← mul_assoc] at hScaled
  exact ⟨by linarith [abs_le.mp h |>.1], by linarith [abs_le.mp h |>.2]⟩

private theorem actualRelative {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) sample.1 sample.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ R > 0, ∃ α > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        let M (z d : ℝ × ℝ) :=
          μ*(z.2-z.1)+A*(z.1-x.1)^2+D*(z.2-x.2)^2+G*(directionDet y.2 d/p.1)^2
        x ∈ Metric.ball (k,k) (R/2) ∧ 0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧
        (∀ z ∈ Metric.ball (k,k) R, z.1 ≤ z.2 → ∀ d, euclideanSquare d = 1 →
          (depths (p.1,z),d) ∈ cappedUnitDirections ∧
          (1-δ)*M z d ≤ (H p (depths (p.1,z),d)-Q p)/p.1^2 ∧
          (H p (depths (p.1,z),d)-Q p)/p.1^2 ≤ (1+δ)*M z d) ∧
        (∀ sample ∈ cappedUnitDirections, H p sample < Q p + α*p.1^2 →
          let z := scaledDepth p.1 sample.1
          z ∈ Metric.ball (k,k) R ∧ (1-δ)*M z sample.2 ≤ (H p sample-Q p)/p.1^2) := by
  intro A D k G H Q
  obtain ⟨hρ,hBaseA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  let m := min A (min D G)
  have hm : 0 < m := lt_min hA (lt_min hD hG)
  have hmA : m ≤ A := min_le_left _ _
  have hmD : m ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hmG : m ≤ G := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R,hR,α,hα,hJoint⟩ :=
    moving_cap_joint_depth_direction_error hRoot (δ*m) (mul_pos hδ hm)
  obtain ⟨β,hβ,hCenter⟩ := moving_sublevels_localize_proportional hRoot (R/2) (by positivity)
  refine ⟨R,hR,α,hα,?_⟩
  filter_upwards [hJoint,hCenter] with p hpJoint hpCenter
  intro ht
  obtain ⟨y,hy,hyQ,hμ,hComp,hLocal,hSub⟩ := hpJoint ht
  let x := scaledDepth p.1 y.1
  let μ := (movingGradient rho (p,x)).2
  let M (z d : ℝ × ℝ) :=
    μ*(z.2-z.1)+A*(z.1-x.1)^2+D*(z.2-x.2)^2+G*(directionDet y.2 d/p.1)^2
  have hx : x ∈ Metric.ball (k,k) (R/2) :=
    hpCenter ht y hy (by
      change H p y < Q p + β*p.1^2
      rw [show H p y = Q p from hyQ]
      exact lt_add_of_pos_right _ (by positivity))
  have hControl (z d : ℝ × ℝ) (hz : z.1 ≤ z.2) :
      m*((z.1-x.1)^2+(z.2-x.2)^2+(directionDet y.2 d/p.1)^2) ≤ M z d := by
    dsimp [M]
    nlinarith only [mul_nonneg hμ (sub_nonneg.mpr hz),
      mul_nonneg (sub_nonneg.mpr hmA) (sq_nonneg (z.1-x.1)),
      mul_nonneg (sub_nonneg.mpr hmD) (sq_nonneg (z.2-x.2)),
      mul_nonneg (sub_nonneg.mpr hmG) (sq_nonneg (directionDet y.2 d/p.1))]
  refine ⟨y,hy,hyQ,hx,hμ,hComp,?_,?_⟩
  · intro z hz hz' d hd
    obtain ⟨hFeas,hErr⟩ := hLocal z hz hz' d hd
    exact ⟨hFeas, relativeError (hControl z d hz') hδ.le hErr⟩
  · intro sample hsample hEnergy
    obtain ⟨hBall,hErr⟩ := hSub sample hsample hEnergy
    have hOrdered := scaledDepth_feasible ht hsample.1
    exact ⟨hBall,(relativeError
      (hControl (scaledDepth p.1 sample.1) sample.2 hOrdered) hδ.le hErr).1⟩

private noncomputable def angleDirection (d : ℝ × ℝ) (θ : ℝ) : ℝ × ℝ :=
  (d.1*Real.cos θ-d.2*Real.sin θ, d.1*Real.sin θ+d.2*Real.cos θ)

private theorem angleDirection_unit {d : ℝ × ℝ} (hd : euclideanSquare d = 1) (θ : ℝ) :
    euclideanSquare (angleDirection d θ) = 1 := by
  change d.1^2+d.2^2 = 1 at hd
  unfold angleDirection euclideanSquare
  linear_combination (Real.sin θ ^ 2 + Real.cos θ ^ 2) * hd + Real.sin_sq_add_cos_sq θ

private theorem angleDirection_det {d : ℝ × ℝ} (hd : euclideanSquare d = 1) (θ : ℝ) :
    directionDet d (angleDirection d θ) = Real.sin θ := by
  change d.1^2+d.2^2 = 1 at hd
  unfold angleDirection directionDet
  linear_combination Real.sin θ * hd

private theorem modelSublevel_support
    {A D G μ m τ R : ℝ} {x k z : ℝ × ℝ} {b : ℝ}
    (hm : 0 < m) (hmA : m ≤ A) (hmD : m ≤ D) (hmG : m ≤ G)
    (hμ : 0 ≤ μ) (hR : 0 < R) (hx : x ∈ Metric.ball k (R/2))
    (hz : z.1 ≤ z.2) (hτ : τ ≤ m*(R/2)^2)
    (hModel : μ*(z.2-z.1)+A*(z.1-x.1)^2+D*(z.2-x.2)^2+G*b^2 < τ) :
    z ∈ Metric.ball k R ∧ |b| < R/2 := by
  have hz1 : m*(z.1-x.1)^2 < τ := by
    nlinarith only [hModel, mul_nonneg (sub_nonneg.mpr hmA) (sq_nonneg (z.1-x.1)),
      mul_nonneg hμ (sub_nonneg.mpr hz), mul_nonneg (hm.le.trans hmD) (sq_nonneg (z.2-x.2)),
      mul_nonneg (hm.le.trans hmG) (sq_nonneg b)]
  have hz2 : m*(z.2-x.2)^2 < τ := by
    nlinarith only [hModel, mul_nonneg (sub_nonneg.mpr hmD) (sq_nonneg (z.2-x.2)),
      mul_nonneg hμ (sub_nonneg.mpr hz), mul_nonneg (hm.le.trans hmA) (sq_nonneg (z.1-x.1)),
      mul_nonneg (hm.le.trans hmG) (sq_nonneg b)]
  have hb : m*b^2 < τ := by
    nlinarith only [hModel, mul_nonneg (sub_nonneg.mpr hmG) (sq_nonneg b),
      mul_nonneg hμ (sub_nonneg.mpr hz), mul_nonneg (hm.le.trans hmA) (sq_nonneg (z.1-x.1)),
      mul_nonneg (hm.le.trans hmD) (sq_nonneg (z.2-x.2))]
  have hd (u : ℝ) (hu : m*u^2 < τ) : |u| < R/2 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by positivity : 0 ≤ R/2)).1
    rw [sq_abs]
    exact (mul_lt_mul_iff_of_pos_left hm).mp (hu.trans_le hτ)
  have hzBall : dist z x < R/2 := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hd _ hz1, hd _ hz2⟩
  have hkBall : dist x k < R/2 := Metric.mem_ball.mp hx
  exact ⟨Metric.mem_ball.mpr ((dist_triangle z x k).trans_lt (by linarith)), hd _ hb⟩

private theorem capSublevel_angle_sets {rho : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (δ : ℝ) (hδ : 0 < δ) (hδOne : δ < 1) :
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) sample.1 sample.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ R > 0, ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        let model (z : ℝ × ℝ) (b : ℝ) :=
          μ*(z.2-z.1)+A*(z.1-x.1)^2+D*(z.2-x.2)^2+G*b^2
        let S (τ : ℝ) : Set ((ℝ × ℝ) × ℝ) := {u | u.1.1 ≤ u.1.2 ∧ model u.1 u.2 < τ}
        let unroll (u : (ℝ × ℝ) × ℝ) := (u.1,Real.sin u.2/p.1)
        let samples (ε : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
          {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
        let restore (u : (ℝ × ℝ) × ℝ) := (depths (p.1,u.1),u.2)
        0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧
        ∀ ε ∈ Ioo 0 β,
          restore '' (unroll ⁻¹' S (ε/(1+δ))) ⊆ samples ε ∧
          samples ε ⊆ restore '' (unroll ⁻¹' S (ε/(1-δ))) ∧
          (∀ u ∈ S (ε/(1-δ)), |u.2| < R/2) := by
  intro A D k G H Q
  obtain ⟨hρ,hBaseA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  let m := min A (min D G)
  have hm : 0 < m := lt_min hA (lt_min hD hG)
  have hmA : m ≤ A := min_le_left _ _
  have hmD : m ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hmG : m ≤ G := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R,hR,α,hα,hRel⟩ := actualRelative hRoot δ hδ
  have hPlus : 0 < 1+δ := by linarith
  have hMinus : 0 < 1-δ := by linarith
  let β := min α ((1-δ)*(m*(R/2)^2))
  have hβ : 0 < β := lt_min hα (mul_pos hMinus (by positivity))
  refine ⟨R,hR,β,hβ,?_⟩
  filter_upwards [hRel] with p hp
  intro ht
  obtain ⟨y,hy,hyQ,hx,hμ,hComp,hLocal,hSub⟩ := hp ht
  refine ⟨y,hy,hyQ,hμ,hComp,?_⟩
  dsimp only
  intro ε hε
  have heα : ε < α := hε.2.trans_le (min_le_left _ _)
  have hεR : ε/(1-δ) ≤ m*(R/2)^2 := (div_le_iff₀ hMinus).2 (by
    simpa [mul_comm] using (hε.2.trans_le (min_le_right _ _)).le)
  have hSpread : ε/(1+δ) ≤ ε/(1-δ) := div_le_div_of_nonneg_left hε.1.le hMinus (by linarith)
  have hsq : 0 < p.1^2 := sq_pos_of_pos ht
  constructor
  · rintro _ ⟨⟨z,θ⟩,hModel,rfl⟩
    obtain ⟨hzOrder,hModel⟩ := hModel
    have hz := (modelSublevel_support hm hmA hmD hmG hμ hR hx hzOrder (hSpread.trans hεR) hModel).1
    have hd := angleDirection_unit hy.2 θ
    obtain ⟨hFeas,hlo,hhi⟩ := hLocal z hz hzOrder _ hd
    dsimp only at hhi
    rw [angleDirection_det hy.2 θ] at hhi
    refine ⟨hFeas.1,?_⟩
    have hi := (lt_div_iff₀ hPlus).1 hModel
    have hlt := hhi.trans_lt (by simpa [mul_comm] using hi)
    have hEnergy := (div_lt_iff₀ hsq).1 hlt
    linarith only [hEnergy]
  · constructor
    · rintro ⟨z,θ⟩ ⟨hFeas,hEnergy⟩
      let w := scaledDepth p.1 z
      have hd := angleDirection_unit hy.2 θ
      have hFeas' : (z,angleDirection y.2 θ) ∈ cappedUnitDirections := ⟨hFeas,hd⟩
      have hDomain : H p (z,angleDirection y.2 θ) < Q p + α*p.1^2 :=
        hEnergy.trans (add_lt_add_right (mul_lt_mul_of_pos_right heα hsq) _)
      obtain ⟨hBall,hlo⟩ := hSub (z,angleDirection y.2 θ) hFeas' hDomain
      have hwOrder := scaledDepth_feasible ht hFeas
      refine ⟨(w,θ),⟨hwOrder,(lt_div_iff₀ hMinus).2 ?_⟩,?_⟩
      · dsimp only at hlo
        rw [angleDirection_det hy.2 θ] at hlo
        have hlt : (H p (z,angleDirection y.2 θ)-Q p)/p.1^2 < ε :=
          (div_lt_iff₀ hsq).2 (by linarith only [hEnergy])
        simpa [mul_comm] using (hlo.trans_lt hlt)
      · exact Prod.ext (scaledDepth_inverse ht.ne' z) rfl
    · rintro ⟨z,b⟩ ⟨hz,hModel⟩
      exact (modelSublevel_support hm hmA hmD hmG hμ hR hx hz hεR hModel).2

private theorem capSublevel_volume_bounds {rho : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (δ : ℝ) (hδ : 0 < δ) (hδOne : δ < 1) :
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) sample.1 sample.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ R > 0, ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        let model (z : ℝ × ℝ) (b : ℝ) :=
          μ*(z.2-z.1)+A*(z.1-x.1)^2+D*(z.2-x.2)^2+G*b^2
        let S (τ : ℝ) : Set ((ℝ × ℝ) × ℝ) := {u | u.1.1 ≤ u.1.2 ∧ model u.1 u.2 < τ}
        let samples (ε : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
          {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
        let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
        let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
        0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧
        ∀ ε ∈ Ioo 0 β,
          ENNReal.ofReal (4*p.1^3) * volume (S (ε/(1+δ))) ≤ sampleMeasure (samples ε) ∧
          sampleMeasure (samples ε) ≤
            ENNReal.ofReal (4*p.1^3 / Real.sqrt (1-(p.1*(R/2))^2)) * volume (S (ε/(1-δ))) := by
  intro A D k G H Q
  obtain ⟨R,hR,β,hβ,hBracket⟩ := capSublevel_angle_sets hRoot δ hδ hδOne
  have hδangle : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), p.1*(R/2) < 1 :=
    (continuous_fst.mul continuous_const).continuousAt.eventually
      (Iio_mem_nhds (show (0 : ℝ)*(R/2) < 1 by simp))
  refine ⟨R,hR,β,hβ,?_⟩
  filter_upwards [hBracket,hδangle] with p hAt hAngle
  intro ht
  obtain ⟨y,hy,hyQ,hμ,hComp,hSets⟩ := hAt ht
  refine ⟨y,hy,hyQ,hμ,hComp,?_⟩
  dsimp only
  intro ε hε
  let x := scaledDepth p.1 y.1
  let μ := (movingGradient rho (p,x)).2
  let model (v : (ℝ × ℝ) × ℝ) := μ*(v.1.2-v.1.1)+A*(v.1.1-x.1)^2+D*(v.1.2-x.2)^2+G*v.2^2
  let S (τ : ℝ) : Set ((ℝ × ℝ) × ℝ) := {u | u.1.1 ≤ u.1.2 ∧ model u < τ}
  let unroll (u : (ℝ × ℝ) × ℝ) := (u.1,Real.sin u.2/p.1)
  let restore (u : (ℝ × ℝ) × ℝ) := (depths (p.1,u.1),u.2)
  let samples : Set ((ℝ × ℝ) × ℝ) :=
    {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
  let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
  let measure := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
  obtain ⟨hLow,hHigh,hSupport⟩ := hSets ε hε
  have hSubset : S (ε/(1+δ)) ⊆ S (ε/(1-δ)) := by
    intro u hu
    exact ⟨hu.1,hu.2.trans_le (div_le_div_of_nonneg_left hε.1.le (by linarith) (by linarith))⟩
  have hMeas (τ : ℝ) : MeasurableSet (S τ) := by
    apply MeasurableSet.inter
    · exact measurableSet_le
        (f := fun u : (ℝ × ℝ) × ℝ => u.1.1)
        (g := fun u : (ℝ × ℝ) × ℝ => u.1.2) (by fun_prop) (by fun_prop)
    · exact measurableSet_lt (f := model) (g := fun _ => τ) (by dsimp only [model]; fun_prop)
        measurable_const
  have hSymm (τ : ℝ) (z : ℝ × ℝ) (b : ℝ) : (z,-b) ∈ S τ ↔ (z,b) ∈ S τ := by
    simp [S, model]
  have hSupportHigh : ∀ u ∈ S (ε/(1-δ)), |p.1*u.2| ≤ p.1*(R/2) := by
    intro u hu
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hSupport u hu).le ht.le
  have hRestore : restore =
      (Prod.map (fun z : ℝ × ℝ => (1-p.1*(z.2+z.1),1-p.1*(z.2-z.1))) (id : ℝ → ℝ)) := by
    funext u
    unfold restore depths
    ext <;> dsimp <;> ring
  have hl := (physical_chart_volume p.1 (p.1*(R/2)) ht hAngle (S (ε/(1+δ)))
    (hMeas _) (fun u hu => hSupportHigh u (hSubset hu)) (hSymm _)).1
  have hh := (physical_chart_volume p.1 (p.1*(R/2)) ht hAngle (S (ε/(1-δ)))
    (hMeas _) hSupportHigh (hSymm _)).2
  change ENNReal.ofReal (4*p.1^3) * volume (S (ε/(1+δ))) ≤ measure samples ∧ _
  refine ⟨?_,?_⟩
  · exact hl.trans (measure_mono (μ := measure) (by rw [← hRestore]; exact hLow))
  · exact (measure_mono (μ := measure) (show samples ⊆
      (Prod.map (fun z : ℝ × ℝ => (1-p.1*(z.2+z.1),1-p.1*(z.2-z.1))) id) ''
        (unroll ⁻¹' S (ε/(1-δ))) by rw [← hRestore]; exact hHigh)).trans hh

private theorem centered_model_contraction {A D G μ : ℝ} {x : ℝ × ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hG : 0 ≤ G) (hx : x.1 ≤ x.2)
    (hComp : μ*(x.1-x.2) = 0) {s ε : ℝ} (hs : 0 < s) (hsOne : s ≤ 1) :
    let model (u : (ℝ × ℝ) × ℝ) :=
      μ*(u.1.2-u.1.1)+A*(u.1.1-x.1)^2+D*(u.1.2-x.2)^2+G*u.2^2
    let S (τ : ℝ) : Set ((ℝ × ℝ) × ℝ) := {u | u.1.1 ≤ u.1.2 ∧ model u < τ}
    ENNReal.ofReal (s^3) * volume (S ε) ≤ volume (S (s*ε)) := by
  intro model S
  have hSubset : AffineMap.homothety (x,0) s '' S ε ⊆ S (s*ε) := by
    rintro _ ⟨⟨z,b⟩,⟨hz,hVal⟩,rfl⟩
    have hOrdered : s*(z.1-x.1)+x.1 ≤ s*(z.2-x.2)+x.2 := by
      have hh := mul_nonneg (sub_nonneg.mpr hsOne) (sub_nonneg.mpr hx)
      have hh' := mul_nonneg hs.le (sub_nonneg.mpr hz)
      nlinarith only [hh,hh']
    change μ*(z.2-z.1)+A*(z.1-x.1)^2+D*(z.2-x.2)^2+G*b^2 < ε at hVal
    have hP : s*s ≤ s := by simpa using mul_le_mul_of_nonneg_left hsOne hs.le
    have hN : 0 ≤ A*(z.1-x.1)^2+D*(z.2-x.2)^2+G*b^2 := by positivity
    have hScaled := mul_le_mul_of_nonneg_right hP hN
    have hScaledComp : s*(μ*(x.1-x.2)) = 0 := by rw [hComp, mul_zero]
    have hE := mul_lt_mul_of_pos_left hVal hs
    rw [AffineMap.homothety_apply]
    change s*(z.1-x.1)+x.1 ≤ s*(z.2-x.2)+x.2 ∧ _
    refine ⟨hOrdered,?_⟩
    change μ*((s*(z.2-x.2)+x.2)-(s*(z.1-x.1)+x.1))
      +A*(s*(z.1-x.1)+x.1-x.1)^2+D*(s*(z.2-x.2)+x.2-x.2)^2+G*(s*(b-0)+0)^2 < s*ε
    nlinarith only [hE,hScaled,hComp,hScaledComp]
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let : (volume : Measure ((ℝ × ℝ) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hMono := measure_mono (μ := (volume : Measure ((ℝ × ℝ) × ℝ))) hSubset
  rw [Measure.addHaar_image_homothety, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self, abs_of_nonneg (by positivity)] at hMono
  exact hMono

private theorem capSublevel_relative_volume_bounds {rho : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (δ : ℝ) (hδ : 0 < δ) (hδOne : δ < 1) :
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) sample.1 sample.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ R > 0, ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        let model (z : ℝ × ℝ) (b : ℝ) :=
          μ*(z.2-z.1)+A*(z.1-x.1)^2+D*(z.2-x.2)^2+G*b^2
        let S (τ : ℝ) : Set ((ℝ × ℝ) × ℝ) := {u | u.1.1 ≤ u.1.2 ∧ model u.1 u.2 < τ}
        let samples (ε : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
          {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
        let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
        let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
        0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧ ∀ ε ∈ Ioo 0 β,
          ENNReal.ofReal (4*p.1^3/(1+δ)^3) * volume (S ε) ≤ sampleMeasure (samples ε) ∧
          sampleMeasure (samples ε) ≤ ENNReal.ofReal
            (4*p.1^3 / Real.sqrt (1-(p.1*(R/2))^2) / (1-δ)^3) * volume (S ε) := by
  intro A D k G H Q
  obtain ⟨hρ,hBaseA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  have hp : 0 < 1+δ := by linarith
  have hm : 0 < 1-δ := by linarith
  obtain ⟨R,hR,β,hβ,hVolumes⟩ := capSublevel_volume_bounds hRoot δ hδ hδOne
  refine ⟨R,hR,β,hβ,?_⟩
  filter_upwards [hVolumes] with p hpVol
  intro ht
  obtain ⟨y,hy,hyQ,hμ,hComp,hAt⟩ := hpVol ht
  refine ⟨y,hy,hyQ,hμ,hComp,?_⟩
  dsimp only
  intro ε hε
  let x := scaledDepth p.1 y.1
  let μ := (movingGradient rho (p,x)).2
  let S (τ : ℝ) : Set ((ℝ × ℝ) × ℝ) := {u | u.1.1 ≤ u.1.2 ∧
    μ*(u.1.2-u.1.1)+A*(u.1.1-x.1)^2+D*(u.1.2-x.2)^2+G*u.2^2 < τ}
  have hx : x.1 ≤ x.2 := scaledDepth_feasible ht hy.1
  have hLow' := centered_model_contraction hA.le hD.le hG.le hx hComp
    (s := (1+δ)⁻¹) (ε := ε) (inv_pos.mpr hp)
    ((inv_le_one₀ hp).mpr (by linarith))
  have hLow : ENNReal.ofReal ((1+δ)⁻¹^3) * volume (S ε) ≤ volume (S (ε/(1+δ))) := by
    simpa only [S,div_eq_mul_inv,mul_comm ε] using hLow'
  have hHigh' := centered_model_contraction hA.le hD.le hG.le hx hComp
    (s := 1-δ) (ε := ε/(1-δ)) hm (by linarith)
  have hHigh : ENNReal.ofReal ((1-δ)^3) * volume (S (ε/(1-δ))) ≤ volume (S ε) := by
    rw [show (1-δ)*(ε/(1-δ)) = ε by field_simp [hm.ne']] at hHigh'
    exact hHigh'
  obtain ⟨hl,hh⟩ := hAt ε hε
  let F := 4*p.1^3
  let Gt := F / Real.sqrt (1-(p.1*(R/2))^2)
  constructor
  · calc
      _ = ENNReal.ofReal F * (ENNReal.ofReal ((1+δ)⁻¹^3) * volume (S ε)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by dsimp [F]; positivity), inv_pow, ← div_eq_mul_inv]
      _ ≤ ENNReal.ofReal F * volume (S (ε/(1+δ))) := by gcongr
      _ ≤ _ := hl
  · calc
      _ ≤ ENNReal.ofReal Gt * volume (S (ε/(1-δ))) := hh
      _ = ENNReal.ofReal (Gt/(1-δ)^3) *
          (ENNReal.ofReal ((1-δ)^3) * volume (S (ε/(1-δ)))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by dsimp [Gt,F]; positivity),
          div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')]
      _ ≤ ENNReal.ofReal (Gt/(1-δ)^3) * volume (S ε) := by gcongr

private theorem volumeTolerance_parameter (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      1-η < ((1+δ)^3)⁻¹ ∧ ((1-δ)^3)⁻¹ < 1+η := by
  have hc1 : ContinuousAt (fun d : ℝ => ((1+d)^3)⁻¹) 0 :=
    (by fun_prop : ContinuousAt (fun d : ℝ => (1+d)^3) 0).inv₀ (by norm_num)
  have hc2 : ContinuousAt (fun d : ℝ => ((1-d)^3)⁻¹) 0 :=
    (by fun_prop : ContinuousAt (fun d : ℝ => (1-d)^3) 0).inv₀ (by norm_num)
  have hLow : ∀ᶠ d : ℝ in 𝓝 0, 1-η < ((1+d)^3)⁻¹ :=
    hc1.eventually (Ioi_mem_nhds (by simp; linarith))
  have hHigh : ∀ᶠ d : ℝ in 𝓝 0, ((1-d)^3)⁻¹ < 1+η :=
    hc2.eventually (Iio_mem_nhds (by simp; linarith))
  have ht : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 ∧
      1-η < ((1+d)^3)⁻¹ ∧ ((1-d)^3)⁻¹ < 1+η := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      nhdsWithin_le_nhds hLow, nhdsWithin_le_nhds hHigh] with d h0 h1 h2 h3
    exact ⟨h0,h1,h2,h3⟩
  exact ht.exists

private theorem volumeAngularFactor_eventually (R δ η : ℝ)
    (hδSmall : ((1-δ)^3)⁻¹ < 1+η) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (Real.sqrt (1-(t*(R/2))^2))⁻¹ / (1-δ)^3 < 1+η := by
  have hC : ContinuousAt (fun t : ℝ =>
      (Real.sqrt (1-(t*(R/2))^2))⁻¹ / (1-δ)^3) 0 :=
    ((by fun_prop : ContinuousAt (fun t : ℝ => Real.sqrt (1-(t*(R/2))^2)) 0).inv₀ (by simp)).div_const _
  have h0 : (Real.sqrt (1-((0 : ℝ)*(R/2))^2))⁻¹ / (1-δ)^3 < 1+η := by
    simpa [one_div] using hδSmall
  exact hC.eventually (Iio_mem_nhds h0)

private theorem capSublevel_arbitrary_relative_error {rho : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (η : ℝ) (hη : 0 < η) :
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) sample.1 sample.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        let model (z : ℝ × ℝ) (b : ℝ) :=
          μ*(z.2-z.1)+A*(z.1-x.1)^2+D*(z.2-x.2)^2+G*b^2
        let S (τ : ℝ) : Set ((ℝ × ℝ) × ℝ) := {u | u.1.1 ≤ u.1.2 ∧ model u.1 u.2 < τ}
        let samples (ε : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
          {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
        let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
        let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
        0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧ ∀ ε ∈ Ioo 0 β,
          ENNReal.ofReal (4*p.1^3*(1-η)) * volume (S ε) ≤ sampleMeasure (samples ε) ∧
          sampleMeasure (samples ε) ≤ ENNReal.ofReal
            (4*p.1^3*(1+η)) * volume (S ε) := by
  intro A D k G H Q
  obtain ⟨δ,hδ,hδOne,hLd,hUd⟩ := volumeTolerance_parameter η hη
  obtain ⟨R,hR,β,hβ,hBounds⟩ := capSublevel_relative_volume_bounds hRoot δ hδ hδOne
  have hProj : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (0,k)) (𝓝 0) :=
    continuous_fst.continuousAt
  have hAngular : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0,k) : ℝ × ℝ),
      (Real.sqrt (1-(p.1*(R/2))^2))⁻¹ / (1-δ)^3 < 1+η :=
    hProj.eventually (volumeAngularFactor_eventually R δ η hUd)
  refine ⟨β,hβ,?_⟩
  filter_upwards [hBounds,hAngular] with p hp hpAngle
  intro ht
  obtain ⟨y,hy,hyQ,hμ,hComp,hVol⟩ := hp ht
  refine ⟨y,hy,hyQ,hμ,hComp,?_⟩
  intro ε hε
  obtain ⟨hLo,hHi⟩ := hVol ε hε
  constructor
  · refine le_trans ?_ hLo
    gcongr
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hLd.le (by positivity)
  · refine hHi.trans ?_
    gcongr
    calc
      _ = (4*p.1^3) * ((Real.sqrt (1-(p.1*(R/2))^2))⁻¹ / (1-δ)^3) := by
        simp [div_eq_mul_inv, mul_assoc]
      _ ≤ (4*p.1^3) * (1+η) := mul_le_mul_of_nonneg_left hpAngle.le (by positivity)

private theorem centered_coordinates_preserving (A D : ℝ) (hSum : 0 < A+D) (x : ℝ × ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ =>
      ((z.2-x.2)-(z.1-x.1), (A*(z.1-x.1)+D*(z.2-x.2))/(A+D))) := by
  let b := Module.Basis.finTwoProd ℝ
  let f := Matrix.toLin b b !![-1,1; A/(A+D),D/(A+D)]
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hMatrix : LinearMap.toMatrix b b f = !![-1,1; A/(A+D),D/(A+D)] :=
    LinearMap.toMatrix_toLin b b _
  have hDet : LinearMap.det f = -1 := by
    rw [← LinearMap.det_toMatrix b, hMatrix, Matrix.det_fin_two_of]
    field_simp [hSum.ne']
    ring
  have hF (z : ℝ × ℝ) : f z = (z.2-z.1,(A*z.1+D*z.2)/(A+D)) := by
    have hh := LinearMap.toMatrix_mulVec_repr b b f z
    change Matrix.mulVec (LinearMap.toMatrix b b f) ![z.1,z.2] = ![(f z).1,(f z).2] at hh
    rw [hMatrix] at hh
    have h₁ := congrFun hh 0
    have h₂ := congrFun hh 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₁ h₂
    apply Prod.ext
    · linarith [h₁]
    · dsimp
      rw [← h₂]
      ring
  have hf : MeasurePreserving f := by
    refine ⟨f.continuous_of_finiteDimensional.measurable,?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hDet]; norm_num), hDet]
    norm_num
  have htr : MeasurePreserving (fun z : ℝ × ℝ => z-x) :=
    measurePreserving_sub_right volume x
  have h := hf.comp htr
  convert h using 1
  funext z
  rw [Function.comp_apply, hF]
  rfl

private theorem centered_model_slice_measure {A D G μ : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hG : 0 < G) {x : ℝ × ℝ} (hComp : μ*(x.1-x.2)=0) (ε : ℝ) :
    let a := A*D/(A+D)
    let s := x.2-x.1
    volume {u : (ℝ × ℝ) × ℝ | u.1.1 ≤ u.1.2 ∧
      μ*(u.1.2-u.1.1)+A*(u.1.1-x.1)^2+D*(u.1.2-x.2)^2+G*u.2^2 < ε} =
      ∫⁻ v in Ioi (-s),
        ENNReal.ofReal ((ε-μ*v-a*v^2)/(Real.sqrt (A+D)*Real.sqrt G)) * NNReal.pi := by
  intro a s
  let f (z : ℝ × ℝ) := ((z.2-x.2)-(z.1-x.1), (A*(z.1-x.1)+D*(z.2-x.2))/(A+D))
  let f3 (u : (ℝ × ℝ) × ℝ) := ((f u.1).1,(f u.1).2,u.2)
  let box : Set (ℝ × ℝ × ℝ) := {p | -s ≤ p.1 ∧
    μ*p.1 + a*p.1^2 + (A+D)*p.2.1^2 + G*p.2.2^2 < ε}
  have hf : MeasurePreserving f := centered_coordinates_preserving A D (add_pos hA hD) x
  have hExt : MeasurePreserving (Prod.map f (id : ℝ → ℝ)) := by
    refine ⟨hf.measurable.prodMap measurable_id,?_⟩
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hf.measurable measurable_id,
      hf.map_eq, Measure.map_id]
  have hF3 : MeasurePreserving f3 :=
    (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).comp hExt
  have hBox : MeasurableSet box := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_fst
    · exact measurableSet_lt (f := fun p : ℝ × ℝ × ℝ =>
        μ*p.1+a*p.1^2+(A+D)*p.2.1^2+G*p.2.2^2) (g := fun _ => ε)
        (by fun_prop) measurable_const
  have hSet : {u : (ℝ × ℝ) × ℝ | u.1.1 ≤ u.1.2 ∧
      μ*(u.1.2-u.1.1)+A*(u.1.1-x.1)^2+D*(u.1.2-x.2)^2+G*u.2^2 < ε} =
      f3 ⁻¹' box := by
    ext u
    let r := u.1.1-x.1
    let q := u.1.2-x.2
    let w := (A*r+D*q)/(A+D)
    have hDepth : A*r^2+D*q^2 = (A+D)*w^2+a*(q-r)^2 := by
      dsimp [w,a]
      field_simp [(add_pos hA hD).ne']
      ring
    have hNormal : μ*(u.1.2-u.1.1) = μ*(q-r) := by
      dsimp [q,r]
      linarith only [hComp]
    have hSide : u.1.1 ≤ u.1.2 ↔ -s ≤ q-r := by
      dsimp [s,q,r]
      constructor <;> intro h <;> linarith only [h]
    change (u.1.1 ≤ u.1.2 ∧ μ*(u.1.2-u.1.1)+A*r^2+D*q^2+G*u.2^2 < ε) ↔
      (-s ≤ q-r ∧ μ*(q-r)+a*(q-r)^2+(A+D)*w^2+G*u.2^2 < ε)
    rw [hSide, hNormal]
    exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith only [h,hDepth])
  rw [hSet, hF3.measure_preimage hBox.nullMeasurableSet]
  exact model_slice_volume a (A+D) G μ s ε (add_pos hA hD) hG

/-- A two-sided relative volume law at the attained moving-cap Hessian minimum. -/
theorem moving_cap_sublevel_volume {rho : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (η : ℝ) (hη : 0 < η) :
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := A*D/(A+D)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) sample.1 sample.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        let s := x.2-x.1
        let samples (ε : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
          {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
        let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
        let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
        0 ≤ μ ∧ 0 ≤ s ∧ μ*s = 0 ∧ ∀ ε ∈ Ioo 0 β,
          let w := Real.sqrt (ε/a)
          let reference := ENNReal.ofReal (4*p.1^3 * (w*ε/(Real.sqrt (A+D)*Real.sqrt G))) *
            NNReal.pi * ∫⁻ v in Ioi (-s/w), ENNReal.ofReal (1-v^2-(μ*w/ε)*v)
          ENNReal.ofReal (1-η) * reference ≤ sampleMeasure (samples ε) ∧
          sampleMeasure (samples ε) ≤ ENNReal.ofReal (1+η) * reference := by
  intro A D a k G H Q
  obtain ⟨hρ,hBaseA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  obtain ⟨β,hβ,hVol⟩ := capSublevel_arbitrary_relative_error hRoot η hη
  refine ⟨β,hβ,?_⟩
  filter_upwards [hVol] with p hp
  intro ht
  obtain ⟨y,hy,hyQ,hμ,hComp,hBound⟩ := hp ht
  let x := scaledDepth p.1 y.1
  let μ := (movingGradient rho (p,x)).2
  let s := x.2-x.1
  have hs : 0 ≤ s := sub_nonneg.mpr (scaledDepth_feasible ht hy.1)
  have hμs : μ*s = 0 := by dsimp [s]; linarith only [hComp]
  refine ⟨y,hy,hyQ,hμ,hs,hμs,?_⟩
  intro ε hε
  let w := Real.sqrt (ε/a)
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos hε.1 ha)
  have hScale : a*w^2 = ε := by
    dsimp [w]
    rw [Real.sq_sqrt (div_nonneg hε.1.le ha.le)]
    field_simp [ha.ne']
  have hSlice := centered_model_slice_measure hA hD hG hComp ε
  dsimp only at hSlice
  rw [normalized_model_slice w a (A+D) G μ s ε hw (add_pos hA hD) hG hε.1 hScale] at hSlice
  obtain ⟨hLo,hHi⟩ := hBound ε hε
  dsimp only at hLo hHi
  rw [hSlice] at hLo hHi
  have ht3 : 0 ≤ 4*p.1^3 := by positivity
  dsimp only [w,s,μ,x] at hLo hHi
  dsimp only
  constructor
  · simp only [ENNReal.ofReal_mul ht3] at hLo ⊢
    convert hLo using 1
    ac_rfl
  · simp only [ENNReal.ofReal_mul ht3] at hHi ⊢
    convert hHi using 1
    ac_rfl

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume
