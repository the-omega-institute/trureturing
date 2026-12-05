/- GID: D5/S3/HilbertOperators/BakerQuarticGramNegativity
   generality: I
   mirror-B: D5/B/S3/HilbertOperators/BakerQuarticGramNegativity
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Baker's quartic kernel has a negative real Gram form when a > 1. -/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace D5.S3.HilbertOperators.BakerQuarticGramNegativity

section

open Filter Finset Topology
open scoped Matrix

def denominator {R : Type*} [CommRing R] (a x y : R) : R :=
  1 + (x - y)^2 + a * (x^2 + y^2)^2

noncomputable def kernel (a x y : ℝ) : ℝ := (denominator a x y)⁻¹

noncomputable def normalizedKernel (a x y : ℝ) : ℝ := kernel a x y / Real.pi

end

section



private def imaginaryDenominator (a s t : ℝ) : ℝ := 1 - (s + t)^2 + a * (s^2 + t^2)^2

private theorem imaginaryDenominator_eq (a s t : ℝ) :
    denominator (a : ℂ) ((s : ℂ) * Complex.I) (-(t : ℂ) * Complex.I) =
      (imaginaryDenominator a s t : ℂ) := by
  push_cast [imaginaryDenominator]
  unfold denominator
  calc
    _ = 1 + ((s : ℂ) + t)^2 * Complex.I^2 +
        a * (((s : ℂ)^2 + (t : ℂ)^2)^2 * (Complex.I^2)^2) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private theorem imaginaryDenominator_lower {a : ℝ} (ha : 1 < a) (s t : ℝ) :
    1 - a⁻¹ ≤ imaginaryDenominator a s t := by
  have hp : 0 < a := by linarith
  have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hh : imaginaryDenominator a s t =
      1 - a⁻¹ + (s - t)^2 + a * (s^2 + t^2 - a⁻¹)^2 := by
    unfold imaginaryDenominator
    linear_combination (2 * (s^2 + t^2) - a⁻¹) * hi
  rw [hh]
  linarith [sq_nonneg (s-t), mul_nonneg hp.le (sq_nonneg (s^2+t^2-a⁻¹))]

private theorem imaginaryDenominator_pos {a : ℝ} (ha : 1 < a) (s t : ℝ) :
    0 < imaginaryDenominator a s t :=
  (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)).trans_le (imaginaryDenominator_lower ha s t)

private theorem imaginary_minor_neg {a : ℝ} (ha : 1 < a) :
    let s := Real.sqrt (3 / (2 * a))
    (imaginaryDenominator a 0 0)⁻¹ * (imaginaryDenominator a s s)⁻¹ -
      ((imaginaryDenominator a 0 s)⁻¹)^2 < 0 := by
  intro s
  have hp : 0 < a := by linarith
  have hsq : s^2 = 3 / (2 * a) := Real.sq_sqrt (by positivity)
  have h00 : imaginaryDenominator a 0 0 = 1 := by simp [imaginaryDenominator]
  have h0s : imaginaryDenominator a 0 s = 1 + 3 / (4 * a) := by
    unfold imaginaryDenominator
    rw [zero_add, zero_pow (by decide), zero_add, hsq]
    field_simp
    ring
  have hss : imaginaryDenominator a s s = 1 + 3 / a := by
    unfold imaginaryDenominator
    rw [← two_mul s, mul_pow, hsq]
    field_simp
    ring
  rw [h00, inv_one, one_mul]
  apply sub_lt_zero.mpr
  rw [inv_pow]
  apply (inv_lt_inv₀ (imaginaryDenominator_pos ha s s)
    (sq_pos_of_pos (imaginaryDenominator_pos ha 0 s))).mpr
  rw [h0s, hss]
  apply (mul_lt_mul_iff_left₀ (show 0 < 16 * a^2 by positivity)).mp
  have hleft : (1 + 3 / (4 * a))^2 * (16 * a^2) = 16*a^2+24*a+9 := by
    field_simp
    ring
  have hright : (1 + 3 / a) * (16 * a^2) = 16*a^2+48*a := by
    field_simp
    ring
  rw [hleft, hright]
  linarith

end

section

open Complex Filter Set
open scoped Topology

private lemma real_denominator_lower {a : ℝ} (ha : 0 < a) (z w : ℂ) :
    let p := z.re^2 + w.re^2
    1 - a⁻¹ - 6*p - 8*a*p^2 ≤ (denominator (a : ℂ) z (star w)).re := by
  intro p
  let r := z.im^2 + w.im^2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hCs : (z.re * z.im - w.re * w.im)^2 ≤ p * r := by
    dsimp [p, r]
    nlinarith [sq_nonneg (z.re * w.im + w.re * z.im)]
  have hReal : (denominator (a : ℂ) z (star w)).re =
      1 + (z.re - w.re)^2 - (z.im + w.im)^2 +
        a * ((p-r)^2 - 4*(z.re*z.im-w.re*w.im)^2) := by
    unfold denominator
    dsimp [p, r]
    simp only [pow_two, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      zero_mul, sub_zero]
    ring
  have hA : (z.im + w.im)^2 ≤ 2*r := by
    dsimp [r]
    nlinarith [sq_nonneg (z.im-w.im)]
  have hlam : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hid : 1 - 2*r + a*((p-r)^2-4*p*r) =
      a*(r - a⁻¹ - 3*p)^2 + (1-a⁻¹-6*p-8*a*p^2) := by
    linear_combination (2*r - a⁻¹ - 6*p) * hlam
  calc
    _ ≤ 1 - 2*r + a*((p-r)^2-4*p*r) := by
      rw [hid]
      linarith [mul_nonneg ha.le (sq_nonneg (r - a⁻¹ - 3*p))]
    _ ≤ _ := by
      rw [hReal]
      linarith [sq_nonneg (z.re-w.re), mul_le_mul_of_nonneg_left hCs ha.le]

/-- The complexification of Baker's quartic denominator stays in the open
right half-plane on a full product of sufficiently thin vertical strips. -/
private theorem exists_poleFree_strip {a : ℝ} (ha : 1 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z w : ℂ, |z.re| < δ → |w.re| < δ →
      0 < (denominator (a : ℂ) z (star w)).re := by
  have hp : 0 < a := by linarith
  let f (p : ℝ) := 1 - a⁻¹ - 6*p - 8*a*p^2
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : 0 < f 0 := by
    simpa [f] using sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp (hf.continuousAt (x := 0).tendsto.eventually
    (lt_mem_nhds hf0))
  let δ := min 1 (ε/4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδε : δ ≤ ε/4 := min_le_right _ _
  have hδ1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ, fun z w hz hw => ?_⟩
  let p := z.re^2 + w.re^2
  have h1 (q : ℝ) (hq : |q| < δ) : q^2 ≤ |q| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg q, mul_nonneg (abs_nonneg q) (sub_nonneg.mpr (hq.le.trans hδ1))]
  have hpr : dist p 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [p]; positivity)]
    dsimp [p]
    linarith [h1 _ hz, h1 _ hw]
  exact (hε hpr).trans_le (real_denominator_lower hp z w)

/-- Maps the unit disk to a strip, preserving the real axis. -/
private noncomputable def diskToStrip (c : ℝ) (z : ℂ) : ℂ :=
  (c : ℂ) * I * (log (1 - I*z) - log (1 + I*z))

private theorem diskToStrip_analytic {c : ℝ} :
    AnalyticOnNhd ℂ (diskToStrip c) (Metric.ball 0 1) := by
  intro z hz
  have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hi : |z.im| < 1 := (Complex.abs_im_le_norm z).trans_lt hnorm
  have h₁ : 1 - I*z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simp [Complex.mul_re]
    linarith [(abs_lt.mp hi).1]
  have h₂ : 1 + I*z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simp [Complex.mul_re]
    linarith [(abs_lt.mp hi).2]
  have h₁a : AnalyticAt ℂ (fun u : ℂ => 1 - I*u) z := by fun_prop
  have h₂a : AnalyticAt ℂ (fun u : ℂ => 1 + I*u) z := by fun_prop
  exact analyticAt_const.mul ((h₁a.clog h₁).sub (h₂a.clog h₂))

private theorem diskToStrip_re_bound {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    |(diskToStrip c z).re| ≤ 2 * Real.pi * c := by
  unfold diskToStrip
  simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    zero_mul, mul_one, add_zero, sub_zero, zero_sub, sub_im, log_im, abs_neg, abs_mul,
    abs_of_nonneg hc]
  have h := abs_sub_le (arg (1-I*z)) 0 (arg (1+I*z))
  have h' : |arg (1-I*z) - arg (1+I*z)| ≤ 2*Real.pi := by
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith [abs_arg_le_pi (1-I*z), abs_arg_le_pi (1+I*z)]
  simpa only [mul_comm c] using mul_le_mul_of_nonneg_left h' hc

private theorem diskToStrip_real (c x : ℝ) : (diskToStrip c (x : ℂ)).im = 0 := by
  have hn : ‖1 - I * (x : ℂ)‖ = ‖1 + I * (x : ℂ)‖ := by
    rw [← Complex.norm_conj (1 + I*(x : ℂ))]
    simp [sub_eq_add_neg]
  unfold diskToStrip
  simp [Complex.mul_im, Complex.mul_re, Complex.log_re, hn]

private theorem diskToStrip_zero (c : ℝ) : diskToStrip c 0 = 0 := by
  simp [diskToStrip]

private theorem diskToStrip_has_imaginary {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, diskToStrip c z = (s : ℂ) * I := by
  let E := Real.exp (s/c)
  let t := (E-1)/(E+1)
  have he : 0 < E := Real.exp_pos _
  have hE : 0 < E+1 := by linarith
  have ht : |t| < 1 := by
    rw [abs_lt]
    exact ⟨(lt_div_iff₀ hE).mpr (by linarith), (div_lt_iff₀ hE).mpr (by linarith)⟩
  have htp : 0 < 1+t := by linarith [(abs_lt.mp ht).1]
  have htm : 0 < 1-t := by linarith [(abs_lt.mp ht).2]
  refine ⟨(t : ℂ)*I, ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real] using ht
  have hI : I * ((t : ℂ)*I) = -(t : ℂ) := by
    rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]
  have hQ : (1+t)/(1-t) = E := by
    apply (div_eq_iff htm.ne').mpr
    dsimp [t]
    field_simp [hE.ne']
    ring
  have hl : Real.log (1+t) - Real.log (1-t) = s/c := by
    rw [← Real.log_div htp.ne' htm.ne', hQ, Real.log_exp]
  unfold diskToStrip
  rw [hI, sub_neg_eq_add, ← sub_eq_add_neg]
  have hl₁ : log (1 + (t : ℂ)) = (Real.log (1+t) : ℂ) := by
    exact_mod_cast (Complex.ofReal_log htp.le).symm
  have hl₂ : log (1 - (t : ℂ)) = (Real.log (1-t) : ℂ) := by
    exact_mod_cast (Complex.ofReal_log htm.le).symm
  have hh : (log (1+(t : ℂ)) - log (1-(t : ℂ))) = ((s/c : ℝ) : ℂ) := by
    rw [hl₁, hl₂, ← Complex.ofReal_sub, hl]
  rw [hh]
  push_cast
  field_simp [hc.ne']

end

section

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An analytic vector on a complex disk lies in the closed complex-linear span
of its values on the real diameter. -/
private theorem mem_closedSpan_real {g : ℂ → E} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    g z ∈ (Submodule.span ℂ (Set.range (fun x : {x : ℝ // |x| < R} => g (x.val : ℂ)))).topologicalClosure := by
  let V := (Submodule.span ℂ (Set.range (fun x : {x : ℝ // |x| < R} => g (x.val : ℂ)))).topologicalClosure
  let inst : IsClosed (V : Set E) := Submodule.isClosed_topologicalClosure _
  let F (u : ℂ) := V.mkQL (g u)
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 R) := fun u hu =>
    (V.mkQL.analyticAt (g u)).comp (hg u hu)
  have hzero (x : ℝ) (hx : |x| < R) : F (x : ℂ) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero V).mpr
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  have hf : 0 ∈ closure ({u : ℂ | F u = 0} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro e he
    let x := min R e / 2
    have hxpos : 0 < x := by dsimp [x]; positivity
    have hxlt : x < R := by dsimp [x]; linarith [min_le_left R e]
    have hxlt' : x < e := by dsimp [x]; linarith [min_le_right R e]
    have hxR : |x| < R := by simpa [abs_of_pos hxpos] using hxlt
    refine ⟨(x : ℂ), ⟨hzero x hxR, ?_⟩, ?_⟩
    · simpa using hxpos.ne'
    · simpa [dist_zero_left, Complex.norm_real, abs_of_pos hxpos] using hxlt'
  exact (Submodule.Quotient.mk_eq_zero V).mp
    (hF.eqOn_zero_of_preconnected_of_mem_closure ((convex_ball _ _).isPreconnected)
      (Metric.mem_ball_self hR) hf hz)

/-- A continuous scalar sesquilinear form nonnegative on all finite combinations
of the real trace of an analytic curve is nonnegative on its complex disk. -/
private theorem analyticGram_nonneg {g : ℂ → E} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ)
    (hreal : ∀ (n : Type) [Fintype n] (x : n → {x : ℝ // |x| < R}) (u : n → ℂ),
      0 ≤ (∑ i, ∑ j, star (u i) * B (g (x i).val) (g (x j).val) * u j).re)
    (z w : ℂ) (hz : z ∈ Metric.ball 0 R) (hw : w ∈ Metric.ball 0 R) (c d : ℂ) :
    0 ≤ (B (c • g z + d • g w) (c • g z + d • g w)).re := by
  classical
  let e (x : {x : ℝ // |x| < R}) := g (x.val : ℂ)
  let V := Submodule.span ℂ (Set.range e)
  have hclosed : IsClosed {v : E | 0 ≤ (B v v).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp (B.continuous.clm_apply continuous_id))
  have hspan : (V : Set E) ⊆ {v : E | 0 ≤ (B v v).re} := by
    intro v hv
    obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (show v ∈ V from hv)
    rw [Finsupp.sum] at hl
    rw [← hl]
    change 0 ≤ (B _ _).re
    simp only [map_sum, ContinuousLinearMap.map_smulₛₗ, sum_apply, smul_apply,
      map_smul, smul_eq_mul, starRingEnd_apply, Finset.mul_sum]
    have hh := hreal l.support (fun i => i.val) (fun i => l i.val)
    simp only [e, ← Finset.sum_attach l.support] at ⊢
    rw [Finset.sum_comm]
    convert hh using 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsub : ((V.topologicalClosure : Submodule ℂ E) : Set E) ⊆ {v : E | 0 ≤ (B v v).re} :=
    closure_minimal hspan hclosed
  apply hsub
  exact V.topologicalClosure.add_mem
    (V.topologicalClosure.smul_mem c (mem_closedSpan_real hR hg hz))
    (V.topologicalClosure.smul_mem d (mem_closedSpan_real hR hg hw))

end

section

open Complex Filter Function MeasureTheory Set
open scoped Topology ComplexConjugate

noncomputable section

private abbrev Arc : Type := ↥(Set.Icc (0 : ℝ) (2 * Real.pi))

attribute [local instance] Measure.Subtype.measureSpace

private instance : CompactSpace Arc := isCompact_iff_compactSpace.mp isCompact_Icc

private instance : IsFiniteMeasure (volume : Measure Arc) :=
  ⟨by rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]; exact measure_Icc_lt_top⟩

private abbrev ArcFun := C(Arc, ℂ)

private def arcPoint (R : ℝ) (t : Arc) : ℂ := circleMap 0 R t

private lemma arcPoint_norm {R : ℝ} (hR : 0 < R) (t : Arc) : ‖arcPoint R t‖ = R := by
  simp [arcPoint, norm_circleMap_zero, abs_of_pos hR]

private lemma arcPoint_continuous (R : ℝ) : Continuous (arcPoint R) :=
  (continuous_circleMap (0 : ℂ) R).comp continuous_subtype_val

private def inverseArc (R : ℝ) (hR : 0 < R) : ArcFun :=
  ⟨fun t => (arcPoint R t)⁻¹,
    (arcPoint_continuous R).inv₀ fun t => norm_ne_zero_iff.mp (by rw [arcPoint_norm hR]; exact hR.ne')⟩

private def arcFeature (R : ℝ) (hR : 0 < R) (z : ℂ) : ArcFun :=
  Ring.inverse (1 - z • inverseArc R hR)

private lemma arcFeature_unit {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ Metric.ball 0 R) : IsUnit (1 - z • inverseArc R hR) := by
  apply isUnit_one_sub_of_norm_lt_one
  have hinv : ‖inverseArc R hR‖ ≤ R⁻¹ := by
    apply (ContinuousMap.norm_le _ (inv_nonneg.mpr hR.le)).mpr
    intro t
    change ‖(arcPoint R t)⁻¹‖ ≤ R⁻¹
    rw [norm_inv, arcPoint_norm hR]
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left hinv (norm_nonneg _)).trans_lt ?_
  rw [← div_eq_mul_inv, div_lt_iff₀ hR, one_mul]
  simpa [Metric.mem_ball, dist_zero_right] using hz

private lemma arcFeature_value {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ Metric.ball 0 R) (t : Arc) :
    arcFeature R hR z t = arcPoint R t / (arcPoint R t - z) := by
  have ht : arcPoint R t ≠ 0 := norm_ne_zero_iff.mp (by rw [arcPoint_norm hR]; exact hR.ne')
  have htz : arcPoint R t - z ≠ 0 := by
    intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    rw [arcPoint_norm hR] at hh
    have hh' : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    linarith
  have hid := congrArg (fun f : ArcFun => f t)
    (Ring.mul_inverse_cancel _ (arcFeature_unit hR hz))
  change (1 - z * (arcPoint R t)⁻¹) * arcFeature R hR z t = 1 at hid
  apply (eq_div_iff htz).mpr
  have hh := congrArg (fun u : ℂ => u * arcPoint R t) hid
  field_simp [ht] at hh
  linear_combination hh

private lemma arcFeature_analytic {R : ℝ} (hR : 0 < R) :
    AnalyticOnNhd ℂ (arcFeature R hR) (Metric.ball 0 R) := by
  intro z hz
  have ha : AnalyticAt ℂ (fun w : ℂ => (1 : ArcFun) - w • inverseArc R hR) z :=
    analyticAt_const.sub (((ContinuousLinearMap.id ℂ ℂ).smulRight _).analyticAt z)
  have hi : AnalyticAt ℂ (Ring.inverse : ArcFun → ArcFun)
      (1 - z • inverseArc R hR) := by
    simpa using analyticAt_inverse (𝕜 := ℂ) (arcFeature_unit hR hz).unit
  have he : AnalyticAt ℂ ((Ring.inverse : ArcFun → ArcFun) ∘
      fun w : ℂ => 1 - w • inverseArc R hR) z :=
    AnalyticAt.comp (f := fun w : ℂ => (1 : ArcFun) - w • inverseArc R hR) hi ha
  exact he

private lemma arc_mem_closedBall {R : ℝ} (hR : 0 < R) (t : Arc) :
    arcPoint R t ∈ Metric.closedBall 0 R := by
  simp [Metric.mem_closedBall, dist_zero_right, arcPoint_norm hR]

private def arcAvg (f : Arc → ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : Arc, f t

private lemma cauchy_arc {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ Metric.ball 0 R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R)) :
    arcAvg (fun t => arcFeature R hR z t * f (arcPoint R t)) = f z := by
  have h := hf.circleIntegral_sub_inv_smul hz
  rw [circleIntegral_def_Icc] at h
  simp only [deriv_circleMap, smul_eq_mul] at h
  have h' :
      ∫ t : Arc, (arcPoint R t * I) * ((arcPoint R t - z)⁻¹ * f (arcPoint R t)) =
      (2 * Real.pi * I : ℂ) * f z := by
    exact (integral_subtype measurableSet_Icc (fun θ : ℝ =>
      (circleMap 0 R θ * I) * ((circleMap 0 R θ - z)⁻¹ * f (circleMap 0 R θ)))).trans h
  have hh :
      ∫ t : Arc, (arcPoint R t * I) * ((arcPoint R t - z)⁻¹ * f (arcPoint R t)) =
        I * ∫ t : Arc, arcFeature R hR z t * f (arcPoint R t) := by
    rw [← integral_const_mul]
    congr 1
    funext t
    rw [arcFeature_value hR hz, div_eq_mul_inv]
    ring
  rw [hh] at h'
  unfold arcAvg
  have hp : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply (inv_mul_eq_iff_eq_mul₀ hp).mpr
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination h'

private def contourKernel (K : ℂ → ℂ → ℂ) (R : ℝ)
    (hK : ContinuousOn (uncurry K) (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R))
    (hR : 0 < R) : C(Arc × Arc, ℂ) :=
  ⟨fun p => K (arcPoint R p.1) (arcPoint R p.2),
    hK.comp_continuous ((arcPoint_continuous R).prodMap (arcPoint_continuous R))
      (fun p => ⟨arc_mem_closedBall hR p.1, arc_mem_closedBall hR p.2⟩)⟩

private def contourForm (K : C(Arc × Arc, ℂ)) : ArcFun →L⋆[ℂ] ArcFun →L[ℂ] ℂ := by
  let μ : Measure (Arc × Arc) := (volume : Measure Arc).prod (volume : Measure Arc)
  let F (v w : ArcFun) (p : Arc × Arc) := star (v p.2) * K p * w p.1
  let c : ℂ := (2 * Real.pi : ℂ)⁻¹ ^ 2
  have hi (v w : ArcFun) : Integrable (F v w) μ := by
    have hcont : Continuous (F v w) := by
      exact ((continuous_star.comp (v.continuous.comp continuous_snd)).mul K.continuous).mul
        (w.continuous.comp continuous_fst)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let J (v w : ArcFun) : ℂ := c * ∫ p, F v w p ∂μ
  let L := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) J
    (fun v₁ v₂ w => by
      change c * (∫ p, F (v₁+v₂) w p ∂μ) = _
      have h : F (v₁+v₂) w = F v₁ w + F v₂ w := by
        funext p
        simp [F, add_mul]
      rw [h]
      simp only [Pi.add_apply]
      rw [integral_add (hi _ _) (hi _ _)]
      simp [J, mul_add])
    (fun s v w => by
      change c * (∫ p, F (s • v) w p ∂μ) = _
      have h : F (s • v) w = fun p => star s * F v w p := by
        funext p
        simp [F, mul_assoc]
      rw [h, integral_const_mul]
      simp [J, mul_left_comm])
    (fun v w₁ w₂ => by
      change c * (∫ p, F v (w₁+w₂) p ∂μ) = _
      have h : F v (w₁+w₂) = F v w₁ + F v w₂ := by
        funext p
        simp [F, mul_add]
      rw [h]
      simp only [Pi.add_apply]
      rw [integral_add (hi _ _) (hi _ _)]
      simp [J, mul_add])
    (fun s v w => by
      change c * (∫ p, F v (s • w) p ∂μ) = _
      have h : F v (s • w) = fun p => s * F v w p := by
        funext p
        simp [F, mul_left_comm, mul_assoc]
      rw [h, integral_const_mul]
      simp [J, mul_left_comm])
  refine L.mkContinuous₂ (‖c‖ * (μ.real univ) * ‖K‖) fun v w => ?_
  change ‖J v w‖ ≤ _
  have hb : ‖∫ p, F v w p ∂μ‖ ≤ (‖v‖ * ‖K‖ * ‖w‖) * μ.real univ := by
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun p => by
      simp only [F, norm_mul, norm_star]
      gcongr
      all_goals exact ContinuousMap.norm_coe_le_norm _ _
  rw [show ‖J v w‖ = ‖c‖ * ‖∫ p, F v w p ∂μ‖ by simp [J]]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring)

private lemma contourForm_eval (K : C(Arc × Arc, ℂ)) (v w : ArcFun) :
    contourForm K v w = arcAvg (fun t => star (v t) * arcAvg (fun s => K (s,t) * w s)) := by
  change (2 * Real.pi : ℂ)⁻¹ ^ 2 * (∫ p : Arc × Arc, star (v p.2) * K p * w p.1
    ∂((volume : Measure Arc).prod volume)) = _
  have hcont : Continuous (fun p : Arc × Arc => star (v p.2) * K p * w p.1) :=
    ((continuous_star.comp (v.continuous.comp continuous_snd)).mul K.continuous).mul
      (w.continuous.comp continuous_fst)
  rw [integral_prod_symm _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hp (t : Arc) :
      ∫ s : Arc, star (v t) * K (s,t) * w s =
        star (v t) * ∫ s : Arc, K (s,t) * w s := by
    simp_rw [mul_assoc, integral_const_mul]
  simp_rw [hp]
  unfold arcAvg
  have hi (t : Arc) :
      star (v t) * ((2 * Real.pi : ℂ)⁻¹ * ∫ s : Arc, K (s,t) * w s) =
        (2 * Real.pi : ℂ)⁻¹ * (star (v t) * ∫ s : Arc, K (s,t) * w s) := by
    ring
  simp_rw [hi, integral_const_mul]
  rw [pow_two, mul_assoc]

private lemma contourForm_cauchy {K : ℂ → ℂ → ℂ} {R : ℝ}
    (hR : 0 < R)
    (hcont : ContinuousOn (uncurry K) (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R))
    (hHerm : ∀ z ∈ Metric.closedBall 0 R, ∀ w ∈ Metric.closedBall 0 R, star (K z w) = K w z)
    (hDiff : ∀ w ∈ Metric.closedBall 0 R, DifferentiableOn ℂ (fun z => K z w) (Metric.closedBall 0 R))
    {z w : ℂ} (hz : z ∈ Metric.ball 0 R) (hw : w ∈ Metric.ball 0 R) :
    contourForm (contourKernel K R hcont hR) (arcFeature R hR z) (arcFeature R hR w) =
      K w z := by
  rw [contourForm_eval]
  have hi (t : Arc) :
      arcAvg (fun s => (contourKernel K R hcont hR) (s,t) * arcFeature R hR w s) =
        K w (arcPoint R t) := by
    change arcAvg (fun s => K (arcPoint R s) (arcPoint R t) * arcFeature R hR w s) = _
    simpa only [mul_comm] using cauchy_arc hR hw (hDiff _ (arc_mem_closedBall hR t))
  simp_rw [hi]
  have hstar (t : Arc) :
      star (arcFeature R hR z t) * K w (arcPoint R t) =
        star (arcFeature R hR z t * K (arcPoint R t) w) := by
    simp [star_mul, hHerm _ (arc_mem_closedBall hR t) _ (Metric.ball_subset_closedBall hw),
      mul_comm]
  simp_rw [hstar]
  have hc := cauchy_arc hR hz (hDiff w (Metric.ball_subset_closedBall hw))
  have hh : arcAvg (fun t => star (arcFeature R hR z t * K (arcPoint R t) w)) =
      star (arcAvg (fun t => arcFeature R hR z t * K (arcPoint R t) w)) := by
    unfold arcAvg
    change (2 * Real.pi : ℂ)⁻¹ * (∫ t : Arc, conj (arcFeature R hR z t * K (arcPoint R t) w)) =
      conj ((2 * Real.pi : ℂ)⁻¹ * ∫ t : Arc, arcFeature R hR z t * K (arcPoint R t) w)
    rw [integral_conj]
    simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  rw [hh, hc]
  exact hHerm z (Metric.ball_subset_closedBall hz) w (Metric.ball_subset_closedBall hw)

/-- The two-point sesquilinear positivity criterion extends from the real
diameter of a disk using Cauchy's formula and the analyticity of its evaluation vectors. -/
private theorem cauchy_twoPoint_nonneg {K : ℂ → ℂ → ℂ} {R : ℝ}
    (hR : 0 < R)
    (hcont : ContinuousOn (uncurry K) (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R))
    (hHerm : ∀ z ∈ Metric.closedBall 0 R, ∀ w ∈ Metric.closedBall 0 R, star (K z w) = K w z)
    (hDiff : ∀ w ∈ Metric.closedBall 0 R, DifferentiableOn ℂ (fun z => K z w) (Metric.closedBall 0 R))
    (hreal : ∀ (n : Type) [Fintype n] (x : n → {x : ℝ // |x| < R}) (u : n → ℂ),
      0 ≤ (∑ i, ∑ j, star (u i) * K (x j).val (x i).val * u j).re)
    {z w : ℂ} (hz : z ∈ Metric.ball 0 R) (hw : w ∈ Metric.ball 0 R) (b : ℝ) :
    0 ≤ (K w w - (b : ℂ) * (K w z + K z w) + (b : ℂ)^2 * K z z).re := by
  let B := contourForm (contourKernel K R hcont hR)
  have hB (z w : ℂ) (hz : z ∈ Metric.ball 0 R) (hw : w ∈ Metric.ball 0 R) :
      B (arcFeature R hR z) (arcFeature R hR w) = K w z :=
    contourForm_cauchy hR hcont hHerm hDiff hz hw
  have h (n : Type) [Fintype n] (x : n → {x : ℝ // |x| < R}) (u : n → ℂ) :
      0 ≤ (∑ i, ∑ j, star (u i) * B (arcFeature R hR (x i).val) (arcFeature R hR (x j).val) * u j).re := by
    have hx (i : n) : ((x i).val : ℂ) ∈ Metric.ball 0 R := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using (x i).property
    simp_rw [hB _ _ (hx _) (hx _)]
    exact hreal n x u
  let u := arcFeature R hR z
  let v := arcFeature R hR w
  have hn := analyticGram_nonneg hR (arcFeature_analytic hR) B h z w hz hw (-(b : ℂ)) 1
  change 0 ≤ (B ((-(b : ℂ)) • u + 1 • v) ((-(b : ℂ)) • u + 1 • v)).re at hn
  rw [one_smul, map_add] at hn
  rw [show B (-(b : ℂ) • u + v) = B (-(b : ℂ) • u) + B v from B.map_add _ _] at hn
  simp only [add_apply] at hn
  have hleft (q : ArcFun) : B ((-(b : ℂ)) • u) q = -(b : ℂ) * B u q := by
    rw [B.map_smulₛₗ, smul_apply]
    simp
  have hright (q : ArcFun) : B q ((-(b : ℂ)) • u) = -(b : ℂ) * B q u :=
    (B q).map_smul _ _
  simp only [hleft, hright] at hn
  rw [show B u u = K z z from hB z z hz hz, show B u v = K w z from hB z w hz hw,
    show B v u = K z w from hB w z hw hz, show B v v = K w w from hB w w hw hw] at hn
  convert hn using 1
  congr 1
  ring

end

end

section

open Complex MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

private def complexKernel (a c : ℝ) (z w : ℂ) : ℂ :=
  (denominator (a : ℂ) (diskToStrip c z) (star (diskToStrip c w)))⁻¹

private lemma complexKernel_hermitian (a c : ℝ) (z w : ℂ) :
    star (complexKernel a c z w) = complexKernel a c w z := by
  unfold complexKernel denominator
  simp only [Complex.star_def, map_inv₀, map_add, map_one, map_sub, map_pow, map_mul,
    Complex.conj_ofReal, Complex.conj_conj]
  congr 1
  ring

private lemma complexKernel_denom_nonzero {a c δ : ℝ} (hc : 0 ≤ c)
    (hcδ : 2 * Real.pi * c < δ)
    (hδ : ∀ z w : ℂ, |z.re| < δ → |w.re| < δ →
      0 < (denominator (a : ℂ) z (star w)).re) (z w : ℂ) :
    denominator (a : ℂ) (diskToStrip c z) (star (diskToStrip c w)) ≠ 0 := by
  have hh := hδ (diskToStrip c z) (diskToStrip c w)
    ((diskToStrip_re_bound hc z).trans_lt hcδ) ((diskToStrip_re_bound hc w).trans_lt hcδ)
  intro hz
  change 0 < (denominator (a : ℂ) (diskToStrip c z) (star (diskToStrip c w))).re at hh
  rw [hz] at hh
  exact (lt_irrefl 0) hh

private lemma complexKernel_real (a c x y : ℝ) :
    complexKernel a c (x : ℂ) (y : ℂ) =
      (kernel a (diskToStrip c x).re (diskToStrip c y).re : ℂ) := by
  have hreal (t : ℝ) : diskToStrip c (t : ℂ) = (((diskToStrip c t).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [diskToStrip_real])
  unfold complexKernel kernel denominator
  rw [hreal x, hreal y]
  simp only [Complex.star_def, Complex.conj_ofReal]
  push_cast
  rfl

private lemma real_gram_to_complex {a : ℝ}
    (h : ∀ (n : Type) [Fintype n] (x u : n → ℝ),
      0 ≤ ∑ i, ∑ j, u i * kernel a (x i) (x j) * u j)
    (n : Type) [Fintype n] (x : n → ℝ) (u : n → ℂ) :
    0 ≤ (∑ i, ∑ j, star (u i) * (kernel a (x i) (x j) : ℂ) * u j).re := by
  have hi (i j : n) :
      (star (u i) * (kernel a (x i) (x j) : ℂ) * u j).re =
        (u i).re * kernel a (x i) (x j) * (u j).re +
        (u i).im * kernel a (x i) (x j) * (u j).im := by
    simp [Complex.mul_re, Complex.mul_im]
  change 0 ≤ Complex.reCLM _
  simp_rw [map_sum, Complex.reCLM_apply, hi, Finset.sum_add_distrib]
  exact add_nonneg (h n x fun i => (u i).re) (h n x fun i => (u i).im)

private lemma complexKernel_imaginary (a c s t : ℝ) {z w : ℂ}
    (hz : diskToStrip c z = (s : ℂ) * I)
    (hw : diskToStrip c w = (t : ℂ) * I) :
    complexKernel a c z w = ((imaginaryDenominator a s t)⁻¹ : ℝ) := by
  unfold complexKernel
  rw [hz, hw]
  have hs : star ((t : ℂ) * I) = -(t : ℂ) * I := by simp [mul_neg]
  rw [hs, imaginaryDenominator_eq]
  push_cast
  rfl

/-- For every parameter above one, a finite real quadratic form of Baker's
exact kernel is negative. -/
theorem exists_negative_gram {a : ℝ} (ha : 1 < a) :
    ∃ (n : Type) (_ : Fintype n) (x u : n → ℝ),
      (∑ i, ∑ j, u i * normalizedKernel a (x i) (x j) * u j) < 0 := by
  classical
  by_contra! h
  have hreal : ∀ (n : Type) [Fintype n] (x u : n → ℝ),
      0 ≤ ∑ i, ∑ j, u i * kernel a (x i) (x j) * u j := by
    intro n inst x u
    have hu (i j : n) : u i * kernel a (x i) (x j) * u j =
        Real.pi * (u i * normalizedKernel a (x i) (x j) * u j) := by
      unfold normalizedKernel
      field_simp [Real.pi_ne_zero]
    simp_rw [hu, ← Finset.mul_sum]
    exact mul_nonneg Real.pi_pos.le (h n inst x u)
  obtain ⟨δ, hδ, hp⟩ := exists_poleFree_strip ha
  let c := δ / (4 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcδ : 2 * Real.pi * c < δ := by
    dsimp [c]
    rw [show 2 * Real.pi * (δ / (4 * Real.pi)) = δ/2 by
      field_simp [Real.pi_ne_zero]; ring]
    linarith
  let s := Real.sqrt (3 / (2 * a))
  obtain ⟨z, hz, hs⟩ := diskToStrip_has_imaginary hc s
  let R := (1 + ‖z‖)/2
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hzR : z ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have h0R : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hR1
  have hnn := complexKernel_denom_nonzero hc.le hcδ hp
  have hpoly : Continuous (fun p : ℂ × ℂ => denominator (a : ℂ) p.1 (star p.2)) := by
    unfold denominator
    fun_prop
  have hcont : ContinuousOn (Function.uncurry (complexKernel a c))
      (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) := by
    have hcc := (diskToStrip_analytic (c := c)).continuousOn.mono hsub
    exact (hpoly.continuousOn.comp (hcc.prodMap hcc) (mapsTo_univ _ _)).inv₀
      (fun p _ => hnn _ _)
  have hdiff (w : ℂ) (_hw : w ∈ Metric.closedBall 0 R) :
      DifferentiableOn ℂ (fun z => complexKernel a c z w) (Metric.closedBall 0 R) := by
    intro w' hw'
    have hA := diskToStrip_analytic (c := c) w' (hsub hw')
    have hpolyA : AnalyticAt ℂ
        (fun p : ℂ => denominator (a : ℂ) p (star (diskToStrip c w))) (diskToStrip c w') := by
      unfold denominator
      fun_prop
    exact ((hpolyA.comp hA).inv (hnn _ _)).differentiableAt.differentiableWithinAt
  have hrealK (n : Type) [Fintype n] (x : n → {r : ℝ // |r| < R}) (u : n → ℂ) :
      0 ≤ (∑ i, ∑ j, star (u i) * complexKernel a c (x j).val (x i).val * u j).re := by
    have hs' (x y : ℝ) : kernel a x y = kernel a y x := by unfold kernel denominator; congr 1; ring
    have he (i j : n) : complexKernel a c (x j).val (x i).val =
        (kernel a (diskToStrip c (x i).val).re (diskToStrip c (x j).val).re : ℂ) := by
      rw [complexKernel_real, hs']
    simpa only [he] using real_gram_to_complex hreal n (fun i => (diskToStrip c (x i).val).re) u
  let b := (imaginaryDenominator a 0 s)⁻¹
  have h00 : complexKernel a c 0 0 = 1 := by
    have h0 : diskToStrip c 0 = ((0 : ℝ) : ℂ) * I := by simp [diskToStrip_zero]
    rw [complexKernel_imaginary a c 0 0 h0 h0]
    simp [imaginaryDenominator]
  have h0 : diskToStrip c 0 = ((0 : ℝ) : ℂ) * I := by simp [diskToStrip_zero]
  have h0z : complexKernel a c 0 z = (b : ℂ) :=
    complexKernel_imaginary a c 0 s h0 hs
  have hz0 : complexKernel a c z 0 = (b : ℂ) := by
    rw [← complexKernel_hermitian a c 0 z, h0z]
    simp
  have hzz : complexKernel a c z z = ((imaginaryDenominator a s s)⁻¹ : ℝ) :=
    complexKernel_imaginary a c s s hs hs
  have hnon := cauchy_twoPoint_nonneg hR hcont
    (fun u _ v _ => complexKernel_hermitian a c u v) hdiff hrealK h0R hzR b
  rw [h00, h0z, hz0, hzz] at hnon
  have hnon' : 0 ≤ (imaginaryDenominator a s s)⁻¹ - b^2 := by
    have he : (((imaginaryDenominator a s s)⁻¹ : ℝ) : ℂ) -
        (b : ℂ) * ((b : ℂ) + (b : ℂ)) + (b : ℂ)^2 * 1 =
        (((imaginaryDenominator a s s)⁻¹ - b^2 : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.ofReal_re] at hnon
    exact hnon
  exact hnon'.not_gt (by simpa [s, b, imaginaryDenominator] using imaginary_minor_neg ha)

end

end

end D5.S3.HilbertOperators.BakerQuarticGramNegativity
