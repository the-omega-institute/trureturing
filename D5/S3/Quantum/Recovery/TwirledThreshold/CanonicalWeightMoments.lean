/- GID: D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Canonical Petz twirling density has exact cosine transform, unit mass, and moment 1/3. -/

import D5.S3.Analytic.PetzStripFiniteSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Canonical Petz twirling density and its exact moments

The Junge–Renner–Sutter–Wilde–Winter probability density
`β₀(t) = π / (2 (cosh(π t) + 1))` is a rescaling of the frozen upper-boundary
weight `PetzExponentialBoundaryEvaluation.petzWeight`. Rescaling the frozen
cosine transform `PetzStripFiniteSeries.integral_petzWeight_mul_cos` gives
`∫ β₀(t) cos(ω t) dt = ω / sinh ω`, hence `∫ β₀ = 1`, and dominated
convergence on the second-difference quotient yields the exact second moment
`∫ t² β₀(t) dt = 1 / 3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open PetzExponentialBoundaryEvaluation
  (petzWeight petzWeight_pos petzWeight_neg continuous_petzWeight)
open PetzStripFiniteSeries (integral_petzWeight_mul_cos)

namespace D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments

/-- Canonical Junge–Renner–Sutter–Wilde–Winter twirling density
`β₀(t) = π / (2 (cosh(π t) + 1))`. -/
def beta0 (t : ℝ) : ℝ := Real.pi / (2 * (Real.cosh (Real.pi * t) + 1))

private lemma beta0_eq_petzWeight (t : ℝ) : beta0 t = (1 / 2 : ℝ) * petzWeight (t / 2) := by
  unfold beta0 petzWeight
  have harg : 2 * Real.pi * (t / 2) = Real.pi * t := by ring
  rw [harg]
  have hden : Real.cosh (Real.pi * t) + 1 ≠ 0 := by linarith [Real.cosh_pos (Real.pi * t)]
  field_simp [hden]

private theorem beta0_pos (t : ℝ) : 0 < beta0 t :=
  div_pos Real.pi_pos (mul_pos two_pos (add_pos (Real.cosh_pos _) zero_lt_one))

private theorem continuous_beta0 : Continuous beta0 := by
  have h : beta0 = fun t => (1 / 2 : ℝ) * petzWeight (t / 2) := funext beta0_eq_petzWeight
  rw [h]
  exact continuous_const.mul (continuous_petzWeight.comp (continuous_id.div_const 2))

private lemma beta0_le_exp (t : ℝ) : beta0 t ≤ Real.pi * Real.exp (-(Real.pi * |t|)) := by
  have hcosh : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    have h1 : Real.cosh (Real.pi * t) = Real.cosh (Real.pi * |t|) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, mul_neg, Real.cosh_neg]
    rw [h1, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |t|))]
  have hden : Real.exp (Real.pi * |t|) ≤ 2 * (Real.cosh (Real.pi * t) + 1) := by linarith
  have hpos : 0 < Real.exp (Real.pi * |t|) := Real.exp_pos _
  rw [beta0, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left Real.pi_pos.le hpos hden

private lemma integrable_exp_neg_abs (c : ℝ) (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-(c * |t|))) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-(c * |t|))) (Ioi 0) :=
    hpos.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have hIio : IntegrableOn (fun t : ℝ => Real.exp (-(c * |t|))) (Iio 0) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by
      ext t; change 0 < -t ↔ t < 0; exact neg_pos
    have href := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun t : ℝ => Real.exp (-(c * |t|)))
      (s := Ioi (0 : ℝ))).2 hIoi
    have hev : (fun t : ℝ => Real.exp (-(c * |t|))) ∘ Neg.neg =
        fun t : ℝ => Real.exp (-(c * |t|)) := by
      funext t; simp [Function.comp_apply, abs_neg]
    simpa only [hpre, hev] using href
  have hIic : IntegrableOn (fun t : ℝ => Real.exp (-(c * |t|))) (Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio (b := (0 : ℝ)) (μ := volume) (by finiteness)).mpr hIio
  simpa only [Iic_union_Ioi, integrableOn_univ] using hIic.union hIoi

private theorem integrable_beta0 : Integrable beta0 := by
  refine ((integrable_exp_neg_abs Real.pi Real.pi_pos).const_mul Real.pi).mono'
    continuous_beta0.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (beta0_pos t).le]
  exact beta0_le_exp t

private theorem integrable_sq_mul_beta0 : Integrable (fun t : ℝ => t ^ 2 * beta0 t) := by
  let C : ℝ := Real.pi * (8 / Real.pi ^ 2)
  have hdom : Integrable (fun t : ℝ => C * Real.exp (-((Real.pi / 2) * |t|))) :=
    (integrable_exp_neg_abs (Real.pi / 2) (by positivity)).const_mul C
  refine hdom.mono' ((continuous_pow 2).mul continuous_beta0).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (beta0_pos t).le)]
  have h1 : t ^ 2 * beta0 t ≤ Real.pi * (t ^ 2 * Real.exp (-(Real.pi * |t|))) := by
    have hb := beta0_le_exp t
    nlinarith [sq_nonneg t]
  have hy : 0 ≤ (Real.pi / 2) * |t| := by positivity
  have hexp_sq : ((Real.pi / 2) * |t|) ^ 2 / 2 ≤ Real.exp ((Real.pi / 2) * |t|) := by
    have hsum := Real.sum_le_exp_of_nonneg hy 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial,
      pow_one] at hsum
    linarith
  have hprod : t ^ 2 * Real.exp (-(Real.pi * |t|)) ≤
      (8 / Real.pi ^ 2) * Real.exp (-((Real.pi / 2) * |t|)) := by
    have hsplit : Real.exp (-(Real.pi * |t|)) =
        (Real.exp ((Real.pi / 2) * |t|))⁻¹ * Real.exp (-((Real.pi / 2) * |t|)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hpos : 0 < Real.exp ((Real.pi / 2) * |t|) := Real.exp_pos _
    have hinv : t ^ 2 * (Real.exp ((Real.pi / 2) * |t|))⁻¹ ≤ 8 / Real.pi ^ 2 := by
      rw [mul_inv_le_iff₀ hpos]
      have hrewrite : t ^ 2 = (8 / Real.pi ^ 2) * (((Real.pi / 2) * |t|) ^ 2 / 2) := by
        rw [mul_pow, sq_abs]
        field_simp [Real.pi_ne_zero]
        ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left hexp_sq (by positivity)
    calc
      t ^ 2 * ((Real.exp ((Real.pi / 2) * |t|))⁻¹ * Real.exp (-((Real.pi / 2) * |t|)))
        = (t ^ 2 * (Real.exp ((Real.pi / 2) * |t|))⁻¹) * Real.exp (-((Real.pi / 2) * |t|)) := by
          ring
      _ ≤ (8 / Real.pi ^ 2) * Real.exp (-((Real.pi / 2) * |t|)) :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
  calc
    t ^ 2 * beta0 t ≤ Real.pi * (t ^ 2 * Real.exp (-(Real.pi * |t|))) := h1
    _ ≤ Real.pi * ((8 / Real.pi ^ 2) * Real.exp (-((Real.pi / 2) * |t|))) :=
        mul_le_mul_of_nonneg_left hprod Real.pi_pos.le
    _ = C * Real.exp (-((Real.pi / 2) * |t|)) := by dsimp only [C]; ring

/-- Exact Fourier cosine transform of `β₀` derived from `PetzStripFiniteSeries`. -/
theorem integral_beta0_mul_cos (ω : ℝ) :
    (∫ t : ℝ, beta0 t * Real.cos (ω * t)) =
      if ω = 0 then 1 else ω / Real.sinh ω := by
  have heq : (fun t : ℝ => beta0 t * Real.cos (ω * t)) =
      fun t => (1 / 2 : ℝ) *
        (fun s : ℝ => petzWeight s * Real.cos ((2 * ω) * s)) ((1 / 2 : ℝ) * t) := by
    funext t
    dsimp only
    rw [beta0_eq_petzWeight, mul_assoc]
    congr 1
    have h1 : (1 / 2 : ℝ) * t = t / 2 := by ring
    have h2 : 2 * ω * (t / 2) = ω * t := by ring
    rw [h1, h2]
  rw [heq, integral_const_mul]
  have hscale :
      (∫ t : ℝ, (fun s : ℝ => petzWeight s * Real.cos ((2 * ω) * s)) ((1 / 2 : ℝ) * t)) =
        2 * ∫ s : ℝ, petzWeight s * Real.cos ((2 * ω) * s) := by
    simpa only [inv_div, div_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul] using
      (Measure.integral_comp_mul_left
        (fun s : ℝ => petzWeight s * Real.cos ((2 * ω) * s)) (1 / 2 : ℝ))
  rw [hscale, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
    integral_petzWeight_mul_cos (2 * ω)]
  by_cases hω : ω = 0
  · simp [hω]
  · have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
    simp only [h2ω, hω, ↓reduceIte]
    rw [show 2 * ω / 2 = ω by ring]

/-- Unit normalization of the canonical twirling density: `∫ β₀ = 1`. -/
theorem integral_beta0 : (∫ t : ℝ, beta0 t) = 1 := by
  simpa only [zero_mul, Real.cos_zero, mul_one, ite_true] using integral_beta0_mul_cos 0

private lemma sin_div_bounds {u : ℝ} (hu : u ≠ 0) :
    1 - u ^ 2 / 6 ≤ Real.sin u / u ∧ Real.sin u / u ≤ 1 := by
  have hpos (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x ∧ Real.sin x ≤ x := by
    have hle : ∀ y ≥ 0, Real.sin y ≤ y := by
      intro y hy
      have hm : MonotoneOn (fun z : ℝ => z - Real.sin z) (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_id.sub Real.continuous_sin).continuousOn
        · exact (differentiable_id.sub Real.differentiable_sin).differentiableOn
        · intro z _
          have hd : HasDerivAt (fun w : ℝ => w - Real.sin w) (1 - Real.cos z) z :=
            (hasDerivAt_id z).sub (Real.hasDerivAt_sin z)
          rw [hd.deriv]; linarith [Real.cos_le_one z]
      have := hm Set.self_mem_Ici hy hy
      simp at this; linarith
    have hcos : ∀ y ≥ 0, 1 - y ^ 2 / 2 ≤ Real.cos y := by
      intro y hy
      have hm : MonotoneOn (fun z : ℝ => Real.cos z - (1 - z ^ 2 / 2)) (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
        · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
        · intro z hz
          have hz0 : 0 ≤ z := le_of_lt (by simpa using hz)
          have hd : HasDerivAt (fun w : ℝ => Real.cos w - (1 - w ^ 2 / 2)) (z - Real.sin z) z := by
            have hq : HasDerivAt (fun w : ℝ => 1 - w ^ 2 / 2) (-z) z := by
              have h2 : HasDerivAt (fun w : ℝ => w ^ 2 / 2) z z := by
                convert (hasDerivAt_pow 2 z).div_const (2 : ℝ) using 1; norm_num
              convert (hasDerivAt_const z (1 : ℝ)).sub h2 using 1; ring
            convert (Real.hasDerivAt_cos z).sub hq using 1; ring
          rw [hd.deriv]; linarith [hle z hz0]
      have := hm Set.self_mem_Ici hy hy
      simp at this; linarith
    have hge : x - x ^ 3 / 6 ≤ Real.sin x := by
      have hm : MonotoneOn (fun z : ℝ => Real.sin z - (z - z ^ 3 / 6)) (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (Real.continuous_sin.sub (by fun_prop)).continuousOn
        · exact (Real.differentiable_sin.sub (by fun_prop)).differentiableOn
        · intro z hz
          have hz0 : 0 ≤ z := le_of_lt (by simpa using hz)
          have hd : HasDerivAt (fun w : ℝ => Real.sin w - (w - w ^ 3 / 6))
              (Real.cos z - (1 - z ^ 2 / 2)) z := by
            have h3 : HasDerivAt (fun w : ℝ => w - w ^ 3 / 6) (1 - z ^ 2 / 2) z := by
              have hc : HasDerivAt (fun w : ℝ => w ^ 3 / 6) (z ^ 2 / 2) z := by
                convert (hasDerivAt_pow 3 z).div_const (6 : ℝ) using 1; norm_num; ring
              exact (hasDerivAt_id' z).sub hc
            exact (Real.hasDerivAt_sin z).sub h3
          rw [hd.deriv]; linarith [hcos z hz0]
      have := hm Set.self_mem_Ici hx hx
      simp at this; linarith
    exact ⟨hge, hle x hx⟩
  rcases lt_or_gt_of_ne hu with hneg | hgt
  · have hnp : 0 < -u := neg_pos.mpr hneg
    have ⟨h1, h2⟩ := hpos (-u) hnp.le
    rw [Real.sin_neg] at h1 h2
    have hrew : Real.sin u / u = (-Real.sin u) / (-u) := by field_simp [hu]
    rw [hrew]
    constructor
    · rw [le_div_iff₀ hnp]; linarith
    · rw [div_le_one hnp]; linarith
  · have ⟨h1, h2⟩ := hpos u hgt.le
    constructor
    · rw [le_div_iff₀ hgt]; linarith
    · rw [div_le_one hgt]; linarith

private lemma sinh_bounds_on_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x + x ^ 3 / 6 ≤ Real.sinh x ∧ Real.sinh x ≤ x + x ^ 3 / 6 + x ^ 5 / 30 := by
  have hsinh_ge : ∀ u ≥ 0, u ≤ Real.sinh u := by
    intro u hu
    have hm : MonotoneOn (fun z : ℝ => Real.sinh z - z) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sinh.sub continuous_id).continuousOn
      · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
      · intro z _
        have hd : HasDerivAt (fun w : ℝ => Real.sinh w - w) (Real.cosh z - 1) z :=
          (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)
        rw [hd.deriv]; linarith [Real.one_le_cosh z]
    have hle := hm Set.self_mem_Ici hu hu
    simp only [Real.sinh_zero, sub_zero] at hle
    linarith
  have hcosh_lb : ∀ y ≥ 0, 1 + y ^ 2 / 2 ≤ Real.cosh y := by
    intro y hy
    have hm : MonotoneOn (fun u : ℝ => Real.cosh u - (1 + u ^ 2 / 2)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cosh.sub (by fun_prop)).continuousOn
      · exact (Real.differentiable_cosh.sub (by fun_prop)).differentiableOn
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        have hd : HasDerivAt (fun z : ℝ => Real.cosh z - (1 + z ^ 2 / 2)) (Real.sinh u - u) u := by
          have hsq : HasDerivAt (fun z : ℝ => 1 + z ^ 2 / 2) u u := by
            have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) u u := by
              convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1; norm_num
            convert (hasDerivAt_const u (1 : ℝ)).add h2 using 1; ring
          exact (Real.hasDerivAt_cosh u).sub hsq
        rw [hd.deriv]; linarith [hsinh_ge u hu0]
    have := hm Set.self_mem_Ici hy hy
    simp at this; linarith
  have hlb : x + x ^ 3 / 6 ≤ Real.sinh x := by
    have hm : MonotoneOn (fun u : ℝ => Real.sinh u - (u + u ^ 3 / 6)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sinh.sub (by fun_prop)).continuousOn
      · exact (Real.differentiable_sinh.sub (by fun_prop)).differentiableOn
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        have hd : HasDerivAt (fun z : ℝ => Real.sinh z - (z + z ^ 3 / 6))
            (Real.cosh u - (1 + u ^ 2 / 2)) u := by
          have hp : HasDerivAt (fun z : ℝ => z + z ^ 3 / 6) (1 + u ^ 2 / 2) u := by
            have h3 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (u ^ 2 / 2) u := by
              convert (hasDerivAt_pow 3 u).div_const (6 : ℝ) using 1; norm_num; ring
            exact (hasDerivAt_id' u).add h3
          exact (Real.hasDerivAt_sinh u).sub hp
        rw [hd.deriv]; linarith [hcosh_lb u hu0]
    have := hm Set.self_mem_Ici hx0 hx0
    simp at this; linarith
  have hcosh_le4 (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : Real.cosh z ≤ 4 := by
    rw [Real.cosh_eq]
    have he1 : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.mpr hz1
    have he2 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz0)
    linarith [Real.exp_one_lt_d9]
  have hsinh_le4 (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : Real.sinh z ≤ 4 * z := by
    have hm : MonotoneOn (fun t : ℝ => 4 * t - Real.sinh t) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact ((by fun_prop : Continuous fun t : ℝ => 4 * t).sub Real.continuous_sinh).continuousOn
      · exact ((by fun_prop : Differentiable ℝ fun t : ℝ => 4 * t).sub
          Real.differentiable_sinh).differentiableOn
      · intro t ht
        rw [interior_Icc] at ht
        have h4t : HasDerivAt (fun r : ℝ => 4 * r) 4 t := by
          simpa using (hasDerivAt_id' t).const_mul (4 : ℝ)
        have hd : HasDerivAt (fun r : ℝ => 4 * r - Real.sinh r) (4 - Real.cosh t) t :=
          h4t.sub (Real.hasDerivAt_sinh t)
        rw [hd.deriv]; linarith [hcosh_le4 t ht.1.le ht.2.le]
    have := hm (left_mem_Icc.mpr zero_le_one) ⟨hz0, hz1⟩ hz0
    simp at this; linarith
  have hcosh2 (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : Real.cosh w ≤ 1 + 2 * w ^ 2 := by
    have hm : MonotoneOn (fun v : ℝ => (1 + 2 * v ^ 2) - Real.cosh v) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact ((by fun_prop : Continuous fun v : ℝ => 1 + 2 * v ^ 2).sub
          Real.continuous_cosh).continuousOn
      · exact ((by fun_prop : Differentiable ℝ fun v : ℝ => 1 + 2 * v ^ 2).sub
          Real.differentiable_cosh).differentiableOn
      · intro v hv
        rw [interior_Icc] at hv
        have hd : HasDerivAt (fun t : ℝ => (1 + 2 * t ^ 2) - Real.cosh t)
            (4 * v - Real.sinh v) v := by
          have hq : HasDerivAt (fun t : ℝ => 1 + 2 * t ^ 2) (4 * v) v := by
            have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * v) v := by
              convert (hasDerivAt_pow 2 v).const_mul (2 : ℝ) using 1; norm_num; ring
            convert (hasDerivAt_const v (1 : ℝ)).add h2 using 1; ring
          exact hq.sub (Real.hasDerivAt_cosh v)
        rw [hd.deriv]; linarith [hsinh_le4 v hv.1.le hv.2.le]
    have := hm (left_mem_Icc.mpr zero_le_one) ⟨hw0, hw1⟩ hw0
    simp at this; linarith
  have hsinh2 (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : Real.sinh z ≤ z + 2 * z ^ 3 / 3 := by
    have hm : MonotoneOn (fun v : ℝ => (v + 2 * v ^ 3 / 3) - Real.sinh v) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact ((by fun_prop : Continuous fun v : ℝ => v + 2 * v ^ 3 / 3).sub
          Real.continuous_sinh).continuousOn
      · exact ((by fun_prop : Differentiable ℝ fun v : ℝ => v + 2 * v ^ 3 / 3).sub
          Real.differentiable_sinh).differentiableOn
      · intro v hv
        rw [interior_Icc] at hv
        have hd : HasDerivAt (fun t : ℝ => (t + 2 * t ^ 3 / 3) - Real.sinh t)
            ((1 + 2 * v ^ 2) - Real.cosh v) v := by
          have h3 : HasDerivAt (fun t : ℝ => t + 2 * t ^ 3 / 3) (1 + 2 * v ^ 2) v := by
            have hc : HasDerivAt (fun t : ℝ => 2 * t ^ 3 / 3) (2 * v ^ 2) v := by
              convert ((hasDerivAt_pow 3 v).const_mul (2 : ℝ)).div_const (3 : ℝ) using 1
              norm_num; ring
            exact (hasDerivAt_id' v).add hc
          exact h3.sub (Real.hasDerivAt_sinh v)
        rw [hd.deriv]; linarith [hcosh2 v hv.1.le hv.2.le]
    have := hm (left_mem_Icc.mpr zero_le_one) ⟨hz0, hz1⟩ hz0
    simp at this; linarith
  have hcosh_ub (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
      Real.cosh u ≤ 1 + u ^ 2 / 2 + u ^ 4 / 6 := by
    have hm : MonotoneOn (fun v : ℝ => (1 + v ^ 2 / 2 + v ^ 4 / 6) - Real.cosh v) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact ((by fun_prop : Continuous fun v : ℝ => 1 + v ^ 2 / 2 + v ^ 4 / 6).sub
          Real.continuous_cosh).continuousOn
      · exact ((by fun_prop : Differentiable ℝ fun v : ℝ => 1 + v ^ 2 / 2 + v ^ 4 / 6).sub
          Real.differentiable_cosh).differentiableOn
      · intro v hv
        rw [interior_Icc] at hv
        have hd : HasDerivAt (fun t : ℝ => (1 + t ^ 2 / 2 + t ^ 4 / 6) - Real.cosh t)
            ((v + 2 * v ^ 3 / 3) - Real.sinh v) v := by
          have h4 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 2 + t ^ 4 / 6)
              (v + 2 * v ^ 3 / 3) v := by
            have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) v v := by
              convert (hasDerivAt_pow 2 v).div_const (2 : ℝ) using 1; norm_num
            have h4' : HasDerivAt (fun t : ℝ => t ^ 4 / 6) (2 * v ^ 3 / 3) v := by
              convert (hasDerivAt_pow 4 v).div_const (6 : ℝ) using 1; norm_num; ring
            convert ((hasDerivAt_const v (1 : ℝ)).add h2).add h4' using 1; ring
          exact h4.sub (Real.hasDerivAt_cosh v)
        rw [hd.deriv]; linarith [hsinh2 v hv.1.le hv.2.le]
    have := hm (left_mem_Icc.mpr zero_le_one) ⟨hu0, hu1⟩ hu0
    simp at this; linarith
  have hub : Real.sinh x ≤ x + x ^ 3 / 6 + x ^ 5 / 30 := by
    have hm : MonotoneOn (fun v : ℝ => (v + v ^ 3 / 6 + v ^ 5 / 30) - Real.sinh v) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact ((by fun_prop : Continuous fun v : ℝ => v + v ^ 3 / 6 + v ^ 5 / 30).sub
          Real.continuous_sinh).continuousOn
      · exact ((by fun_prop : Differentiable ℝ fun v : ℝ => v + v ^ 3 / 6 + v ^ 5 / 30).sub
          Real.differentiable_sinh).differentiableOn
      · intro v hv
        rw [interior_Icc] at hv
        have hd : HasDerivAt (fun t : ℝ => (t + t ^ 3 / 6 + t ^ 5 / 30) - Real.sinh t)
            ((1 + v ^ 2 / 2 + v ^ 4 / 6) - Real.cosh v) v := by
          have h5 : HasDerivAt (fun t : ℝ => t + t ^ 3 / 6 + t ^ 5 / 30)
              (1 + v ^ 2 / 2 + v ^ 4 / 6) v := by
            have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (v ^ 2 / 2) v := by
              convert (hasDerivAt_pow 3 v).div_const (6 : ℝ) using 1; norm_num; ring
            have h5' : HasDerivAt (fun t : ℝ => t ^ 5 / 30) (v ^ 4 / 6) v := by
              convert (hasDerivAt_pow 5 v).div_const (30 : ℝ) using 1; norm_num; ring
            exact ((hasDerivAt_id' v).add h3).add h5'
          exact h5.sub (Real.hasDerivAt_sinh v)
        rw [hd.deriv]; linarith [hcosh_ub v hv.1.le hv.2.le]
    have := hm (left_mem_Icc.mpr zero_le_one) ⟨hx0, hx1⟩ hx0
    simp at this; linarith
  exact ⟨hlb, hub⟩

/-- Exact second moment of the canonical Petz twirling density: `∫ t² β₀(t) dt = 1 / 3`. -/
theorem integral_sq_mul_beta0 : (∫ t : ℝ, t ^ 2 * beta0 t) = 1 / 3 := by
  let ω : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hω_pos (n : ℕ) : 0 < ω n := by dsimp only [ω]; positivity
  have hω_le1 (n : ℕ) : ω n ≤ 1 := by
    dsimp only [ω]
    rw [div_le_one (by positivity)]
    linarith
  have hω_tend : Tendsto ω atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℕ → ℝ → ℝ := fun n t => beta0 t * (2 * (1 - Real.cos (ω n * t)) / (ω n) ^ 2)
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hc : Continuous (F n) := by
      unfold F
      exact continuous_beta0.mul
        ((continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).div_const _)
    exact hc.aestronglyMeasurable
  have hF_bound (n : ℕ) : ∀ᵐ t : ℝ, ‖F n t‖ ≤ t ^ 2 * beta0 t := by
    refine Eventually.of_forall fun t => ?_
    have hcos : 0 ≤ 1 - Real.cos (ω n * t) := sub_nonneg.mpr (Real.cos_le_one _)
    have hnonneg : 0 ≤ F n t :=
      mul_nonneg (beta0_pos t).le (div_nonneg (mul_nonneg two_pos.le hcos) (sq_nonneg _))
    rw [Real.norm_of_nonneg hnonneg]
    have htrig : 1 - Real.cos (ω n * t) ≤ (ω n * t) ^ 2 / 2 := by
      have hhalf : 1 - Real.cos (ω n * t) = 2 * Real.sin (ω n * t / 2) ^ 2 := by
        have h := Real.cos_two_mul (ω n * t / 2)
        have h2 : 2 * (ω n * t / 2) = ω n * t := by ring
        rw [h2] at h
        nlinarith [Real.sin_sq_add_cos_sq (ω n * t / 2)]
      rw [hhalf]
      have hs : Real.sin (ω n * t / 2) ^ 2 ≤ (ω n * t / 2) ^ 2 := by
        rw [← sq_abs (Real.sin _), ← sq_abs (ω n * t / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      nlinarith
    have hdiv : 2 * (1 - Real.cos (ω n * t)) / (ω n) ^ 2 ≤ t ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (hω_pos n))]
      nlinarith
    calc
      F n t = beta0 t * (2 * (1 - Real.cos (ω n * t)) / (ω n) ^ 2) := rfl
      _ ≤ beta0 t * t ^ 2 := mul_le_mul_of_nonneg_left hdiv (beta0_pos t).le
      _ = t ^ 2 * beta0 t := mul_comm _ _
  have hF_lim : ∀ᵐ t : ℝ, Tendsto (fun n => F n t) atTop (𝓝 (t ^ 2 * beta0 t)) := by
    refine Eventually.of_forall fun t => ?_
    have h1 : Tendsto (fun n => 2 * (1 - Real.cos (ω n * t)) / (ω n) ^ 2) atTop (𝓝 (t ^ 2)) := by
      by_cases ht : t = 0
      · subst ht
        simp only [mul_zero, Real.cos_zero, sub_self, zero_div, zero_pow two_ne_zero]
        exact tendsto_const_nhds
      · have htrig (n : ℕ) :
            2 * (1 - Real.cos (ω n * t)) / (ω n) ^ 2 =
              t ^ 2 * (Real.sin (ω n * t / 2) / (ω n * t / 2)) ^ 2 := by
          have hhalf : 1 - Real.cos (ω n * t) = 2 * Real.sin (ω n * t / 2) ^ 2 := by
            have h := Real.cos_two_mul (ω n * t / 2)
            have h2 : 2 * (ω n * t / 2) = ω n * t := by ring
            rw [h2] at h
            nlinarith [Real.sin_sq_add_cos_sq (ω n * t / 2)]
          rw [hhalf]
          have hw : ω n ≠ 0 := (hω_pos n).ne'
          field_simp [hw, ht]
        simp_rw [htrig]
        have hu : Tendsto (fun n => ω n * t / 2) atTop (𝓝 0) := by
          simpa using (hω_tend.mul_const t).div_const 2
        have hne : ∀ n, ω n * t / 2 ≠ 0 := fun n =>
          div_ne_zero (mul_ne_zero (hω_pos n).ne' ht) two_ne_zero
        have hlo : Tendsto (fun n => 1 - (ω n * t / 2) ^ 2 / 6) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.sub ((hu.pow 2).div_const 6)
        have hsinc : Tendsto (fun n => Real.sin (ω n * t / 2) / (ω n * t / 2)) atTop (𝓝 1) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
            (fun n => (sin_div_bounds (hne n)).1) (fun n => (sin_div_bounds (hne n)).2)
        simpa using (hsinc.pow 2).const_mul (t ^ 2)
    simpa only [F, mul_comm] using h1.const_mul (beta0 t)
  have hdom_tend := tendsto_integral_of_dominated_convergence
    (fun t => t ^ 2 * beta0 t) hF_meas integrable_sq_mul_beta0 hF_bound hF_lim
  have hF_eval (n : ℕ) :
      (∫ t : ℝ, F n t) = (2 / (ω n) ^ 2) * (1 - ω n / Real.sinh (ω n)) := by
    have hsplit : F n = fun t => (2 / (ω n) ^ 2) * (beta0 t - beta0 t * Real.cos (ω n * t)) := by
      funext t; unfold F; ring
    have hcos_int : Integrable (fun t : ℝ => beta0 t * Real.cos (ω n * t)) := by
      refine integrable_beta0.mono'
        (continuous_beta0.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [norm_mul, Real.norm_of_nonneg (beta0_pos t).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (beta0_pos t).le (Real.abs_cos_le_one _)
    rw [hsplit, integral_const_mul, integral_sub integrable_beta0 hcos_int,
      integral_beta0, integral_beta0_mul_cos (ω n)]
    simp only [(hω_pos n).ne', ↓reduceIte]
  have hrhs_tend :
      Tendsto (fun n => (2 / (ω n) ^ 2) * (1 - ω n / Real.sinh (ω n))) atTop (𝓝 (1 / 3 : ℝ)) := by
    have hlb (n : ℕ) : (1 / 3 : ℝ) * (1 / (1 + (ω n) ^ 2 / 6 + (ω n) ^ 4 / 30)) ≤
        (2 / (ω n) ^ 2) * (1 - ω n / Real.sinh (ω n)) := by
      have hx0 := hω_pos n
      have ⟨hs_lb, hs_ub⟩ := sinh_bounds_on_unit hx0.le (hω_le1 n)
      have hsh_pos : 0 < Real.sinh (ω n) := Real.sinh_pos_iff.mpr hx0
      have hden : Real.sinh (ω n) ≤ ω n * (1 + (ω n) ^ 2 / 6 + (ω n) ^ 4 / 30) := by linarith
      have hrewrite : (2 / (ω n) ^ 2) * (1 - ω n / Real.sinh (ω n)) =
          2 * (Real.sinh (ω n) - ω n) / ((ω n) ^ 2 * Real.sinh (ω n)) := by
        field_simp [hx0.ne', hsh_pos.ne']
      rw [hrewrite, le_div_iff₀ (mul_pos (sq_pos_of_pos hx0) hsh_pos)]
      have hpos_d : 0 < 1 + (ω n) ^ 2 / 6 + (ω n) ^ 4 / 30 := by positivity
      calc
        (1 / 3 : ℝ) * (1 / (1 + (ω n) ^ 2 / 6 + (ω n) ^ 4 / 30)) * ((ω n) ^ 2 * Real.sinh (ω n))
          ≤ (1 / 3 : ℝ) * (1 / (1 + (ω n) ^ 2 / 6 + (ω n) ^ 4 / 30)) *
              ((ω n) ^ 2 * (ω n * (1 + (ω n) ^ 2 / 6 + (ω n) ^ 4 / 30))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden (sq_nonneg _)) (by positivity)
        _ = (ω n) ^ 3 / 3 := by field_simp [hpos_d.ne']
        _ ≤ 2 * (Real.sinh (ω n) - ω n) := by linarith
    have hub (n : ℕ) : (2 / (ω n) ^ 2) * (1 - ω n / Real.sinh (ω n)) ≤
        (1 / 3 : ℝ) + (ω n) ^ 2 / 15 := by
      have hx0 := hω_pos n
      have ⟨hs_lb, hs_ub⟩ := sinh_bounds_on_unit hx0.le (hω_le1 n)
      have hsh_pos : 0 < Real.sinh (ω n) := Real.sinh_pos_iff.mpr hx0
      have hsh_ge : ω n ≤ Real.sinh (ω n) := by
        have h3 : 0 ≤ (ω n) ^ 3 := pow_nonneg hx0.le 3
        linarith
      have hrewrite : (2 / (ω n) ^ 2) * (1 - ω n / Real.sinh (ω n)) =
          2 * (Real.sinh (ω n) - ω n) / ((ω n) ^ 2 * Real.sinh (ω n)) := by
        field_simp [hx0.ne', hsh_pos.ne']
      rw [hrewrite, div_le_iff₀ (mul_pos (sq_pos_of_pos hx0) hsh_pos)]
      have h1 : 2 * (Real.sinh (ω n) - ω n) ≤ (ω n) ^ 3 / 3 + (ω n) ^ 5 / 15 := by linarith
      have h2 : (ω n) ^ 3 / 3 + (ω n) ^ 5 / 15 =
          ((1 / 3 : ℝ) + (ω n) ^ 2 / 15) * ((ω n) ^ 2 * ω n) := by ring
      have h3 : ((1 / 3 : ℝ) + (ω n) ^ 2 / 15) * ((ω n) ^ 2 * ω n) ≤
          ((1 / 3 : ℝ) + (ω n) ^ 2 / 15) * ((ω n) ^ 2 * Real.sinh (ω n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh_ge (sq_nonneg _)) (by positivity)
      linarith
    have hlo_lim : Tendsto (fun n => (1 / 3 : ℝ) * (1 / (1 + (ω n) ^ 2 / 6 + (ω n) ^ 4 / 30)))
        atTop (𝓝 (1 / 3 : ℝ)) := by
      have hden : Tendsto (fun n => 1 + (ω n) ^ 2 / 6 + (ω n) ^ 4 / 30) atTop (𝓝 (1 : ℝ)) := by
        simpa using ((tendsto_const_nhds.add ((hω_tend.pow 2).div_const 6)).add
          ((hω_tend.pow 4).div_const 30))
      have hdiv : Tendsto (fun n => (1 : ℝ) / (1 + (ω n) ^ 2 / 6 + (ω n) ^ 4 / 30))
          atTop (𝓝 (1 / 1 : ℝ)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
      simpa using hdiv.const_mul (1 / 3 : ℝ)
    have hhi_lim : Tendsto (fun n => (1 / 3 : ℝ) + (ω n) ^ 2 / 15) atTop (𝓝 (1 / 3 : ℝ)) := by
      simpa using tendsto_const_nhds.add ((hω_tend.pow 2).div_const 15)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim hlb hub
  simp_rw [hF_eval] at hdom_tend
  exact tendsto_nhds_unique hdom_tend hrhs_tend

#print axioms integral_beta0_mul_cos
#print axioms integral_beta0
#print axioms integral_sq_mul_beta0

end D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments
