/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Deriv]
   utility: none
   digest: A quantitative outer-depth estimate for the weighted sampling cost. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fin.Tuple.Basic

/-! The positive inner-weight summand supplies a uniform convexity bound in the outer
coordinate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual

open WeightedOuterTransitionSign
  (cost_differentiable partial_first_zero weighted_outer_transition_sign)

private theorem neg_log_sub_square_convex :
    ConvexOn ℝ (Ioc (0 : ℝ) 1) (fun x => -Real.log x - x ^ 2 / 2) := by
  have hderiv (x : ℝ) (hx : x ≠ 0) :
      HasDerivAt (fun y => -Real.log y - y ^ 2 / 2) (-x⁻¹ - x) x := by
    have hsq := ((hasDerivAt_id x).pow 2).div_const 2
    convert (Real.hasDerivAt_log hx).neg.sub hsq using 1
    · rfl
    · simp only [id_eq]
      ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc ..)
    (f' := fun x => -x⁻¹ - x) (f'' := fun x => 1 / x ^ 2 - 1) ?_ ?_ ?_ ?_
  · exact fun x hx => (hderiv x hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    exact (hderiv x (interior_subset hx).1.ne').hasDerivWithinAt
  · intro x hx
    have hx₀ : 0 < x := (interior_subset hx).1
    have h := (((hasDerivAt_id x).inv hx₀.ne').neg.sub (hasDerivAt_id x))
    convert h.hasDerivWithinAt using 1
    · rfl
    · simp only [id_eq, one_div, neg_div, neg_neg]
  · intro x hx
    have hx' : x ∈ Ioc (0 : ℝ) 1 := interior_subset hx
    have hsq : x ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hx'.1.le (sub_nonneg.mpr hx'.2),
      hx'.2]
    exact sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos hx'.1)).2 (by simpa using hsq))

private def innerWeightTerm (β : ℝ) (z : ℝ × ℝ) : ℝ :=
  β * (((1 - z.2) ^ 2 + 3) /
    (z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) * (2 - z.1 - z.2)))

private theorem inner_weight_term_floor {β : ℝ} (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ depthTriangle 1) :
    81 * β / 16 ≤ innerWeightTerm β z := by
  have ha : 0 < z.1 := hz.1
  have hab : z.1 < z.2 := hz.2.1
  have hb : z.2 ≤ 1 := hz.2.2
  have hb₀ : 0 < z.2 := ha.trans hab
  have hgap : 0 < z.2 - z.1 := sub_pos.mpr hab
  have hright : 0 < 2 - z.1 - z.2 := by linarith
  have hparts : (2 - z.1) * (2 - z.1 - z.2) ≤ 4 := by
    calc
      _ ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) hright.le (by norm_num)
      _ = 4 := by norm_num
  have hcubic : 27 * (z.1 ^ 2 * (z.2 - z.1)) ≤ 4 := by
    have hcube : z.2 ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ hb₀.le hb 3
    have hs := mul_nonneg (sq_nonneg (3 * z.1 - 2 * z.2))
      (show 0 ≤ 3 * z.1 + z.2 by positivity)
    nlinarith only [hcube, hs]
  have hden : 0 < z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) * (2 - z.1 - z.2) :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos ha) (by linarith)) hgap) hright
  have hmax : 81 * (z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) * (2 - z.1 - z.2)) ≤ 48 := by
    have hm := mul_le_mul (show z.1 ^ 2 * (z.2 - z.1) ≤ 4 / 27 by linarith)
      hparts (mul_nonneg (by linarith : 0 ≤ 2 - z.1) hright.le)
      (by norm_num)
    linarith only [show z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) * (2 - z.1 - z.2) =
      (z.1 ^ 2 * (z.2 - z.1)) * ((2 - z.1) * (2 - z.1 - z.2)) by ring, hm]
  unfold innerWeightTerm
  rw [← mul_div_assoc, le_div_iff₀ hden]
  nlinarith only [mul_le_mul_of_nonneg_left hmax hβ.le,
    mul_nonneg hβ.le (sq_nonneg (1 - z.2))]


private theorem log_inner_weight_sub_quadratic_convex {β : ℝ} (hβ : 0 < β)
    (Q : ℝ × ℝ → ℝ)
    (hsq : ConvexOn ℝ (depthTriangle 1)
      (fun z => z.1 ^ 2 + (z.2 - z.1) ^ 2 / 2 - Q z)) :
    ConvexOn ℝ (depthTriangle 1) (fun z => Real.log (innerWeightTerm β z) - Q z) := by
  let a : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
  let b : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
  let c (k : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ k
  let S := depthTriangle 1
  have hS : Convex ℝ S :=
    (transformedCost_strictConvex (α := 0) (β := 1) (γ := 0)
      le_rfl zero_lt_one le_rfl).1
  have ha (z : ℝ × ℝ) (hz : z ∈ S) : a z ∈ Ioc (0 : ℝ) 1 :=
    ⟨hz.1, hz.2.1.le.trans hz.2.2⟩
  have hgap (z : ℝ × ℝ) (hz : z ∈ S) : (b - a) z ∈ Ioc (0 : ℝ) 1 := by
    change z.2 - z.1 ∈ Ioc (0 : ℝ) 1
    exact ⟨sub_pos.mpr hz.2.1, by linarith [hz.1, hz.2.2]⟩
  have hleft (z : ℝ × ℝ) (hz : z ∈ S) : 0 < (c 2 - a) z := by
    change 0 < 2 - z.1
    linarith [hz.2.1, hz.2.2]
  have hright (z : ℝ × ℝ) (hz : z ∈ S) : 0 < (c 2 - a - b) z := by
    change 0 < 2 - z.1 - z.2
    linarith [hz.2.1, hz.2.2]
  have hqa := ConvexOn.smul (show (0 : ℝ) ≤ 2 by norm_num)
    ((neg_log_sub_square_convex.comp_affineMap a).subset ha hS)
  have hqgap := (neg_log_sub_square_convex.comp_affineMap (b - a)).subset hgap hS
  have hn := log_quad_affine_convex hS (c 1 - b) (fun z hz => by
    change 1 - z.2 ∈ Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr hz.2.2, by linarith [hz.1, hz.2.1]⟩)
  have hl := neglog_affine_convex hS (c 2 - a) hleft
  have hr := neglog_affine_convex hS (c 2 - a - b) hright
  refine (((((hqa.add hqgap).add hsq).add hn).add hl).add hr).add_const (Real.log β)
    |>.congr ?_
  intro z hz
  have h1 : 0 < z.1 := (ha z hz).1
  have h2 : 0 < 2 - z.1 := hleft z hz
  have h3 : 0 < z.2 - z.1 := (hgap z hz).1
  have h4 : 0 < 2 - z.1 - z.2 := hright z hz
  have hN : 0 < (1 - z.2) ^ 2 + 3 := by positivity
  change 2 * (-Real.log z.1 - z.1 ^ 2 / 2) +
        (-Real.log (z.2 - z.1) - (z.2 - z.1) ^ 2 / 2) +
        (z.1 ^ 2 + (z.2 - z.1) ^ 2 / 2 - Q z) + Real.log ((1 - z.2) ^ 2 + 3) +
        (-Real.log (2 - z.1)) + (-Real.log (2 - z.1 - z.2)) + Real.log β =
      Real.log (innerWeightTerm β z) - Q z
  unfold innerWeightTerm
  rw [Real.log_mul hβ.ne' (div_pos hN (by positivity)).ne',
    Real.log_div hN.ne' (by positivity : 0 < z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) *
      (2 - z.1 - z.2)).ne',
    Real.log_mul (by positivity) h4.ne', Real.log_mul (by positivity) h3.ne',
    Real.log_mul (by positivity) h2.ne', Real.log_pow]
  ring


private theorem log_inner_weight_sub_square_convex {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ (depthTriangle 1)
      (fun z => Real.log (innerWeightTerm β z) - z.2 ^ 2 / 3) := by
  apply log_inner_weight_sub_quadratic_convex hβ
  let a : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
  let b : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
  have hS := (transformedCost_strictConvex (α := 0) (β := 1) (γ := 0)
    le_rfl zero_lt_one le_rfl).1
  have hq : ConvexOn ℝ (univ : Set ℝ) (fun t => t ^ 2) := Even.convexOn_pow (by decide)
  refine (ConvexOn.smul (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    ((hq.comp_affineMap (a - (1 / 3 : ℝ) • b)).subset (fun _ _ => mem_univ _) hS)).congr ?_
  intro z _
  change 3 / 2 * (z.1 - 1 / 3 * z.2) ^ 2 = z.1 ^ 2 + (z.2 - z.1) ^ 2 / 2 - z.2 ^ 2 / 3
  ring

private theorem log_inner_weight_sub_joint_square_convex {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ (depthTriangle 1)
      (fun z => Real.log (innerWeightTerm β z) - (z.1 ^ 2 + z.2 ^ 2) / 4) := by
  apply log_inner_weight_sub_quadratic_convex hβ
  let a : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
  let b : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
  have hS := (transformedCost_strictConvex (α := 0) (β := 1) (γ := 0)
    le_rfl zero_lt_one le_rfl).1
  have hq : ConvexOn ℝ (univ : Set ℝ) (fun t => t ^ 2) := Even.convexOn_pow (by decide)
  have hsq₁ := (hq.comp_affineMap ((2 : ℝ) • a - b)).subset (fun _ _ => mem_univ _) hS
  have hsq₂ := (hq.comp_affineMap a).subset (fun _ _ => mem_univ _) hS
  refine (ConvexOn.smul (show (0 : ℝ) ≤ 1 / 4 by norm_num) (hsq₁.add hsq₂)).congr ?_
  intro z _
  change 1 / 4 * ((2 * z.1 - z.2) ^ 2 + z.1 ^ 2) =
    z.1 ^ 2 + (z.2 - z.1) ^ 2 / 2 - (z.1 ^ 2 + z.2 ^ 2) / 4
  ring

private theorem inner_weight_sub_quadratic_convex {β : ℝ} (hβ : 0 < β)
    (Q : ℝ × ℝ → ℝ) (hQ : ConvexOn ℝ (depthTriangle 1) Q)
    (hc : ConvexOn ℝ (depthTriangle 1) (fun z => Real.log (innerWeightTerm β z) - Q z)) :
    ConvexOn ℝ (depthTriangle 1) (fun z => innerWeightTerm β z - (81 * β / 16) * Q z) := by
  refine ⟨hc.1, ?_⟩
  intro x hx y hy θ η hθ hη hsum
  let z := θ • x + η • y
  let w := innerWeightTerm β
  let m := θ * Real.log (w x) + η * Real.log (w y)
  let d := θ * Q x + η * Q y - Q z
  have hz : z ∈ depthTriangle 1 := hc.1 hx hy hθ hη hsum
  have hpos (v : ℝ × ℝ) (hv : v ∈ depthTriangle 1) : 0 < w v :=
    (by positivity : 0 < 81 * β / 16).trans_le (inner_weight_term_floor hβ hv)
  have hd : 0 ≤ d := sub_nonneg.mpr (hQ.2 hx hy hθ hη hsum)
  have hj := hc.2 hx hy hθ hη hsum
  change Real.log (w z) - Q z ≤
    θ * (Real.log (w x) - Q x) + η * (Real.log (w y) - Q y) at hj
  have hlog : Real.log (w z) + d ≤ m := by dsimp [m]; linarith
  have hbridge : w z + 81 * β / 16 * d ≤ Real.exp m := by
    have hm := Real.exp_le_exp.mpr hlog
    rw [Real.exp_add, Real.exp_log (hpos z hz)] at hm
    have hd' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (hpos z hz).le
    have hf := mul_le_mul_of_nonneg_right (inner_weight_term_floor hβ hz) hd
    linarith
  have hexp := convexOn_exp.2 (mem_univ (Real.log (w x))) (mem_univ (Real.log (w y)))
    hθ hη hsum
  change Real.exp m ≤ θ * Real.exp (Real.log (w x)) + η * Real.exp (Real.log (w y)) at hexp
  rw [Real.exp_log (hpos x hx), Real.exp_log (hpos y hy)] at hexp
  change w z - 81 * β / 16 * Q z ≤
    θ * (w x - 81 * β / 16 * Q x) + η * (w y - 81 * β / 16 * Q y)
  dsimp [d] at hbridge
  linarith only [hbridge.trans hexp]


private theorem inner_weight_sub_outer_square_convex {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ (depthTriangle 1)
      (fun z => innerWeightTerm β z - 27 * β / 16 * z.2 ^ 2) := by
  have hlog := log_inner_weight_sub_square_convex hβ
  have hq : ConvexOn ℝ (univ : Set ℝ) (fun t => t ^ 2) := Even.convexOn_pow (by decide)
  have hs := (hq.comp_affineMap (AffineMap.snd : (ℝ × ℝ) →ᵃ[ℝ] ℝ)).subset
    (fun _ _ => mem_univ _) hlog.1
  have hQ : ConvexOn ℝ (depthTriangle 1) (fun z : ℝ × ℝ => z.2 ^ 2 / 3) :=
    (ConvexOn.smul (show (0 : ℝ) ≤ 1 / 3 by norm_num) hs).congr (fun z _ => by
      change 1 / 3 * z.2 ^ 2 = z.2 ^ 2 / 3
      ring)
  refine (inner_weight_sub_quadratic_convex hβ _ hQ hlog).congr ?_
  intro z _
  ring

private theorem inner_weight_sub_joint_square_convex {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ (depthTriangle 1)
      (fun z => innerWeightTerm β z - 81 * β / 64 * (z.1 ^ 2 + z.2 ^ 2)) := by
  have hlog := log_inner_weight_sub_joint_square_convex hβ
  have hq : ConvexOn ℝ (univ : Set ℝ) (fun t => t ^ 2) := Even.convexOn_pow (by decide)
  have hf := (hq.comp_affineMap (AffineMap.fst : (ℝ × ℝ) →ᵃ[ℝ] ℝ)).subset
    (fun _ _ => mem_univ _) hlog.1
  have hs := (hq.comp_affineMap (AffineMap.snd : (ℝ × ℝ) →ᵃ[ℝ] ℝ)).subset
    (fun _ _ => mem_univ _) hlog.1
  have hQ : ConvexOn ℝ (depthTriangle 1) (fun z : ℝ × ℝ => (z.1 ^ 2 + z.2 ^ 2) / 4) :=
    (ConvexOn.smul (show (0 : ℝ) ≤ 1 / 4 by norm_num) (hf.add hs)).congr (fun z _ => by
      change 1 / 4 * (z.1 ^ 2 + z.2 ^ 2) = (z.1 ^ 2 + z.2 ^ 2) / 4
      ring)
  refine (inner_weight_sub_quadratic_convex hβ _ hQ hlog).congr ?_
  intro z _
  ring

private theorem cost_sub_outer_square_convex {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) :
    ConvexOn ℝ (depthTriangle 1)
      (fun z => transformedCost α β γ z - 27 * β / 16 * z.2 ^ 2) := by
  have hbase := (transformedCost_strictConvex_of_positive hα.le (β := 0)
    le_rfl hγ (.inl hα)).convexOn
  refine (hbase.add (inner_weight_sub_outer_square_convex hβ)).congr ?_
  intro z _
  simp only [Pi.add_apply, transformedCost, innerWeightTerm, zero_mul, add_zero]
  ring

private theorem outer_slope_le {α β γ a₁ b₁ a₂ b₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hb₁ : b₁ ∈ Ioo 0 1) (hb₂ : b₂ ∈ Ioo 0 1) (hlt : b₁ < b₂)
    (ha₁ : a₁ ∈ Ioo 0 b₁) (ha₂ : a₂ ∈ Ioo 0 b₂)
    (hm₁ : IsMinOn (fun x => transformedCost α β γ (x, b₁)) (Ioo 0 b₁) a₁)
    (hm₂ : IsMinOn (fun x => transformedCost α β γ (x, b₂)) (Ioo 0 b₂) a₂) :
    27 * β / 8 * (b₂ - b₁) ≤
      fderiv ℝ (transformedCost α β γ) (a₂, b₂) ((0, 1) : ℝ × ℝ) -
        fderiv ℝ (transformedCost α β γ) (a₁, b₁) ((0, 1) : ℝ × ℝ) := by
  let F := transformedCost α β γ
  let z : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap (a₁, b₁) (a₂, b₂)
  let d : ℝ × ℝ := (a₂ - a₁, b₂ - b₁)
  let C := 27 * β / 16
  let f := fun r : ℝ => F (z r) - C * (z r).2 ^ 2
  have hc := cost_sub_outer_square_convex hα hβ hγ
  have hz (r : ℝ) (hr : r ∈ Icc 0 1) : z r ∈ depthTriangle 1 := by
    have h1 : (a₁, b₁) ∈ depthTriangle 1 := ⟨ha₁.1, ha₁.2, hb₁.2.le⟩
    have h2 : (a₂, b₂) ∈ depthTriangle 1 := ⟨ha₂.1, ha₂.2, hb₂.2.le⟩
    simpa only [z, AffineMap.lineMap_apply_module] using
      hc.1 h1 h2 (sub_nonneg.mpr hr.2) hr.1 (by ring : 1 - r + r = 1)
  have hf : ConvexOn ℝ (Icc 0 1) f := (hc.comp_affineMap z).subset hz (convex_Icc ..)
  have hzd (r : ℝ) : HasDerivAt (fun t => z t) d r := by
    simpa only [z, d, AffineMap.lineMap_apply_module', Prod.sub_def, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul, id_eq, one_mul] using
      (((hasDerivAt_id r).mul_const (a₂ - a₁)).add_const a₁).prodMk
        (((hasDerivAt_id r).mul_const (b₂ - b₁)).add_const b₁)
  have hfd (r : ℝ) (hr : r ∈ Icc 0 1) :
      HasDerivAt f (fderiv ℝ F (z r) d - C * (2 * (z r).2 * d.2)) r := by
    have hz' := hz r hr
    have hF : HasFDerivAt F (fderiv ℝ F (z r)) (z r) := by
      have h := cost_differentiable (α := α) (β := β) (γ := γ) (a := (z r).1)
        (b := (z r).2) ⟨hz'.1, hz'.2.1⟩ hz'.2.2
      simpa only [Prod.mk.eta] using h.hasFDerivAt
    have hsd : HasDerivAt (fun t => (z t).2) d.2 r := by
      simpa only [z, d, AffineMap.lineMap_apply_module', Prod.sub_def, Prod.smul_mk,
        Prod.mk_add_mk, smul_eq_mul, id_eq, one_mul] using
        ((hasDerivAt_id r).mul_const (b₂ - b₁)).add_const b₁
    convert (hF.comp_hasDerivAt r (hzd r)).sub ((hsd.pow 2).const_mul C) using 1
    · rfl
    · norm_num [Nat.reduceSub]
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hm := hf.monotoneOn_deriv (fun r hr => (hfd r hr).differentiableAt)
    h0 h1 (by norm_num : (0 : ℝ) ≤ 1)
  rw [(hfd 0 h0).deriv, (hfd 1 h1).deriv] at hm
  simp only [z, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hm
  have hd : d = (a₂ - a₁) • ((1, 0) : ℝ × ℝ) + (b₂ - b₁) • ((0, 1) : ℝ × ℝ) := by
    apply Prod.ext <;> simp [d]
  have hL : fderiv ℝ F (a₁, b₁) ((1, 0) : ℝ × ℝ) = 0 :=
    partial_first_zero ha₁ hb₁.2.le hm₁
  have hR : fderiv ℝ F (a₂, b₂) ((1, 0) : ℝ × ℝ) = 0 :=
    partial_first_zero ha₂ hb₂.2.le hm₂
  have hstep : d.2 = b₂ - b₁ := rfl
  rw [hstep, hd, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hL, hR] at hm
  simp only [smul_eq_mul, mul_zero, zero_add, C] at hm
  change 27 * β / 8 * (b₂ - b₁) ≤
    fderiv ℝ F (a₂, b₂) ((0, 1) : ℝ × ℝ) - fderiv ℝ F (a₁, b₁) ((0, 1) : ℝ × ℝ)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith only [hm]


/-- The outer derivative residual controls the physical scale-one threshold. -/
theorem weighted_outer_residual {α : ℝ} :
    let readCost := fun input : ℝ × (ℝ × (ℝ × ℝ)) =>
      transformedCost α input.1 input.2.1 input.2.2
    ∀ {β γ : ℝ}, 0 ≤ γ → γ < α → 0 < β →
    let F := fun z => readCost (β, γ, z)
    ∃ X : ℝ → ℝ, ∃ bStar : ℝ,
      (∀ b ∈ Ioo 0 1, X b ∈ Ioo 0 b ∧ IsMinOn (fun a => F (a, b)) (Ioo 0 b) (X b)) ∧
      let G := fun b => fderiv ℝ F (X b, b) ((0, 1) : ℝ × ℝ)
      bStar ∈ Ioo 0 1 ∧ G bStar = 0 ∧
      (∀ b₁ ∈ Ioo 0 1, ∀ b₂ ∈ Ioo 0 1, b₁ < b₂ →
        27 * β / 8 * (b₂ - b₁) ≤ G b₂ - G b₁) ∧
      ∀ b ∈ Ioo 0 1,
        |b - bStar| ≤ 8 * |G b| / (27 * β) ∧
        |physicalDepth b - physicalDepth bStar| ≤ 16 * |G b| / (27 * β) := by
  intro readCost β γ hγ hγα hβ
  dsimp only [readCost]
  obtain ⟨X, bStar, _, hX, hbStar, hz, _, _⟩ :=
    (@weighted_outer_transition_sign α) (β := β) (γ := γ) hγ hγα hβ
  let F := transformedCost α β γ
  let G := fun b => fderiv ℝ F (X b, b) ((0, 1) : ℝ × ℝ)
  have hs (b₁ : ℝ) (hb₁ : b₁ ∈ Ioo 0 1) (b₂ : ℝ) (hb₂ : b₂ ∈ Ioo 0 1) (hlt : b₁ < b₂) :
      27 * β / 8 * (b₂ - b₁) ≤ G b₂ - G b₁ :=
    outer_slope_le (hγ.trans_lt hγα) hβ hγ hb₁ hb₂ hlt
      (hX _ hb₁).1 (hX _ hb₂).1 (hX _ hb₁).2 (hX _ hb₂).2
  change G bStar = 0 at hz
  refine ⟨X, bStar, hX, hbStar, hz, hs, ?_⟩
  intro b hb
  have hres : 27 * β / 8 * |b - bStar| ≤ |G b| := by
    rcases lt_trichotomy b bStar with hlt | heq | hgt
    · have h := hs b hb bStar hbStar hlt
      rw [hz, zero_sub] at h
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      exact h.trans (neg_le_abs _)
    · simp [heq, hz]
    · have h := hs bStar hbStar b hb hgt
      rw [hz, sub_zero] at h
      rw [abs_of_pos (sub_pos.mpr hgt)]
      exact h.trans (le_abs_self _)
  have hbound : |b - bStar| ≤ 8 * |G b| / (27 * β) := by
    apply (le_div_iff₀ (by positivity : 0 < 27 * β)).2
    linarith only [hres]
  refine ⟨hbound, ?_⟩
  have he : physicalDepth b - physicalDepth bStar = (b - bStar) * (2 - b - bStar) := by
    unfold physicalDepth
    ring
  have hscale : 0 ≤ 2 - b - bStar := by linarith [hb.2, hbStar.2]
  rw [he, abs_mul, abs_of_nonneg hscale]
  calc
    _ ≤ |b - bStar| * 2 := mul_le_mul_of_nonneg_left (by linarith [hb.1, hbStar.1]) (abs_nonneg _)
    _ ≤ (8 * |G b| / (27 * β)) * 2 := mul_le_mul_of_nonneg_right hbound (by norm_num)
    _ = _ := by ring

private theorem cost_sub_joint_square_convex {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) :
    ConvexOn ℝ (depthTriangle 1)
      (fun z => transformedCost α β γ z - 81 * β / 64 * (z.1 ^ 2 + z.2 ^ 2)) := by
  have hbase := (transformedCost_strictConvex_of_positive hα.le (β := 0)
    le_rfl hγ (.inl hα)).convexOn
  refine (hbase.add (inner_weight_sub_joint_square_convex hβ)).congr ?_
  intro z _
  simp only [Pi.add_apply, transformedCost, innerWeightTerm, zero_mul, add_zero]
  ring


private theorem derivative_pair_bound {α β γ a₁ b₁ a₂ b₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hb₁ : b₁ ∈ Ioo 0 1) (hb₂ : b₂ ∈ Ioo 0 1)
    (ha₁ : a₁ ∈ Ioo 0 b₁) (ha₂ : a₂ ∈ Ioo 0 b₂)
    (h1a : fderiv ℝ (transformedCost α β γ) (a₁, b₁) ((1, 0) : ℝ × ℝ) = 0)
    (h1b : fderiv ℝ (transformedCost α β γ) (a₁, b₁) ((0, 1) : ℝ × ℝ) = 0) :
    (81 * β / 32) * ((a₂ - a₁) ^ 2 + (b₂ - b₁) ^ 2) ≤
      fderiv ℝ (transformedCost α β γ) (a₂, b₂) ((1, 0) : ℝ × ℝ) * (a₂ - a₁) +
      fderiv ℝ (transformedCost α β γ) (a₂, b₂) ((0, 1) : ℝ × ℝ) * (b₂ - b₁) := by
  let F := transformedCost α β γ
  let z : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap (a₁, b₁) (a₂, b₂)
  let d : ℝ × ℝ := (a₂ - a₁, b₂ - b₁)
  let C := 81 * β / 64
  let f := fun r : ℝ => F (z r) - C * ((z r).1 ^ 2 + (z r).2 ^ 2)
  have hc := cost_sub_joint_square_convex hα hβ hγ
  have hz (r : ℝ) (hr : r ∈ Icc 0 1) : z r ∈ depthTriangle 1 := by
    have h1 : (a₁, b₁) ∈ depthTriangle 1 := ⟨ha₁.1, ha₁.2, hb₁.2.le⟩
    have h2 : (a₂, b₂) ∈ depthTriangle 1 := ⟨ha₂.1, ha₂.2, hb₂.2.le⟩
    simpa only [z, AffineMap.lineMap_apply_module] using
      hc.1 h1 h2 (sub_nonneg.mpr hr.2) hr.1 (by ring : 1 - r + r = 1)
  have hf : ConvexOn ℝ (Icc 0 1) f := (hc.comp_affineMap z).subset hz (convex_Icc ..)
  have hzd (r : ℝ) : HasDerivAt (fun t => z t) d r := by
    simpa only [z, d, AffineMap.lineMap_apply_module', Prod.sub_def, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul, id_eq, one_mul] using
      (((hasDerivAt_id r).mul_const (a₂ - a₁)).add_const a₁).prodMk
        (((hasDerivAt_id r).mul_const (b₂ - b₁)).add_const b₁)
  have hfd (r : ℝ) (hr : r ∈ Icc 0 1) :
      HasDerivAt f (fderiv ℝ F (z r) d - C * (2 * (z r).1 * d.1 + 2 * (z r).2 * d.2)) r := by
    have hz' := hz r hr
    have hF : HasFDerivAt F (fderiv ℝ F (z r)) (z r) := by
      have h := cost_differentiable (α := α) (β := β) (γ := γ) (a := (z r).1)
        (b := (z r).2) ⟨hz'.1, hz'.2.1⟩ hz'.2.2
      simpa only [Prod.mk.eta] using h.hasFDerivAt
    have hfst : HasDerivAt (fun t => (z t).1) d.1 r := by
      simpa only [z, d, AffineMap.lineMap_apply_module', Prod.sub_def, Prod.smul_mk,
        Prod.mk_add_mk, smul_eq_mul, id_eq, one_mul] using
        ((hasDerivAt_id r).mul_const (a₂ - a₁)).add_const a₁
    have hsnd : HasDerivAt (fun t => (z t).2) d.2 r := by
      simpa only [z, d, AffineMap.lineMap_apply_module', Prod.sub_def, Prod.smul_mk,
        Prod.mk_add_mk, smul_eq_mul, id_eq, one_mul] using
        ((hasDerivAt_id r).mul_const (b₂ - b₁)).add_const b₁
    convert (hF.comp_hasDerivAt r (hzd r)).sub
      (((hfst.pow 2).add (hsnd.pow 2)).const_mul C) using 1
    · rfl
    · norm_num [Nat.reduceSub]
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hm := hf.monotoneOn_deriv (fun r hr => (hfd r hr).differentiableAt)
    h0 h1 (by norm_num : (0 : ℝ) ≤ 1)
  rw [(hfd 0 h0).deriv, (hfd 1 h1).deriv] at hm
  simp only [z, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hm
  have hd : d = (a₂ - a₁) • ((1, 0) : ℝ × ℝ) + (b₂ - b₁) • ((0, 1) : ℝ × ℝ) := by
    apply Prod.ext <;> simp [d]
  have hda : d.1 = a₂ - a₁ := rfl
  have hdb : d.2 = b₂ - b₁ := rfl
  change fderiv ℝ F (a₁, b₁) ((1, 0) : ℝ × ℝ) = 0 at h1a
  change fderiv ℝ F (a₁, b₁) ((0, 1) : ℝ × ℝ) = 0 at h1b
  rw [hda, hdb, hd, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1a, h1b] at hm
  simp only [smul_eq_mul, mul_zero, add_zero, C] at hm
  change _ ≤ fderiv ℝ F (a₂, b₂) ((1, 0) : ℝ × ℝ) * (a₂ - a₁) +
    fderiv ℝ F (a₂, b₂) ((0, 1) : ℝ × ℝ) * (b₂ - b₁)
  linarith only [hm]

private theorem euclidean_error_le {m x y p q : ℝ} (hm : 0 < m)
    (h : m * (x ^ 2 + y ^ 2) ≤ p * x + q * y) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt (p ^ 2 + q ^ 2) / m := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 2))
    ![p, q] ![x, y]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcs
  let s := Real.sqrt (x ^ 2 + y ^ 2)
  have hs : s ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hzero : s = 0
  · change s ≤ _
    rw [hzero]
    positivity
  · have hpos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    apply (le_div_iff₀ hm).2
    apply le_of_mul_le_mul_right _ hpos
    change s * m * s ≤ Real.sqrt (p ^ 2 + q ^ 2) * s
    calc
      s * m * s = m * (x ^ 2 + y ^ 2) := by rw [← hs]; ring
      _ ≤ p * x + q * y := h
      _ ≤ Real.sqrt (p ^ 2 + q ^ 2) * s := hcs

/-- Certified bounds on both partial derivatives at a trial pair bound both physical depth errors. -/
theorem weighted_trial_gradient_certificate {α : ℝ} :
    let readCost := fun input : ℝ × (ℝ × (ℝ × ℝ)) =>
      transformedCost α input.1 input.2.1 input.2.2
    ∀ {β γ : ℝ}, 0 ≤ γ → γ < α → 0 < β →
    let F := fun z => readCost (β, γ, z)
    ∃ aStar : ℝ, ∃ bStar ∈ Ioo (0 : ℝ) 1,
      aStar ∈ Ioo 0 bStar ∧
      IsMinOn (fun a => F (a, bStar)) (Ioo 0 bStar) aStar ∧
      fderiv ℝ F (aStar, bStar) ((0, 1) : ℝ × ℝ) = 0 ∧
      ∀ {a b ra rb : ℝ}, b ∈ Ioo 0 1 → a ∈ Ioo 0 b →
        |fderiv ℝ F (a, b) ((1, 0) : ℝ × ℝ)| ≤ ra →
        |fderiv ℝ F (a, b) ((0, 1) : ℝ × ℝ)| ≤ rb →
        |physicalDepth a - physicalDepth aStar| ≤ 64 / (81 * β) * Real.sqrt (ra ^ 2 + rb ^ 2) ∧
        |physicalDepth b - physicalDepth bStar| ≤ 64 / (81 * β) * Real.sqrt (ra ^ 2 + rb ^ 2) := by
  intro readCost β γ hγ hγα hβ
  dsimp only [readCost]
  obtain ⟨X, bStar, _, hX, hbStar, hG, _, _⟩ :=
    (@weighted_outer_transition_sign α) (β := β) (γ := γ) hγ hγα hβ
  obtain ⟨haStar, hmStar⟩ := hX bStar hbStar
  refine ⟨X bStar, bStar, hbStar, haStar, hmStar, hG, ?_⟩
  intro a b ra rb hb ha hra hrb
  let F := transformedCost α β γ
  let P := fderiv ℝ F (a, b) ((1, 0) : ℝ × ℝ)
  let Q := fderiv ℝ F (a, b) ((0, 1) : ℝ × ℝ)
  have hA := partial_first_zero haStar hbStar.2.le hmStar
  have hS := derivative_pair_bound (hγ.trans_lt hγα) hβ hγ hbStar hb haStar ha hA hG
  have hd := euclidean_error_le (m := 81 * β / 32) (by positivity) hS
  change |P| ≤ ra at hra
  change |Q| ≤ rb at hrb
  have hP : P ^ 2 ≤ ra ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg P) hra 2
  have hQ : Q ^ 2 ≤ rb ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Q) hrb 2
  have hd' := hd.trans (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (add_le_add hP hQ)) (by positivity : 0 ≤ 81 * β / 32))
  have physical_bound {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
      (hxy : |x - y| ≤ Real.sqrt ((a - X bStar) ^ 2 + (b - bStar) ^ 2)) :
      |physicalDepth x - physicalDepth y| ≤ 64 / (81 * β) * Real.sqrt (ra ^ 2 + rb ^ 2) := by
    have hfactor : physicalDepth x - physicalDepth y = (x-y) * (2-x-y) := by
      unfold physicalDepth
      ring
    have hscale : 0 ≤ 2-x-y := by linarith [hx.2, hy.2]
    rw [hfactor, abs_mul, abs_of_nonneg hscale]
    calc
      _ ≤ |x-y| * 2 := mul_le_mul_of_nonneg_left (by linarith [hx.1, hy.1]) (abs_nonneg _)
      _ ≤ (Real.sqrt (ra ^ 2 + rb ^ 2) / (81 * β / 32)) * 2 :=
        mul_le_mul_of_nonneg_right (hxy.trans hd') (by norm_num)
      _ = _ := by ring
  exact ⟨physical_bound ⟨ha.1, ha.2.trans hb.2⟩ ⟨haStar.1, haStar.2.trans hbStar.2⟩
      (Real.abs_le_sqrt (by nlinarith only [sq_nonneg (b - bStar)])),
    physical_bound hb hbStar (Real.abs_le_sqrt (by nlinarith only [sq_nonneg (a - X bStar)]))⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual
