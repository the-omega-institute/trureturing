/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedCurvature
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Function]
   utility: none
   digest: Inverse fifth-power joint curvature bounds sharpen capped sampling trial certificates. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedTrial
import Mathlib.Analysis.Convex.Function

/-! The capped weighted sampling cost has joint curvature of order the inverse fifth power of the cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterTransitionSign
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature

open WeightedCappedTrial (capped_residual_bound)

private theorem neg_log_sub_scaled_square_convex {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ioc (0 : ℝ) c) (fun x => -Real.log x - x ^ 2 / (2 * c ^ 2)) := by
  let normalize : ℝ →ᵃ[ℝ] ℝ := (c⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap
  have heq (x : ℝ) : normalize x = x / c := by
    change c⁻¹ * x = x / c
    rw [div_eq_mul_inv, mul_comm]
  have hMap : Ioc (0 : ℝ) c ⊆ normalize ⁻¹' Ioc (0 : ℝ) 1 := by
    intro x hx
    change normalize x ∈ Ioc (0 : ℝ) 1
    rw [heq]
    exact ⟨div_pos hx.1 hc, (div_le_one hc).2 hx.2⟩
  have hNorm := (neg_log_sub_square_convex.comp_affineMap normalize).subset hMap (convex_Ioc ..)
  refine (hNorm.add_const (-Real.log c)).congr ?_
  intro x hx
  change -Real.log (normalize x) - (normalize x) ^ 2 / 2 + -Real.log c =
    -Real.log x - x ^ 2 / (2 * c ^ 2)
  rw [heq, Real.log_div hx.1.ne' hc.ne', div_pow]
  ring

private theorem inner_weight_scaled_floor {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hcOne : c ≤ 1) {z : ℝ × ℝ} (hz : z ∈ depthTriangle c) :
    81 * β / (16 * c ^ 3) ≤ innerWeightTerm β z := by
  have ha : 0 < z.1 := hz.1
  have hab : z.1 < z.2 := hz.2.1
  have hb : z.2 ≤ c := hz.2.2
  have hb₀ : 0 < z.2 := ha.trans hab
  have hbOne := hb.trans hcOne
  have hgap : 0 < z.2 - z.1 := sub_pos.mpr hab
  have hright : 0 < 2 - z.1 - z.2 := by linarith
  have hparts : (2 - z.1) * (2 - z.1 - z.2) ≤ 4 := by
    calc
      _ ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) hright.le (by norm_num)
      _ = 4 := by norm_num
  have hcubic : 27 * (z.1 ^ 2 * (z.2 - z.1)) ≤ 4 * c ^ 3 := by
    have hcube : z.2 ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ hb₀.le hb 3
    have hs := mul_nonneg (sq_nonneg (3 * z.1 - 2 * z.2))
      (show 0 ≤ 3 * z.1 + z.2 by positivity)
    nlinarith only [hcube, hs]
  let d := z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) * (2 - z.1 - z.2)
  have hden : 0 < d :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos ha) (by linarith)) hgap) hright
  have hmax : 81 * d ≤ 48 * c ^ 3 := by
    have hm := mul_le_mul (show z.1 ^ 2 * (z.2 - z.1) ≤ 4 * c ^ 3 / 27 by linarith)
      hparts (mul_nonneg (by linarith : 0 ≤ 2 - z.1) hright.le) (by positivity)
    linarith only [show d =
      (z.1 ^ 2 * (z.2 - z.1)) * ((2 - z.1) * (2 - z.1 - z.2)) by dsimp [d]; ring, hm]
  change 81 * β / (16 * c ^ 3) ≤ β * (((1 - z.2) ^ 2 + 3) / d)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity : 0 < 16 * c ^ 3) hden).2
  have hn : (3 : ℝ) ≤ (1 - z.2) ^ 2 + 3 := by linarith only [sq_nonneg (1 - z.2)]
  nlinarith only [mul_le_mul_of_nonneg_left hmax hβ.le,
    mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 16 * β * c ^ 3)]

private theorem log_inner_weight_sub_scaled_square_convex {β cap : ℝ} (hβ : 0 < β)
    (hCap : 0 < cap) (hCapOne : cap ≤ 1) :
    ConvexOn ℝ (depthTriangle cap)
      (fun z => Real.log (innerWeightTerm β z) - (z.1 ^ 2 + z.2 ^ 2) / (4 * cap ^ 2)) := by
  let a : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
  let b : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
  let c (k : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ k
  let S := depthTriangle cap
  have hS : Convex ℝ S := depthTriangle_convex cap
  have ha (z : ℝ × ℝ) (hz : z ∈ S) : a z ∈ Ioc (0 : ℝ) cap :=
    ⟨hz.1, hz.2.1.le.trans hz.2.2⟩
  have hgap (z : ℝ × ℝ) (hz : z ∈ S) : (b - a) z ∈ Ioc (0 : ℝ) cap := by
    change z.2 - z.1 ∈ Ioc (0 : ℝ) cap
    exact ⟨sub_pos.mpr hz.2.1, by linarith [hz.1, hz.2.2]⟩
  have hleft (z : ℝ × ℝ) (hz : z ∈ S) : 0 < (c 2 - a) z := by
    change 0 < 2 - z.1
    linarith [hz.2.1, hz.2.2, hCapOne]
  have hright (z : ℝ × ℝ) (hz : z ∈ S) : 0 < (c 2 - a - b) z := by
    change 0 < 2 - z.1 - z.2
    linarith [hz.2.1, hz.2.2, hCapOne]
  have hqa := ConvexOn.smul (show (0 : ℝ) ≤ 2 by norm_num)
    (((neg_log_sub_scaled_square_convex hCap).comp_affineMap a).subset ha hS)
  have hqgap := ((neg_log_sub_scaled_square_convex hCap).comp_affineMap (b - a)).subset hgap hS
  have hq : ConvexOn ℝ (univ : Set ℝ) (fun t => t ^ 2) := Even.convexOn_pow (by decide)
  have hsq₁ := (hq.comp_affineMap ((2 : ℝ) • a - b)).subset (fun _ _ => mem_univ _) hS
  have hsq₂ := (hq.comp_affineMap a).subset (fun _ _ => mem_univ _) hS
  have hsq := ConvexOn.smul (show (0 : ℝ) ≤ 1 / (4 * cap ^ 2) by positivity) (hsq₁.add hsq₂)
  have hn := log_quad_affine_convex hS (c 1 - b) (fun z hz => by
    change 1 - z.2 ∈ Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr (hz.2.2.trans hCapOne), by linarith [hz.1, hz.2.1]⟩)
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
  change 2 * (-Real.log z.1 - z.1 ^ 2 / (2 * cap ^ 2)) +
        (-Real.log (z.2 - z.1) - (z.2 - z.1) ^ 2 / (2 * cap ^ 2)) +
        1 / (4 * cap ^ 2) * ((2 * z.1 - z.2) ^ 2 + z.1 ^ 2) + Real.log ((1 - z.2) ^ 2 + 3) +
        (-Real.log (2 - z.1)) + (-Real.log (2 - z.1 - z.2)) + Real.log β =
      Real.log (innerWeightTerm β z) - (z.1 ^ 2 + z.2 ^ 2) / (4 * cap ^ 2)
  unfold innerWeightTerm
  rw [Real.log_mul hβ.ne' (div_pos hN (by positivity)).ne',
    Real.log_div hN.ne' (by positivity : 0 < z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) *
      (2 - z.1 - z.2)).ne',
    Real.log_mul (by positivity) h4.ne', Real.log_mul (by positivity) h3.ne',
    Real.log_mul (by positivity) h2.ne', Real.log_pow]
  field_simp
  ring

private theorem inner_weight_sub_scaled_joint_square_convex {β cap : ℝ}
    (hβ : 0 < β) (hCap : 0 < cap) (hCapOne : cap ≤ 1) :
    ConvexOn ℝ (depthTriangle cap)
      (fun z => innerWeightTerm β z - 81 * β / (64 * cap ^ 5) * (z.1 ^ 2 + z.2 ^ 2)) := by
  have hc := log_inner_weight_sub_scaled_square_convex hβ hCap hCapOne
  refine ⟨hc.1, ?_⟩
  intro x hx y hy θ η hθ hη hsum
  let z := θ • x + η • y
  let w := innerWeightTerm β
  let q (p : ℝ × ℝ) := p.1 ^ 2 + p.2 ^ 2
  let k := 1 / (4 * cap ^ 2)
  let L := 81 * β / (16 * cap ^ 3)
  let m := θ * Real.log (w x) + η * Real.log (w y)
  let d := k * (θ * η * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))
  have hz : z ∈ depthTriangle cap := hc.1 hx hy hθ hη hsum
  have hpos (v : ℝ × ℝ) (hv : v ∈ depthTriangle cap) : 0 < w v :=
    (by dsimp [L]; positivity : 0 < L).trans_le (inner_weight_scaled_floor hβ hCap hCapOne hv)
  have hd : 0 ≤ d := by dsimp [d,k]; positivity
  have ha : z.1 = θ * x.1 + η * y.1 := rfl
  have hb : z.2 = θ * x.2 + η * y.2 := rfl
  have hGap : θ * q x + η * q y - q z =
      θ * η * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
    dsimp [q]
    rw [ha, hb]
    linear_combination -(θ * (x.1 ^ 2 + x.2 ^ 2) + η * (y.1 ^ 2 + y.2 ^ 2)) * hsum
  have hj := hc.2 hx hy hθ hη hsum
  have hk (v : ℝ × ℝ) : q v / (4 * cap ^ 2) = k * q v := by
    simp [k, div_eq_mul_inv, mul_comm]
  change Real.log (w z) - q z / (4 * cap ^ 2) ≤
    θ * (Real.log (w x) - q x / (4 * cap ^ 2)) + η * (Real.log (w y) - q y / (4 * cap ^ 2)) at hj
  rw [hk z, hk x, hk y] at hj
  have hlog : Real.log (w z) + d ≤ m := by
    dsimp only [m, d]
    linarith only [hj, congrArg (k * ·) hGap]
  have hbridge : w z + L * d ≤ Real.exp m := by
    have hm := Real.exp_le_exp.mpr hlog
    rw [Real.exp_add, Real.exp_log (hpos z hz)] at hm
    have hd' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (hpos z hz).le
    have hf := mul_le_mul_of_nonneg_right (inner_weight_scaled_floor hβ hCap hCapOne hz) hd
    change L * d ≤ w z * d at hf
    linarith
  have hexp := convexOn_exp.2 (mem_univ (Real.log (w x))) (mem_univ (Real.log (w y)))
    hθ hη hsum
  change Real.exp m ≤ θ * Real.exp (Real.log (w x)) + η * Real.exp (Real.log (w y)) at hexp
  rw [Real.exp_log (hpos x hx), Real.exp_log (hpos y hy)] at hexp
  have hCoeff : 81 * β / (64 * cap ^ 5) = L * k := by
    dsimp [L, k]
    field_simp
    ring
  change w z - (81 * β / (64 * cap ^ 5)) * q z ≤
    θ * (w x - (81 * β / (64 * cap ^ 5)) * q x) + η * (w y - (81 * β / (64 * cap ^ 5)) * q y)
  rw [hCoeff]
  have hJ := hbridge.trans hexp
  dsimp only [d] at hJ
  linarith only [hJ, congrArg ((L * k) * ·) hGap]

private theorem joint_curvature_at_cap {α β γ cap : ℝ}
    (hAlpha : 0 ≤ α) (hBeta : 0 < β) (hGamma : 0 ≤ γ) (hCap : 0 < cap) (hCapOne : cap ≤ 1) :
    ConvexOn ℝ (depthTriangle cap)
      (fun z => transformedCost α β γ z - (81 * β / (32 * cap ^ 5)) / 2 * (z.1 ^ 2 + z.2 ^ 2)) := by
  have hCurvature := inner_weight_sub_scaled_joint_square_convex hBeta hCap hCapOne
  have hBase : ConvexOn ℝ (depthTriangle 1) (transformedCost α 0 γ) := by
    rcases eq_or_lt_of_le hAlpha with rfl | hAlphaPos
    · rcases eq_or_lt_of_le hGamma with rfl | hGammaPos
      · exact (convexOn_const (0 : ℝ) (depthTriangle_convex 1)).congr
          (fun z _ => by simp [transformedCost])
      · exact (transformedCost_strictConvex_of_positive le_rfl le_rfl hGammaPos.le
          (.inr (.inr hGammaPos))).convexOn
    · exact (transformedCost_strictConvex_of_positive hAlphaPos.le le_rfl hGamma
        (.inl hAlphaPos)).convexOn
  have hSmall := hBase.subset (fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans hCapOne⟩)
    (depthTriangle_convex cap)
  refine (hSmall.add hCurvature).congr ?_
  intro z _
  simp only [Pi.add_apply, transformedCost, innerWeightTerm, zero_mul, add_zero]
  ring

private theorem inner_probe_upper {β cap a : ℝ} (hβ : 0 ≤ β) (hCap : 0 < cap)
    (hCapOne : cap ≤ 1) (ha : cap / 4 ≤ a) (haUpper : a ≤ cap / 2) :
    innerWeightTerm β (a, cap) ≤ 256 * β / cap ^ 3 := by
  have ha₀ : 0 ≤ a := by linarith
  have hSquare : (cap / 4) ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (by positivity) ha 2
  have hOne : 1 ≤ 2 - a := by linarith
  have hGap : cap / 2 ≤ cap - a := by linarith
  have hSpan : (1 / 2 : ℝ) ≤ 2 - a - cap := by linarith
  have hleft : 0 ≤ 2 - a := by linarith
  have hgap₀ : 0 ≤ cap - a := by linarith
  have hLow : 0 < cap ^ 3 / 64 := by positivity
  let den := a ^ 2 * (2 - a) * (cap - a) * (2 - a - cap)
  have hDen : cap ^ 3 / 64 ≤ den := by
    calc
      _ = (cap / 4) ^ 2 * 1 * (cap / 2) * (1 / 2) := by ring
      _ ≤ den := by
        dsimp [den]
        gcongr
  have hNum : (1 - cap) ^ 2 + 3 ≤ 4 := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hCapOne) (show 1 - cap ≤ 1 by linarith) 2
    rw [one_pow] at h
    linarith only [h]
  change β * (((1 - cap) ^ 2 + 3) / den) ≤ 256 * β / cap ^ 3
  calc
    _ ≤ β * (4 / (cap ^ 3 / 64)) := by
      apply mul_le_mul_of_nonneg_left _ hβ
      exact div_le_div₀ (by norm_num) hNum hLow hDen
    _ = _ := by ring

private theorem weighted_probe_bounds {α β γ cap a : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hCap : 0 < cap)
    (hCapOne : cap ≤ 1) (ha : cap / 4 ≤ a) (haUpper : a ≤ cap / 2) :
    0 ≤ transformedCost α β γ (a, cap) ∧
    transformedCost α β γ (a, cap) ≤ (88 * α + 256 * β + 16 * γ) / cap ^ 3 := by
  let p := 1 - a
  let q := 1 - cap
  let s := 2 - a - cap
  have ha₀ : 0 ≤ a := by linarith
  have hs : (1 / 2 : ℝ) ≤ s := by dsimp [s]; linarith
  have hs₀ : 0 ≤ s := by linarith
  have hGap : cap / 2 ≤ cap - a := by linarith
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hpOne : p ≤ 1 := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hqOne : q ≤ 1 := by dsimp [q]; linarith
  let A := (q ^ 2 + 3) / (2 * a ^ 2 * cap * s)
  let B := (p ^ 2 + p * q + q ^ 2 - p - q + 3) / (2 * a * cap ^ 2 * s)
  let W := innerWeightTerm β (a, cap)
  let G := (p ^ 2 + 3) / (cap ^ 2 * (2 - cap) * (cap - a) * s)
  have hA : A ≤ 64 / cap ^ 3 := by
    have hNum : q ^ 2 + 3 ≤ 4 := by
      have h := pow_le_pow_left₀ hq hqOne 2
      rw [one_pow] at h
      linarith only [h]
    have hDen : cap ^ 3 / 16 ≤ 2 * a ^ 2 * cap * s := by
      calc
        _ = 2 * (cap / 4) ^ 2 * cap * (1 / 2) := by ring
        _ ≤ _ := by
          have hSquare := pow_le_pow_left₀ (show 0 ≤ cap / 4 by positivity) ha 2
          gcongr
    calc
      A ≤ 4 / (cap ^ 3 / 16) := div_le_div₀ (by norm_num) hNum (by positivity) hDen
      _ = _ := by ring
  have hBNum : 0 ≤ p ^ 2 + p * q + q ^ 2 - p - q + 3 := by
    linarith only [sq_nonneg p, sq_nonneg q, mul_nonneg hp hq, hpOne, hqOne]
  have hB : B ≤ 24 / cap ^ 3 := by
    have hp₂ := pow_le_pow_left₀ hp hpOne 2
    have hq₂ := pow_le_pow_left₀ hq hqOne 2
    have hpq : p * q ≤ 1 := by
      simpa using mul_le_mul hpOne hqOne hq (show (0 : ℝ) ≤ 1 by norm_num)
    rw [one_pow] at hp₂ hq₂
    have hNum : p ^ 2 + p * q + q ^ 2 - p - q + 3 ≤ 6 := by
      linarith only [hp₂, hq₂, hpq, hp, hq]
    have hDen : cap ^ 3 / 4 ≤ 2 * a * cap ^ 2 * s := by
      calc
        _ = 2 * (cap / 4) * cap ^ 2 * (1 / 2) := by ring
        _ ≤ _ := by gcongr
    calc
      B ≤ 6 / (cap ^ 3 / 4) := div_le_div₀ (by norm_num) hNum (by positivity) hDen
      _ = _ := by ring
  have hG : G ≤ 16 / cap ^ 3 := by
    have hNum : p ^ 2 + 3 ≤ 4 := by
      have h := pow_le_pow_left₀ hp hpOne 2
      rw [one_pow] at h
      linarith only [h]
    have hOne : 1 ≤ 2 - cap := by linarith
    have hDen : cap ^ 3 / 4 ≤ cap ^ 2 * (2 - cap) * (cap - a) * s := by
      calc
        _ = cap ^ 2 * 1 * (cap / 2) * (1 / 2) := by ring
        _ ≤ _ := by
          have hleft : 0 ≤ 2 - cap := by linarith
          have hgap₀ : 0 ≤ cap - a := by linarith
          gcongr
    calc
      G ≤ 4 / (cap ^ 3 / 4) := div_le_div₀ (by norm_num) hNum (by positivity) hDen
      _ = _ := by ring
  have hW : W ≤ 256 * β / cap ^ 3 := inner_probe_upper hβ hCap hCapOne ha haUpper
  have hEq : transformedCost α β γ (a, cap) = α * (A + B) + W + γ * G := by
    rfl
  rw [hEq]
  constructor
  · have hA₀ : 0 ≤ A := by dsimp [A]; positivity
    have hB₀ : 0 ≤ B := div_nonneg hBNum (by positivity)
    have hW₀ : 0 ≤ W := by
      have hleft : 0 ≤ 2 - a := by linarith
      have hgap₀ : 0 ≤ cap - a := by linarith
      change 0 ≤ β * (((1 - cap) ^ 2 + 3) / (a ^ 2 * (2 - a) * (cap - a) * (2 - a - cap)))
      exact mul_nonneg hβ (div_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg a) hleft) hgap₀) hs₀))
    have hG₀ : 0 ≤ G := by
      have hleft : 0 ≤ 2 - cap := by linarith
      have hgap₀ : 0 ≤ cap - a := by linarith
      exact div_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg cap) hleft) hgap₀) hs₀)
    positivity
  · calc
      _ ≤ α * (64 / cap ^ 3 + 24 / cap ^ 3) + 256 * β / cap ^ 3 + γ * (16 / cap ^ 3) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hA hB) hα) hW)
          (mul_le_mul_of_nonneg_left hG hγ)
      _ = _ := by ring

private theorem any_weighted_quadratic_modulus_le {α β γ cap m : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hCap : 0 < cap) (hCapOne : cap ≤ 1)
    (h : ConvexOn ℝ (depthTriangle cap)
      (fun z => transformedCost α β γ z - m / 2 * (z.1 ^ 2 + z.2 ^ 2))) :
    m ≤ 128 * (88 * α + 256 * β + 16 * γ) / cap ^ 5 := by
  let x : ℝ × ℝ := (cap / 4, cap)
  let y : ℝ × ℝ := (cap / 2, cap)
  let z : ℝ × ℝ := (3 * cap / 8, cap)
  have hx : x ∈ depthTriangle cap := ⟨by dsimp [x]; positivity, by dsimp [x]; linarith, le_rfl⟩
  have hy : y ∈ depthTriangle cap := ⟨by dsimp [y]; positivity, by dsimp [y]; linarith, le_rfl⟩
  have hMid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = z := by
    apply Prod.ext <;> simp [x, y, z, Prod.smul_mk, smul_eq_mul] <;> ring
  have hJ := h.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hMid] at hJ
  change transformedCost α β γ z - m / 2 * (z.1 ^ 2 + z.2 ^ 2) ≤
    1 / 2 * (transformedCost α β γ x - m / 2 * (x.1 ^ 2 + x.2 ^ 2)) +
    1 / 2 * (transformedCost α β γ y - m / 2 * (y.1 ^ 2 + y.2 ^ 2)) at hJ
  have hDiff : m * cap ^ 2 / 64 ≤
      transformedCost α β γ x + transformedCost α β γ y - 2 * transformedCost α β γ z := by
    dsimp only [x, y, z] at hJ
    nlinarith only [hJ]
  let B := (88 * α + 256 * β + 16 * γ) / cap ^ 3
  have hHalf : cap / 4 ≤ cap / 2 := by linarith
  have hu₁ : transformedCost α β γ x ≤ B :=
    (weighted_probe_bounds hα hβ hγ hCap hCapOne le_rfl hHalf).2
  have hu₂ : transformedCost α β γ y ≤ B :=
    (weighted_probe_bounds hα hβ hγ hCap hCapOne hHalf le_rfl).2
  have hl : 0 ≤ transformedCost α β γ z :=
    (weighted_probe_bounds hα hβ hγ hCap hCapOne
      (show cap / 4 ≤ 3 * cap / 8 by linarith)
      (show 3 * cap / 8 ≤ cap / 2 by linarith)).1
  have hBound : m * cap ^ 2 / 64 ≤ 2 * B := by
    linarith only [hDiff, hu₁, hu₂, hl]
  have hBound' : m * cap ^ 2 / 64 ≤ 2 * (88 * α + 256 * β + 16 * γ) / cap ^ 3 := by
    simpa only [B, mul_div_assoc] using hBound
  apply (le_div_iff₀ (by positivity : 0 < cap ^ 5)).2
  have h := (le_div_iff₀ (by positivity : 0 < cap ^ 3)).1 hBound'
  nlinarith only [h]

/-- The joint curvature has matching cap exponents in its lower and upper bounds. -/
theorem weighted_capped_curvature_bounds {α : ℝ} :
    let readCost := fun input : ℝ × (ℝ × (ℝ × ℝ)) =>
      transformedCost α input.1 input.2.1 input.2.2
    ∀ {β γ cap : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ → cap ∈ Ioc (0 : ℝ) 1 →
    let F := fun z => readCost (β, γ, z)
    ConvexOn ℝ (depthTriangle cap)
      (fun z => F z - (81 * β / (32 * cap ^ 5)) / 2 * (z.1 ^ 2 + z.2 ^ 2)) ∧
    ∀ m : ℝ, ConvexOn ℝ (depthTriangle cap) (fun z => F z - m / 2 * (z.1 ^ 2 + z.2 ^ 2)) →
      m ≤ 128 * (88 * α + 256 * β + 16 * γ) / cap ^ 5 := by
  intro readCost β γ cap hAlpha hBeta hGamma hCap
  exact ⟨joint_curvature_at_cap hAlpha hBeta hGamma hCap.1 hCap.2,
    fun _ => any_weighted_quadratic_modulus_le hAlpha hBeta.le hGamma hCap.1 hCap.2⟩

/-- Inverse fifth-power curvature sharpens the transformed and physical trial errors. -/
theorem weighted_scaled_capped_trial_certificate {α : ℝ} :
    let readCost := fun input : ℝ × (ℝ × (ℝ × ℝ)) =>
      transformedCost α input.1 input.2.1 input.2.2
    ∀ {β γ t : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ → t ∈ Ioc (0 : ℝ) 1 →
    let F := fun z => readCost (β, γ, z)
    let c := depthCoordinate t
    let m := 81 * β / (32 * c ^ 5)
    ∃ y ∈ legalRatios, IsMinOn (fun z : ℝ × ℝ => weightedCost α β γ t z.1 z.2) legalRatios y ∧
      ∀ x ∈ legalRatios, ∀ {multiplier R : ℝ}, 0 ≤ multiplier →
        let trial := transformRatios t x
        Real.sqrt ((fderiv ℝ F trial (1, 0)) ^ 2 + (fderiv ℝ F trial (0, 1) + multiplier) ^ 2) ≤ R →
        let target := transformRatios t y
        let numerator := R + Real.sqrt (R ^ 2 + 4 * m * (multiplier * (c - trial.2)))
        Real.sqrt ((trial.1 - target.1) ^ 2 + (trial.2 - target.2) ^ 2) ≤ numerator / (2 * m) ∧
        |t * x.1 - t * y.1| ≤ numerator / m ∧ |t * x.2 - t * y.2| ≤ numerator / m := by
  intro readCost β γ t hAlpha hBeta hGamma ht
  dsimp only [readCost]
  obtain ⟨_, _, hOptimal, _⟩ := weighted_outer_unique_transition hAlpha hBeta hGamma
  obtain ⟨y, ⟨hy, hyMin⟩, _⟩ := hOptimal t ht
  refine ⟨y, hy, hyMin, ?_⟩
  intro x hx multiplier R hMultiplier hResidual
  let trial := transformRatios t x
  let exact := transformRatios t y
  let c := depthCoordinate t
  let F := transformedCost α β γ
  let m := 81 * β / (32 * c ^ 5)
  let r := Real.sqrt ((fderiv ℝ F trial (1, 0)) ^ 2 + (fderiv ℝ F trial (0, 1) + multiplier) ^ 2)
  let N := R + Real.sqrt (R ^ 2 + 4 * m * (multiplier * (c - trial.2)))
  let d := Real.sqrt ((trial.1 - exact.1) ^ 2 + (trial.2 - exact.2) ^ 2)
  have hc : c ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have hcPos : 0 < c := by
    change 0 < 1 - Real.sqrt (1 - t)
    have hSquare := Real.sq_sqrt (sub_nonneg.mpr ht.2)
    have hRoot := Real.sqrt_nonneg (1 - t)
    nlinarith only [ht.1, hSquare, hRoot]
  have hm : 0 < m := by dsimp [m]; positivity
  have hConvex :=
    (weighted_capped_curvature_bounds hAlpha hBeta hGamma ⟨hcPos, hc⟩).1
  have hDiff (z : ℝ × ℝ) (hz : z ∈ depthTriangle c) : DifferentiableAt ℝ F z := by
    simpa only [Prod.mk.eta] using cost_differentiable (α := α) (β := β) (γ := γ)
      (a := z.1) (b := z.2) ⟨hz.1, hz.2.1⟩ (hz.2.2.trans hc)
  have hTrial : trial ∈ depthTriangle c := transformRatios_mem ht hx
  have hExact : exact ∈ depthTriangle c := transformRatios_mem ht hy
  have hMin : IsMinOn F (depthTriangle c) exact :=
    transformed_min_of_original hAlpha hBeta.le hGamma ht hy hyMin
  have hr : r ≤ R := hResidual
  have hSquare : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  have hd : d ≤ N / (2 * m) := by
    refine (capped_residual_bound hm hMultiplier hConvex hDiff hTrial hExact hMin).trans ?_
    exact div_le_div_of_nonneg_right
      (add_le_add hr (Real.sqrt_le_sqrt (add_le_add_left hSquare _))) (by positivity)

  have hScaled : 2 * d ≤ N / m := by
    have hD := (le_div_iff₀ (by positivity : 0 < 2 * m)).1 hd
    exact (le_div_iff₀ hm).2 (by linarith only [hD])
  have hFirst : |trial.1 - exact.1| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hSecond : |trial.2 - exact.2| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hPhysical {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
      |physicalDepth a - physicalDepth b| ≤ 2 * |a - b| := by
    have hFactor : physicalDepth a - physicalDepth b = (a - b) * (2 - a - b) := by
      unfold physicalDepth
      ring
    rw [hFactor, abs_mul, abs_of_nonneg (by linarith [ha.2, hb.2] : 0 ≤ 2 - a - b)]
    calc
      _ ≤ |a - b| * 2 := mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.1]) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hUpper (z : ℝ × ℝ) (hz : z ∈ depthTriangle c) : z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 :=
    ⟨⟨hz.1.le, hz.2.1.le.trans (hz.2.2.trans hc)⟩, ⟨(hz.1.trans hz.2.1).le, hz.2.2.trans hc⟩⟩
  have hTrialBound := hUpper trial hTrial
  have hExactBound := hUpper exact hExact
  have hPFirst := (hPhysical hTrialBound.1 hExactBound.1).trans
    ((mul_le_mul_of_nonneg_left hFirst (by norm_num)).trans hScaled)
  have hPSecond := (hPhysical hTrialBound.2 hExactBound.2).trans
    ((mul_le_mul_of_nonneg_left hSecond (by norm_num)).trans hScaled)
  have hUnit (z : ℝ × ℝ) (hz : z ∈ legalRatios) : t * z.1 ≤ 1 ∧ t * z.2 ≤ 1 :=
    ⟨(mul_le_mul_of_nonneg_left hz.2.1.le ht.1.le).trans
      ((mul_le_of_le_one_right ht.1.le hz.2.2).trans ht.2),
      (mul_le_of_le_one_right ht.1.le hz.2.2).trans ht.2⟩
  have hxUnit := hUnit x hx
  have hyUnit := hUnit y hy
  change |physicalDepth (depthCoordinate (t * x.1)) - physicalDepth (depthCoordinate (t * y.1))| ≤ _ at hPFirst
  change |physicalDepth (depthCoordinate (t * x.2)) - physicalDepth (depthCoordinate (t * y.2))| ≤ _ at hPSecond
  rw [physicalDepth_depthCoordinate hxUnit.1, physicalDepth_depthCoordinate hyUnit.1] at hPFirst
  rw [physicalDepth_depthCoordinate hxUnit.2, physicalDepth_depthCoordinate hyUnit.2] at hPSecond
  exact ⟨hd, hPFirst, hPSecond⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature
