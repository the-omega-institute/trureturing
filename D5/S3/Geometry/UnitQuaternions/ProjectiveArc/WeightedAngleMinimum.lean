/- GID: D5/S3/Geometry/UnitQuaternions/ProjectiveArc/WeightedAngleMinimum
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ProjectiveArc/WeightedAngleMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp two-term weighted sine-square reduction on a projective short arc. -/

import D5.S3.Geometry.UnitQuaternions.ProjectiveArc.ArcRigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Omega original.

Sharp two-term weighted sine-square reduction on a projective short arc.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace PositiveWeightComparison

noncomputable section

/-- Weighted defect of a split at `s` of a segment of length `L`. -/
def splitCost (h k L s : ℝ) : ℝ := h * defect s + k * defect (L - s)

/-- The amplitude in the doubled-angle expression for the split cost. -/
def splitAmplitude (h k L : ℝ) : ℝ := Real.sqrt ((h + k) ^ 2 - 4 * h * k * Real.sin L ^ 2)

/-- The least cost of the two positive comparison edges at fixed acute total length. -/
def splitMinimum (h k L : ℝ) : ℝ := (h + k - splitAmplitude h k L) / 2

/-- The unique interior split of a strictly acute positive length. -/
def splitAngle (h k L : ℝ) : ℝ :=
  (L + Real.arcsin ((k - h) * Real.sin L / splitAmplitude h k L)) / 2

private theorem split_phase {h k L : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hL₀ : 0 < L) (hL : L < Real.pi / 2) :
    let Q := splitAmplitude h k L
    let s₀ := splitAngle h k L
    0 < Q ∧ 0 < s₀ ∧ s₀ < L ∧
      ∀ s : ℝ, splitCost h k L s =
        (h + k - Q * Real.cos (2 * (s - s₀))) / 2 := by
  let U := (h + k) * Real.cos L
  let W := (k - h) * Real.sin L
  let Q := splitAmplitude h k L
  let θ := Real.arcsin (W / Q)
  have hcosL : 0 < Real.cos L := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hL⟩
  have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL₀ (by linarith [Real.pi_pos])
  have hU : 0 < U := mul_pos (add_pos hh hk) hcosL
  have hrad : (h + k) ^ 2 - 4 * h * k * Real.sin L ^ 2 =
      (k - h) ^ 2 + 4 * h * k * Real.cos L ^ 2 := by
    nlinarith [congrArg (fun t : ℝ => 4 * h * k * t) (Real.sin_sq_add_cos_sq L)]
  have hprod : 0 < 4 * h * k * Real.cos L ^ 2 := by positivity
  have hrad_pos : 0 < (h + k) ^ 2 - 4 * h * k * Real.sin L ^ 2 := by
    rw [hrad]
    linarith [sq_nonneg (k - h)]
  have hQ : 0 < Q := Real.sqrt_pos.2 hrad_pos
  have hQ_sq : Q ^ 2 = (k - h) ^ 2 + 4 * h * k * Real.cos L ^ 2 := by
    exact (Real.sq_sqrt hrad_pos.le).trans hrad
  have hQ_circle : Q ^ 2 = U ^ 2 + W ^ 2 := by
    dsimp [U, W]
    rw [hQ_sq]
    nlinarith [congrArg (fun t : ℝ => (k - h) ^ 2 * t) (Real.sin_sq_add_cos_sq L)]
  have habs : |k - h| < Q := by
    by_contra! hbound
    have := pow_le_pow_left₀ hQ.le hbound 2
    rw [sq_abs, hQ_sq] at this
    linarith
  have hratio : |W / Q| < Real.sin L := by
    rw [abs_div, abs_of_pos hQ, div_lt_iff₀ hQ, abs_mul, abs_of_pos hsinL, mul_comm (Real.sin L)]
    exact mul_lt_mul_of_pos_right habs hsinL
  obtain ⟨hleft, hright⟩ := abs_lt.mp hratio
  have hlow : -1 ≤ W / Q := by linarith [Real.sin_le_one L]
  have hhigh : W / Q ≤ 1 := hright.le.trans (Real.sin_le_one L)
  have hθ_left : -L < θ := by
    have h := Real.arcsin_lt_arcsin (Real.neg_one_le_sin (-L))
      (by simpa only [Real.sin_neg] using hleft) hhigh
    rwa [Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ -L) (by linarith [Real.pi_pos])] at h
  have hθ_right : θ < L := by
    have h := Real.arcsin_lt_arcsin hlow hright (Real.sin_le_one L)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ L) hL.le] at h
  have hsinθ : Q * Real.sin θ = W := by
    dsimp [θ]
    rw [Real.sin_arcsin hlow hhigh]
    field_simp
  have hcosθ : Q * Real.cos θ = U := by
    have hnonneg : 0 ≤ Q * Real.cos θ :=
      mul_nonneg hQ.le (Real.cos_arcsin_nonneg _)
    apply (sq_eq_sq₀ hnonneg hU.le).mp
    have h := congrArg (fun t : ℝ => Q ^ 2 * t) (Real.sin_sq_add_cos_sq θ)
    rw [mul_add, ← mul_pow, ← mul_pow, hsinθ, mul_one, hQ_circle] at h
    linarith
  have hshift (s : ℝ) : 2 * (s - splitAngle h k L) = (2 * s - L) - θ := by
    change 2 * (s - (L + θ) / 2) = _
    ring
  change 0 < Q ∧ 0 < (L + θ) / 2 ∧ (L + θ) / 2 < L ∧ _
  refine ⟨hQ, by linarith, by linarith, fun s => ?_⟩
  rw [hshift, Real.cos_sub, mul_add,
    show Q * (Real.cos (2 * s - L) * Real.cos θ) = Real.cos (2 * s - L) * (Q * Real.cos θ) by ring,
    show Q * (Real.sin (2 * s - L) * Real.sin θ) = Real.sin (2 * s - L) * (Q * Real.sin θ) by ring,
    hcosθ, hsinθ]
  have hc₁ : Real.cos (2 * s) = Real.cos (2 * s - L) * Real.cos L -
      Real.sin (2 * s - L) * Real.sin L := by
    rw [← Real.cos_add, sub_add_cancel]
  have hc₂ : Real.cos (2 * (L - s)) = Real.cos (2 * s - L) * Real.cos L +
      Real.sin (2 * s - L) * Real.sin L := by
    rw [← Real.cos_sub, ← Real.cos_neg (2 * s - L - L)]
    congr 1
    ring
  simp only [splitCost, defect, Real.sin_sq_eq_half_sub, hc₁, hc₂, U, W]
  ring

/-- With positive weights and strictly acute length, the displayed split lies in
    the interior, has the closed-form minimum cost, and strictly beats every
    other feasible split. -/
theorem weighted_angle_minimum {h k L : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hL₀ : 0 < L) (hL : L < Real.pi / 2) :
    let s₀ := splitAngle h k L
    0 < s₀ ∧ s₀ < L ∧ splitCost h k L s₀ = splitMinimum h k L ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ L → s ≠ s₀ → splitCost h k L s₀ < splitCost h k L s := by
  obtain ⟨hQ, hs₀, hsL, hformula⟩ := split_phase hh hk hL₀ hL
  refine ⟨hs₀, hsL, ?_, fun s hs hs' hne => ?_⟩
  · rw [hformula, sub_self, mul_zero, Real.cos_zero, mul_one, splitMinimum]
  · have hdist : |2 * (s - splitAngle h k L)| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hdist_pos : 0 < |2 * (s - splitAngle h k L)| :=
      abs_pos.mpr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hdist hdist_pos
    rw [Real.cos_abs, Real.cos_zero] at hc
    rw [hformula, hformula, sub_self, mul_zero, Real.cos_zero, mul_one]
    linarith [mul_lt_mul_of_pos_left hc hQ]

private theorem splitMinimum_le_splitCost {h k L s : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hL₀ : 0 < L) (hL : L < Real.pi / 2) (hs₀ : 0 ≤ s) (hsL : s ≤ L) :
    splitMinimum h k L ≤ splitCost h k L s := by
  obtain ⟨_, _, hval, hstrict⟩ := weighted_angle_minimum hh hk hL₀ hL
  by_cases hs : s = splitAngle h k L
  · rw [hs, hval]
  · rw [← hval]
    exact (hstrict s hs₀ hsL hs).le

private theorem action_eq_splits_on_pinArc {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0)
    {δ a b η l r : ℝ} (hδ : δ < Real.pi / 2)
  {v u w : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (huw : u ≤ w) (hw : w ≤ δ) :
    action a b η l r e (pinArc e f δ) (pinArc e f u) (pinArc e f v) (pinArc e f w) =
      splitCost a b (w - v) (u - v) + η * defect (w - v) +
        splitCost l r (δ - (w - v)) v := by
  let q := pinArc e f
  have hzero : q 0 = e := by simp [q, pinArc]
  have hdist {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ δ) :
      projectiveAngle (q p) (q t) = t - p :=
    projectiveAngle_pinArc he hf hef hpt (by linarith)
  change action a b η l r e (q δ) (q u) (q v) (q w) = _
  rw [← hzero, action, hdist hv hvu (huw.trans hw), hdist (hv.trans hvu) huw hw,
    hdist hv (hvu.trans huw) hw, hdist le_rfl hv ((hvu.trans huw).trans hw),
    hdist (hv.trans (hvu.trans huw)) hw le_rfl, splitCost, splitCost, sub_zero,
    show w - v - (u - v) = w - u by ring, show δ - (w - v) - v = δ - w by ring]

/-- At a fixed interior middle separation, the five-face minimum over all unit
    lifts is attained by the two optimal scalar splits on the ordered pin arc. -/
theorem fixed_middle_angle_minimum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0)
    {δ d a b η l r : ℝ} (hd₀ : 0 < d) (hdδ : d < δ) (hδ : δ < Real.pi / 2)
    (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η) (hl : 0 < l) (hr : 0 < r) :
    let q := pinArc e f
    let x := splitAngle l r (δ - d)
    let s := splitAngle a b d
    let E := splitMinimum a b d + η * defect d + splitMinimum l r (δ - d)
    0 < x ∧ x < x + s ∧ x + s < x + d ∧ x + d < δ ∧
      projectiveAngle (q x) (q (x + d)) = d ∧
      action a b η l r e (q δ) (q (x + s)) (q x) (q (x + d)) = E ∧
      ∀ u v w : V, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → projectiveAngle v w = d →
        E ≤ action a b η l r e (q δ) u v w := by
  let q := pinArc e f
  let x := splitAngle l r (δ - d)
  let s := splitAngle a b d
  have hδ₀ : 0 < δ := hd₀.trans hdδ
  have hD₀ : 0 < δ - d := sub_pos.mpr hdδ
  have hD : δ - d < Real.pi / 2 := by linarith
  have hd : d < Real.pi / 2 := hdδ.trans hδ
  obtain ⟨hx₀, hxD, hxval, _⟩ := weighted_angle_minimum hl hr hD₀ hD
  obtain ⟨hs₀, hsd, hsval, _⟩ := weighted_angle_minimum ha hb hd₀ hd
  have hzero : q 0 = e := by simp [q, pinArc]
  have hdist {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ δ) :
      projectiveAngle (q p) (q t) = t - p :=
    projectiveAngle_pinArc he hf hef hpt (by linarith)
  have harc {v u w : ℝ} := action_eq_splits_on_pinArc he hf hef
    (a := a) (b := b) (η := η) (l := l) (r := r) (v := v) (u := u) (w := w) hδ
  have hxsu : x < x + s := by linarith
  have hxuw : x + s < x + d := by linarith
  have hxwδ : x + d < δ := by linarith
  have hwx : x ≤ x + d := hxsu.le.trans hxuw.le
  refine ⟨hx₀, hxsu, hxuw, hxwδ, ?_, ?_, ?_⟩
  · rw [hdist hx₀.le hwx hxwδ.le, add_sub_cancel_left]
  · rw [harc hx₀.le hxsu.le hxuw.le hxwδ.le, add_sub_cancel_left, add_sub_cancel_left,
      hsval, hxval]
  · intro u v w hu hv hw hsep
    obtain ⟨tv, tu, tw, htv, hvu, huw, htw, hmiddle, hcost, _⟩ :=
      action_pinArc_comparison he hf hef hu hv hw hδ₀.le hδ.le ha hb hη hl hr
    rw [hsep, min_eq_left hdδ.le] at hmiddle
    change action a b η l r (q 0) (q δ) (q tu) (q tv) (q tw) ≤
      action a b η l r (q 0) (q δ) u v w at hcost
    rw [hzero, harc htv hvu huw htw, hmiddle] at hcost
    exact (add_le_add
      (add_le_add_left
        (splitMinimum_le_splitCost (s := tu - tv) ha hb hd₀ hd (by linarith) (by linarith))
        (η * defect d))
      (splitMinimum_le_splitCost hl hr hD₀ hD htv (by linarith))).trans hcost

end
end PositiveWeightComparison
