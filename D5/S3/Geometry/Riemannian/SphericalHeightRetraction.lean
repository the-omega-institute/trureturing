/- GID: D5/S3/Geometry/Riemannian/SphericalHeightRetraction
   generality: G
   mirror-B: D5/B/S3/Geometry/Riemannian/SphericalHeightRetraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.Basic]
   utility: none
   digest: Sharp descent and two-cycles for normalized spherical height steps. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Sharp fixed-step descent for the height potential under radial normalization. -/

open scoped InnerProductSpace

namespace D5.S3.Geometry.Riemannian.SphericalHeightRetraction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The negative height-gradient step followed by radial normalization. -/
def step (p : E) (η : ℝ) (x : E) : E :=
  let y := (1 + η * ⟪p, x⟫_ℝ) • x - η • p
  NormedSpace.normalize y

/-- The critical height for step sizes above two. -/
def criticalHeight (η : ℝ) : ℝ :=
  -(1 + √(1 + 2 * η ^ 2)) / (2 * η)

private theorem latitude_width_pos {t : ℝ} (ht : -1 < t ∧ t < 1) : 0 < 1 - t ^ 2 := by
  have ha : 0 < 1 + t := by linarith [ht.1]
  have hb : 0 < 1 - t := by linarith [ht.2]
  nlinarith [mul_pos ha hb]

/-- At a unit point the projected height gradient is tangent and represents the
height differential on every tangent vector. -/
theorem tangent_gradient {p x : E} (hx : ‖x‖ = 1) :
    ⟪x, p - ⟪p, x⟫_ℝ • x⟫_ℝ = 0 ∧
      ∀ w : E, ⟪x, w⟫_ℝ = 0 → ⟪p - ⟪p, x⟫_ℝ • x, w⟫_ℝ = ⟪p, w⟫_ℝ := by
  constructor
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow,
      mul_one, real_inner_comm x p, sub_self]
  · intro w hw
    rw [inner_sub_left, real_inner_smul_left, hw, mul_zero, sub_zero]

/-- At a unit point, the raw step for any height vector and any real step size
has norm at least one. The normalized step has unit norm, the stated height,
and inner product with the old point equal to the reciprocal raw norm. -/
theorem step_geometry {p x : E} (hx : ‖x‖ = 1) (η : ℝ) :
    let t := ⟪p, x⟫_ℝ
    let q := ‖p‖ ^ 2 - t ^ 2
    let d := √(1 + η ^ 2 * q)
    1 ≤ d ∧ ‖(1 + η * t) • x - η • p‖ = d ∧ ‖step p η x‖ = 1 ∧
      ⟪p, step p η x⟫_ℝ = (t - η * q) / d ∧ ⟪x, step p η x⟫_ℝ = d⁻¹ := by
  let t := ⟪p, x⟫_ℝ
  let q := ‖p‖ ^ 2 - t ^ 2
  let d := √(1 + η ^ 2 * q)
  let y : E := (1 + η * t) • x - η • p
  have hgrad : ‖p - t • x‖ ^ 2 = q := by
    simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      hx, mul_one, sq_abs]
    change ‖p‖ ^ 2 - 2 * (t * t) + t ^ 2 = ‖p‖ ^ 2 - t ^ 2
    ring
  have hq : 0 ≤ q := hgrad ▸ sq_nonneg _
  have hd₁ : 1 ≤ d := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have hd : 0 < d := zero_lt_one.trans_le hd₁
  have hraw : y = x - η • (p - t • x) := by
    dsimp [y]
    module
  have htangent : ⟪x, η • (p - t • x)⟫_ℝ = 0 := by
    rw [real_inner_smul_right, (tangent_gradient (p := p) hx).1, mul_zero]
  have hy2 : ‖y‖ ^ 2 = 1 + η ^ 2 * q := by
    rw [hraw]
    calc
      ‖x - η • (p - t • x)‖ ^ 2 = ‖x‖ ^ 2 + ‖η • (p - t • x)‖ ^ 2 := by
        simpa only [pow_two] using norm_sub_sq_eq_norm_sq_add_norm_sq_real htangent
      _ = _ := by rw [hx, one_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hgrad]
  have hy : ‖y‖ = d := by
    rw [← Real.sqrt_sq (norm_nonneg y), hy2]
  have hpy : ⟪p, y⟫_ℝ = t - η * q := by
    dsimp [y]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change (1 + η * t) * t - η * ‖p‖ ^ 2 = t - η * (‖p‖ ^ 2 - t ^ 2)
    ring
  have hxy : ⟪x, y⟫_ℝ = 1 := by
    rw [hraw, inner_sub_right, htangent, sub_zero, real_inner_self_eq_norm_sq, hx, one_pow]
  change 1 ≤ d ∧ ‖y‖ = d ∧ ‖NormedSpace.normalize y‖ = 1 ∧
    ⟪p, NormedSpace.normalize y⟫_ℝ = (t - η * q) / d ∧
    ⟪x, NormedSpace.normalize y⟫_ℝ = d⁻¹
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hy ▸ hd)
  refine ⟨hd₁, hy, NormedSpace.norm_normalize hy0, ?_, ?_⟩
  · rw [NormedSpace.normalize, hy, real_inner_smul_right, hpy, div_eq_inv_mul]
  · rw [NormedSpace.normalize, hy, real_inner_smul_right, hxy, mul_one]

private theorem interior_height {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) (hs : x ≠ -p) : -1 < ⟪p, x⟫_ℝ ∧ ⟪p, x⟫_ℝ < 1 := by
  have hp' : ‖-p‖ = 1 := by simpa only [norm_neg] using hp
  have hl := (inner_lt_one_iff_real_of_norm_eq_one hp' hx).2 hs.symm
  rw [inner_neg_left] at hl
  exact ⟨by linarith, (inner_lt_one_iff_real_of_norm_eq_one hp hx).2 hn.symm⟩

/-- On the unit sphere, the step fixes exactly the poles unless the step size
is zero, in which case it fixes every point. -/
theorem step_fixed_iff {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (η : ℝ) :
    step p η x = x ↔ η = 0 ∨ x = p ∨ x = -p := by
  constructor
  · intro hfixed
    by_contra! h
    obtain ⟨hη, hn, hs⟩ := h
    let t := ⟪p, x⟫_ℝ
    let d := √(1 + η ^ 2 * (1 - t ^ 2))
    have hg := step_geometry (p := p) hx η
    rw [hp, one_pow] at hg
    have hoverlap : (1 : ℝ) = d⁻¹ := by
      simpa only [hfixed, real_inner_self_eq_norm_sq, hx, one_pow] using hg.2.2.2.2
    have hd : d = 1 := inv_eq_one.mp hoverlap.symm
    have hq := latitude_width_pos (interior_height hp hx hn hs)
    have hd₂ : d ^ 2 = 1 + η ^ 2 * (1 - t ^ 2) := Real.sq_sqrt (by positivity)
    rw [hd, one_pow] at hd₂
    exact (mul_pos (sq_pos_of_ne_zero hη) hq).ne' (by linarith)
  · intro h
    have hraw : (1 + η * ⟪p, x⟫_ℝ) • x - η • p = x := by
      have hp' : ⟪p, p⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one hp
      rcases h with rfl | rfl | rfl
      · simp
      · rw [hp']
        module
      · rw [inner_neg_right, hp']
        module
    unfold step
    rw [hraw]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one hx

private theorem transverse_ne_zero {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (ht : -1 < ⟪p, x⟫_ℝ ∧ ⟪p, x⟫_ℝ < 1) : x - ⟪p, x⟫_ℝ • p ≠ 0 := by
  intro h
  have hnorm := congrArg norm (sub_eq_zero.mp h)
  simp only [hx, norm_smul, Real.norm_eq_abs, hp, mul_one] at hnorm
  exact (abs_lt.mpr ht).ne hnorm.symm

/-- Exact one-step height drop for unit height and state vectors. -/
theorem height_drop {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (η : ℝ) :
    let t := ⟪p, x⟫_ℝ
    let d := √(1 + η ^ 2 * (1 - t ^ 2))
    t - ⟪p, step p η x⟫_ℝ = (η * (1 - t ^ 2) / (d * (d + 1))) * (d + 1 + η * t) := by
  let t := ⟪p, x⟫_ℝ
  let d := √(1 + η ^ 2 * (1 - t ^ 2))
  have h := step_geometry (p := p) hx η
  rw [hp, one_pow] at h
  have hd : 0 < d := zero_lt_one.trans_le h.1
  have hd2 : d ^ 2 = 1 + η ^ 2 * (1 - t ^ 2) := Real.sq_sqrt (Real.sqrt_pos.mp hd).le
  have hfactor : (d - 1) * (d + 1) = η ^ 2 * (1 - t ^ 2) := by linarith
  change t - ⟪p, step p η x⟫_ℝ = _
  rw [h.2.2.2.1]
  change t - (t - η * (1 - t ^ 2)) / d =
    (η * (1 - t ^ 2) / (d * (d + 1))) * (d + 1 + η * t)
  have hdp : d + 1 ≠ 0 := by positivity
  field_simp [hd.ne', hdp]
  linear_combination t * hfactor

/-- Every nonpolar point strictly descends for a positive step of size at most two. -/
theorem height_descends {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) (hs : x ≠ -p) {η : ℝ} (hη : 0 < η) (h₂ : η ≤ 2) :
    ⟪p, step p η x⟫_ℝ < ⟪p, x⟫_ℝ := by
  let t := ⟪p, x⟫_ℝ
  let d := √(1 + η ^ 2 * (1 - t ^ 2))
  have ht : -1 < t ∧ t < 1 := interior_height hp hx hn hs
  have hq : 0 < 1 - t ^ 2 := latitude_width_pos ht
  have hd₁ : 1 ≤ d := by
    simpa only [hp, one_pow] using (step_geometry (p := p) hx η).1
  have hd : 0 < d := zero_lt_one.trans_le hd₁
  have hbarrier : 0 < d + 1 + η * t := by
    have h := mul_pos hη (show 0 < t + 1 by linarith [ht.1])
    nlinarith
  have hdrop := height_drop hp hx η
  change t - ⟪p, step p η x⟫_ℝ = _ at hdrop
  apply sub_pos.mp
  rw [hdrop]
  exact mul_pos (by positivity) hbarrier

private theorem critical_equations {η : ℝ} (hη : 2 < η) :
    let c := criticalHeight η
    (-1 < c ∧ c < 0 ∧ √(1 + η ^ 2 * (1 - c ^ 2)) = -(1 + η * c)) := by
  let r := √(1 + 2 * η ^ 2)
  let c := criticalHeight η
  have hη₀ : 0 < η := by linarith
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r ^ 2 = 1 + 2 * η ^ 2 := Real.sq_sqrt (by positivity)
  have hr₁ : 1 < r := by nlinarith
  have hc : 2 * (η * c) = -(1 + r) := by
    dsimp [c, criticalHeight, r]
    field_simp [hη₀.ne']
  have hrbound : r < 2 * η - 1 := by
    by_contra! h
    have hdiff := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ r + (2 * η - 1) by linarith)
    nlinarith [mul_pos hη₀ (show 0 < η - 2 by linarith)]
  have hc₁ : -1 < c := by
    by_contra! h
    nlinarith [mul_nonneg hη₀.le (show 0 ≤ -1 - c by linarith)]
  have hcstrong : 1 + η * c < 0 := by linarith
  have hc₀ : c < 0 := by
    by_contra! h
    linarith [mul_nonneg hη₀.le h]
  refine ⟨hc₁, hc₀, ?_⟩
  have hc₂ : 2 * (η * c) ^ 2 + 2 * (η * c) = η ^ 2 := by
    nlinarith [congrArg (fun s : ℝ => s ^ 2) hc]
  have hsq : 1 + η ^ 2 * (1 - c ^ 2) = (-(1 + η * c)) ^ 2 := by
    calc
      1 + η ^ 2 * (1 - c ^ 2) =
          (-(1 + η * c)) ^ 2 + (η ^ 2 - (2 * (η * c) ^ 2 + 2 * (η * c))) := by ring
      _ = _ := by rw [hc₂, sub_self, add_zero]
  rw [hsq, Real.sqrt_sq (by linarith)]

private theorem barrier_lt {η s t : ℝ} (hη : 0 < η) (hst : s < t) (ht : t ≤ 0) :
    √(1 + η ^ 2 * (1 - s ^ 2)) + 1 + η * s <
      √(1 + η ^ 2 * (1 - t ^ 2)) + 1 + η * t := by
  have hsq : t ^ 2 ≤ s ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ t - s by linarith) (show 0 ≤ -(s + t) by linarith)]
  have hd := Real.sqrt_le_sqrt
    (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hsq 1) (sq_nonneg η)) 1)
  linarith [mul_lt_mul_of_pos_left hst hη]

/-- Above two, the critical latitude separates strict ascent from strict descent
among the nonpolar points. Equality occurs precisely at that latitude. -/
theorem height_comparison {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) (hs : x ≠ -p) {η : ℝ} (hη : 2 < η) :
    let t := ⟪p, x⟫_ℝ
    let c := criticalHeight η
    let t' := ⟪p, step p η x⟫_ℝ
    (t' < t ↔ c < t) ∧ (t' = t ↔ t = c) ∧ (t < t' ↔ t < c) := by
  let t := ⟪p, x⟫_ℝ
  let c := criticalHeight η
  let d := √(1 + η ^ 2 * (1 - t ^ 2))
  let t' := ⟪p, step p η x⟫_ℝ
  have ht : -1 < t ∧ t < 1 := interior_height hp hx hn hs
  have hq : 0 < 1 - t ^ 2 := latitude_width_pos ht
  have hd₁ : 1 ≤ d := by
    simpa only [hp, one_pow] using (step_geometry (p := p) hx η).1
  have hd : 0 < d := zero_lt_one.trans_le hd₁
  have hη₀ : 0 < η := by linarith
  have hcoeff : 0 < η * (1 - t ^ 2) / (d * (d + 1)) := by positivity
  have hc : c < 0 := (critical_equations hη).2.1
  have hzero : √(1 + η ^ 2 * (1 - c ^ 2)) + 1 + η * c = 0 := by
    rw [(critical_equations hη).2.2]
    ring
  have hdrop : t - t' = (η * (1 - t ^ 2) / (d * (d + 1))) * (d + 1 + η * t) :=
    height_drop hp hx η
  have hsign : (c < t → 0 < t - t') ∧ (t = c → t - t' = 0) ∧ (t < c → t - t' < 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hct
      have hb : 0 < d + 1 + η * t := by
        by_cases ht₀ : t ≤ 0
        · have h := barrier_lt hη₀ hct ht₀
          rwa [hzero] at h
        · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hη₀.le (le_of_not_ge ht₀))
      rw [hdrop]
      exact mul_pos hcoeff hb
    · intro htc
      have hb : d + 1 + η * t = 0 := by simpa only [d, htc] using hzero
      rw [hdrop, hb, mul_zero]
    · intro htc
      have hb := barrier_lt hη₀ htc hc.le
      rw [hzero] at hb
      rw [hdrop]
      exact mul_neg_of_pos_of_neg hcoeff hb
  change (t' < t ↔ c < t) ∧ (t' = t ↔ t = c) ∧ (t < t' ↔ t < c)
  rcases lt_trichotomy t c with h | h | h
  · have hh := hsign.2.2 h
    exact ⟨by constructor <;> intro h₀ <;> linarith only [h, hh, h₀],
      by constructor <;> intro h₀ <;> linarith only [h, hh, h₀],
      by constructor <;> intro h₀ <;> linarith only [h, hh, h₀]⟩
  · have hh := hsign.2.1 h
    exact ⟨by constructor <;> intro h₀ <;> linarith only [h, hh, h₀],
      by constructor <;> intro h₀ <;> linarith only [h, hh, h₀],
      by constructor <;> intro h₀ <;> linarith only [h, hh, h₀]⟩
  · have hh := hsign.1 h
    exact ⟨by constructor <;> intro h₀ <;> linarith only [h, hh, h₀],
      by constructor <;> intro h₀ <;> linarith only [h, hh, h₀],
      by constructor <;> intro h₀ <;> linarith only [h, hh, h₀]⟩

private theorem latitude {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {c : ℝ} (hc : -1 < c ∧ c < 1) :
    let a := √(1 - c ^ 2)
    ‖c • p + a • u‖ = 1 ∧ ⟪p, c • p + a • u⟫_ℝ = c := by
  let a := √(1 - c ^ 2)
  have ha : a ^ 2 = 1 - c ^ 2 :=
    Real.sq_sqrt (latitude_width_pos hc).le
  change ‖c • p + a • u‖ = 1 ∧ ⟪p, c • p + a • u⟫_ℝ = c
  constructor
  · have hn : ‖c • p + a • u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm p u, hpu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hp, hu]
      nlinarith
    nlinarith [norm_nonneg (c • p + a • u)]
  · simp [inner_add_right, real_inner_smul_right, hp, hpu]

/-- On the critical latitude the step reverses the component orthogonal to p. -/
theorem step_at_critical {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    {η : ℝ} (hη : 2 < η) (ht : ⟪p, x⟫_ℝ = criticalHeight η) :
    step p η x = (2 * criticalHeight η) • p - x := by
  let c := criticalHeight η
  let d := √(1 + η ^ 2 * (1 - c ^ 2))
  have hg := step_geometry (p := p) hx η
  rw [hp, one_pow, ht] at hg
  have hd : 0 < d := zero_lt_one.trans_le hg.1
  change ⟪p, x⟫_ℝ = c at ht
  have hd' : d = -(1 + η * c) := (critical_equations hη).2.2
  have hcoeff : d⁻¹ * (1 + η * c) = -1 := by
    rw [show 1 + η * c = -d by linarith, mul_neg, inv_mul_cancel₀ hd.ne']
  have hc : ⟪p, step p η x⟫_ℝ = c := by
    have hn : x ≠ p := by
      rintro rfl
      simp [hp] at ht
      linarith [(critical_equations hη).2.1]
    have hs : x ≠ -p := by
      rintro rfl
      simp [inner_neg_right, hp] at ht
      linarith [(critical_equations hη).1]
    exact ((height_comparison hp hx hn hs hη).2.1.mpr ht).trans ht
  have hy : step p η x = -x - (d⁻¹ * η) • p := by
    unfold step
    rw [ht, NormedSpace.normalize, hg.2.1, smul_sub, smul_smul, smul_smul, hcoeff,
      neg_one_smul]
  have hp' : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  rw [hy, inner_sub_right, inner_neg_right, real_inner_smul_right, ht, hp', mul_one] at hc
  rw [hy, show d⁻¹ * η = -(2 * c) by linarith]
  module

/-- A unit point has genuine period two exactly when the positive step size
exceeds two and the point lies on the critical latitude. -/
theorem two_cycle_iff {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) {η : ℝ}
    (hη : 0 < η) :
    (step p η x ≠ x ∧ step p η (step p η x) = x) ↔
      2 < η ∧ ⟪p, x⟫_ℝ = criticalHeight η := by
  constructor
  · rintro ⟨hneq, hcycle⟩
    let y := step p η x
    let t := ⟪p, x⟫_ℝ
    let s := ⟪p, y⟫_ℝ
    let d := √(1 + η ^ 2 * (1 - t ^ 2))
    let e := √(1 + η ^ 2 * (1 - s ^ 2))
    have gx := step_geometry (p := p) hx η
    have gy := step_geometry (p := p) gx.2.2.1 η
    rw [hp, one_pow] at gx gy
    have hd : 0 < d := zero_lt_one.trans_le gx.1
    have he : 0 < e := zero_lt_one.trans_le gy.1
    have hxy : ⟪x, y⟫_ℝ = d⁻¹ := gx.2.2.2.2
    have hyx : ⟪y, x⟫_ℝ = e⁻¹ := by rw [← hcycle]; exact gy.2.2.2.2
    have hde : d = e := inv_injective (hxy.symm.trans ((real_inner_comm y x).trans hyx))
    have hd₂ : d ^ 2 = 1 + η ^ 2 * (1 - t ^ 2) := Real.sq_sqrt (Real.sqrt_pos.mp hd).le
    have he₂ : e ^ 2 = 1 + η ^ 2 * (1 - s ^ 2) := Real.sq_sqrt (Real.sqrt_pos.mp he).le
    have hq : 1 - t ^ 2 = 1 - s ^ 2 := by
      rw [hde, he₂] at hd₂
      exact mul_left_cancel₀ (pow_ne_zero 2 hη.ne')
        (add_left_cancel (show 1 + η ^ 2 * (1 - t ^ 2) = 1 + η ^ 2 * (1 - s ^ 2) from hd₂.symm))
    have hforward : s * d = t - η * (1 - t ^ 2) := (eq_div_iff hd.ne').mp gx.2.2.2.1
    have hback : t * e = s - η * (1 - s ^ 2) := by
      apply (eq_div_iff he.ne').mp
      exact (congrArg (fun z : E => ⟪p, z⟫_ℝ) hcycle).symm.trans gy.2.2.2.1
    rw [← hde, ← hq] at hback
    have hequal : (s - t) * (d + 1) = 0 := by
      linear_combination hforward - hback
    have hst : s = t := sub_eq_zero.mp ((mul_eq_zero.mp hequal).resolve_right (by positivity))
    have hn : x ≠ p := fun h => hneq ((step_fixed_iff hp hx η).2 (Or.inr (Or.inl h)))
    have hs : x ≠ -p := fun h => hneq ((step_fixed_iff hp hx η).2 (Or.inr (Or.inr h)))
    have h₂ : 2 < η := by
      by_contra! h
      exact (height_descends hp hx hn hs hη h).ne hst
    exact ⟨h₂, (height_comparison hp hx hn hs h₂).2.1.mp hst⟩
  · rintro ⟨h₂, ht⟩
    let c := criticalHeight η
    have hc := critical_equations h₂
    have hreflect := step_at_critical hp hx h₂ ht
    have hy := (step_geometry (p := p) hx η).2.2.1
    have hty : ⟪p, step p η x⟫_ℝ = c := by
      rw [hreflect, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hp, one_pow, mul_one, ht]
      change 2 * c - c = c
      ring
    constructor
    · intro hfixed
      rcases (step_fixed_iff hp hx η).1 hfixed with h | h | h
      · exact hη.ne' h
      · rw [h, inner_self_eq_one_of_norm_eq_one hp] at ht
        linarith [hc.2.1]
      · rw [h, inner_neg_right, inner_self_eq_one_of_norm_eq_one hp] at ht
        linarith [hc.1]
    · rw [step_at_critical hp hy h₂ hty, hreflect]
      module

/-- An orthogonal unit direction supplies two distinct points that the step
exchanges. Both points have the critical height, which lies strictly between
the south pole and the equator. -/
theorem critical_two_cycle {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η : ℝ} (hη : 2 < η) :
    let c := criticalHeight η
    let a := √(1 - c ^ 2)
    let x := c • p + a • u
    let y := c • p - a • u
    (-1 < c ∧ c < 0 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ⟪p, x⟫_ℝ = c ∧ ⟪p, y⟫_ℝ = c ∧ x ≠ y ∧ step p η x = y ∧ step p η y = x) := by
  let c := criticalHeight η
  let a := √(1 - c ^ 2)
  let x : E := c • p + a • u
  let y : E := c • p - a • u
  have hc : -1 < c ∧ c < 0 := ⟨(critical_equations hη).1, (critical_equations hη).2.1⟩
  have hi : -1 < c ∧ c < 1 := ⟨hc.1, by linarith [hc.2]⟩
  have hx : ‖x‖ = 1 ∧ ⟪p, x⟫_ℝ = c := latitude hp hu hpu hi
  have hy : ‖y‖ = 1 ∧ ⟪p, y⟫_ℝ = c := by
    have h := latitude hp (u := -u) (by simpa only [norm_neg] using hu)
      (by rw [inner_neg_right, hpu, neg_zero]) hi
    change ‖c • p + a • (-u)‖ = 1 ∧ ⟪p, c • p + a • (-u)⟫_ℝ = c at h
    rwa [smul_neg, ← sub_eq_add_neg] at h
  change -1 < c ∧ c < 0 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
    ⟪p, x⟫_ℝ = c ∧ ⟪p, y⟫_ℝ = c ∧ x ≠ y ∧ step p η x = y ∧ step p η y = x
  refine ⟨hc.1, hc.2, hx.1, hy.1, hx.2, hy.2, ?_, ?_, ?_⟩
  · intro hxy
    have ha : 0 < a := Real.sqrt_pos.mpr (latitude_width_pos hi)
    have hu' : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have h := congrArg (fun z : E => ⟪z, u⟫_ℝ) hxy
    simp only [x, y, inner_add_left, inner_sub_left, real_inner_smul_left, hpu, hu',
      mul_zero, mul_one, zero_add, zero_sub] at h
    linarith
  · rw [step_at_critical hp hx.1 hη hx.2]
    dsimp [x, y]
    change (2 * c) • p - (c • p + a • u) = c • p - a • u
    module
  · rw [step_at_critical hp hy.1 hη hy.2]
    dsimp [x, y]
    change (2 * c) • p - (c • p - a • u) = c • p + a • u
    module

/-- A positive step gives strict descent at every nonpolar unit point exactly
when it is at most two or there is no orthogonal unit direction. In the
latter case the poles are the only unit points. -/
theorem universal_descent_iff {p : E} (hp : ‖p‖ = 1) {η : ℝ} (hη : 0 < η) :
    (∀ x : E, ‖x‖ = 1 → x ≠ p → x ≠ -p → ⟪p, step p η x⟫_ℝ < ⟪p, x⟫_ℝ) ↔
      η ≤ 2 ∨ ¬ ∃ u : E, ‖u‖ = 1 ∧ ⟪p, u⟫_ℝ = 0 := by
  constructor
  · intro hall
    by_cases h₂ : η ≤ 2
    · exact Or.inl h₂
    · refine Or.inr ?_
      rintro ⟨u, hu, hpu⟩
      obtain ⟨hcl, hcu, hx, _, htx, hty, _, hstep, _⟩ :=
        critical_two_cycle hp hu hpu (lt_of_not_ge h₂)
      let c := criticalHeight η
      let x : E := c • p + √(1 - c ^ 2) • u
      change ⟪p, x⟫_ℝ = c at htx
      have hp' : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
      have hn : x ≠ p := by
        intro h
        rw [h, hp'] at htx
        linarith
      have hs : x ≠ -p := by
        intro h
        rw [h, inner_neg_right, hp'] at htx
        linarith
      have h := hall x hx hn hs
      rw [hstep, htx, hty] at h
      exact lt_irrefl _ h
  · rintro (h₂ | horth) x hx hn hs
    · exact height_descends hp hx hn hs hη h₂
    · exfalso
      let v := x - ⟪p, x⟫_ℝ • p
      have hv : v ≠ 0 :=
        (transverse_ne_zero hp hx (interior_height hp hx hn hs))
      have hpv : ⟪p, v⟫_ℝ = 0 := by
        simpa only [v, real_inner_comm x p] using (tangent_gradient (p := x) hp).1
      refine horth ⟨NormedSpace.normalize v, NormedSpace.norm_normalize hv, ?_⟩
      rw [NormedSpace.normalize, real_inner_smul_right, hpv, mul_zero]

end

end D5.S3.Geometry.Riemannian.SphericalHeightRetraction
