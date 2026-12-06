/- GID: D5/S3/Geometry/Riemannian/SphericalHeightRetraction
   generality: G
   mirror-B: D5/B/S3/Geometry/Riemannian/SphericalHeightRetraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.Basic, mathlib/module/Mathlib.Analysis.Real.Sqrt]
   utility: none
   digest: Sharp height descent and period two for the normalized tangent step on a real unit sphere. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

open scoped InnerProductSpace

namespace D5.S3.Geometry.Riemannian.SphericalHeightRetraction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The negative height-gradient step followed by radial normalization. -/
def step (p : E) (η : ℝ) (x : E) : E :=
  let y := (1 + η * ⟪p, x⟫_ℝ) • x - η • p
  ‖y‖⁻¹ • y

/-- The critical height for step sizes above two. -/
def criticalHeight (η : ℝ) : ℝ :=
  -(1 + √(1 + 2 * η ^ 2)) / (2 * η)

private theorem height_bounds {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    -1 ≤ ⟪p, x⟫_ℝ ∧ ⟪p, x⟫_ℝ ≤ 1 := by
  have h := abs_real_inner_le_norm p x
  rw [hp, hx, mul_one, abs_le] at h
  exact h

private theorem scale_pos {η t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) :
    0 < √(1 + η ^ 2 * (1 - t ^ 2)) := by
  have hq : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + t) (by linarith : 0 ≤ 1 - t)]
  exact Real.sqrt_pos.2 (by linarith [mul_nonneg (sq_nonneg η) hq])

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

/-- The raw step has positive norm. The normalized step has unit norm, the
stated height, and inner product with the old point equal to the reciprocal norm. -/
theorem step_geometry {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (η : ℝ) :
    let t := ⟪p, x⟫_ℝ
    let q := 1 - t ^ 2
    let d := √(1 + η ^ 2 * q)
    0 < d ∧ ‖(1 + η * t) • x - η • p‖ = d ∧ ‖step p η x‖ = 1 ∧
      ⟪p, step p η x⟫_ℝ = (t - η * q) / d ∧ ⟪x, step p η x⟫_ℝ = d⁻¹ := by
  let t := ⟪p, x⟫_ℝ
  let d := √(1 + η ^ 2 * (1 - t ^ 2))
  let y : E := (1 + η * t) • x - η • p
  have hd : 0 < d := scale_pos (height_bounds hp hx)
  have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hxp : ⟪x, p⟫_ℝ = t := real_inner_comm p x
  have hy2 : ‖y‖ ^ 2 = 1 + η ^ 2 * (1 - t ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [y]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hxx, hxp, hpp]
    ring
  have hy : ‖y‖ = d := by
    rw [← Real.sqrt_sq (norm_nonneg y), hy2]
  change 0 < d ∧ ‖y‖ = d ∧ ‖‖y‖⁻¹ • y‖ = 1 ∧
    ⟪p, ‖y‖⁻¹ • y⟫_ℝ = (t - η * (1 - t ^ 2)) / d ∧
      ⟪x, ‖y‖⁻¹ • y⟫_ℝ = d⁻¹
  have hpy : ⟪p, y⟫_ℝ = t - η * (1 - t ^ 2) := by
    dsimp [y]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hpp]
    change (1 + η * t) * t - η * 1 = _
    ring
  have hxy : ⟪x, y⟫_ℝ = 1 := by
    dsimp [y]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hxx, hxp]
    ring
  refine ⟨hd, hy, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, hy, abs_of_pos (inv_pos.2 hd), inv_mul_cancel₀ hd.ne']
  · rw [hy, real_inner_smul_right, hpy, div_eq_inv_mul]
  · rw [hy, real_inner_smul_right, hxy, mul_one]

/-- Both poles are fixed for every real step size. -/
theorem step_poles {p : E} (hp : ‖p‖ = 1) (η : ℝ) :
    step p η p = p ∧ step p η (-p) = -p := by
  have hp' : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hn : ‖-p‖ = 1 := by simpa only [norm_neg] using hp
  have h₁ : (1 + η * (1 : ℝ)) • p - η • p = p := by module
  have h₂ : (1 + η * (-1 : ℝ)) • (-p) - η • p = -p := by module
  constructor
  · unfold step
    rw [hp', h₁]
    dsimp only
    rw [hp, inv_one, one_smul]
  · unfold step
    rw [inner_neg_right, hp', h₂]
    dsimp only
    rw [hn, inv_one, one_smul]

private theorem poles_of_height {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (ht : ⟪p, x⟫_ℝ = -1 ∨ ⟪p, x⟫_ℝ = 1) : x = -p ∨ x = p := by
  rcases ht with ht | ht
  · left
    have hz : ‖x + p‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_comm p x, ht,
        real_inner_self_eq_norm_sq, hp, hx, one_pow]
      norm_num
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (by nlinarith))
  · right
    have hz : ‖x - p‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm p x, ht,
        real_inner_self_eq_norm_sq, hp, hx, one_pow]
      norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

private theorem interior_height {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) (hs : x ≠ -p) : -1 < ⟪p, x⟫_ℝ ∧ ⟪p, x⟫_ℝ < 1 := by
  have hb := height_bounds hp hx
  have he : ¬ (⟪p, x⟫_ℝ = -1 ∨ ⟪p, x⟫_ℝ = 1) := by
    intro ht
    exact (poles_of_height hp hx ht).elim hs hn
  exact ⟨lt_of_le_of_ne hb.1 (fun h => he (Or.inl h.symm)),
    lt_of_le_of_ne hb.2 (fun h => he (Or.inr h))⟩

private theorem height_drop {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (η : ℝ) :
    let t := ⟪p, x⟫_ℝ
    let d := √(1 + η ^ 2 * (1 - t ^ 2))
    t - ⟪p, step p η x⟫_ℝ = (η * (1 - t ^ 2) / (d * (d + 1))) * (d + 1 + η * t) := by
  let t := ⟪p, x⟫_ℝ
  let d := √(1 + η ^ 2 * (1 - t ^ 2))
  have h := step_geometry hp hx η
  have hd : 0 < d := h.1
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
  have hq : 0 < 1 - t ^ 2 := by nlinarith [mul_pos (by linarith [ht.1] : 0 < 1 + t) (by linarith [ht.2] : 0 < 1 - t)]
  have hd : 0 < d := scale_pos ⟨ht.1.le, ht.2.le⟩
  have hd₁ : 1 ≤ d := by
    simpa [d] using Real.sqrt_le_sqrt (show 1 ≤ 1 + η ^ 2 * (1 - t ^ 2) from le_add_of_nonneg_right (by positivity))
  have hbarrier : 0 < d + 1 + η * t := by nlinarith [mul_pos hη (show 0 < t + 1 by linarith [ht.1])]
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
  have hq : 0 < 1 - t ^ 2 := by nlinarith [mul_pos (by linarith [ht.1] : 0 < 1 + t) (by linarith [ht.2] : 0 < 1 - t)]
  have hd : 0 < d := scale_pos ⟨ht.1.le, ht.2.le⟩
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
    Real.sq_sqrt (by nlinarith [mul_pos (by linarith [hc.1] : 0 < 1 + c) (by linarith [hc.2] : 0 < 1 - c)])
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
  have hg := step_geometry hp hx η
  rw [ht] at hg
  have hd : 0 < d := hg.1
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
    rw [ht]
    dsimp only
    rw [hg.2.1, smul_sub, smul_smul, smul_smul, hcoeff, neg_one_smul]
  have hp' : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  rw [hy, inner_sub_right, inner_neg_right, real_inner_smul_right, ht, hp', mul_one] at hc
  rw [hy, show d⁻¹ * η = -(2 * c) by linarith]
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
    have ha : 0 < a := Real.sqrt_pos.mpr (by nlinarith [mul_pos (by linarith [hi.1] : 0 < 1 + c) (by linarith [hi.2] : 0 < 1 - c)])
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

/-- The universal strict descent interval is sharp in every space with a unit
direction orthogonal to the height axis. -/
theorem universal_descent_iff {p u : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫_ℝ = 0) {η : ℝ} (hη : 0 < η) :
    (∀ x : E, ‖x‖ = 1 → x ≠ p → x ≠ -p → ⟪p, step p η x⟫_ℝ < ⟪p, x⟫_ℝ) ↔ η ≤ 2 := by
  refine ⟨?_, fun h₂ _ hx hn hs => height_descends hp hx hn hs hη h₂⟩
  intro hall
  by_contra! h₂
  obtain ⟨hcl, hcu, hx, _, htx, hty, _, hstep, _⟩ := critical_two_cycle hp hu hpu h₂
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

end

end D5.S3.Geometry.Riemannian.SphericalHeightRetraction
