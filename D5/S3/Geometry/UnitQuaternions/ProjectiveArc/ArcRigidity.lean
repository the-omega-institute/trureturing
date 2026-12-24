/- GID: D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ArcRigidity
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ProjectiveArc/ArcRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Projective short-arc rigidity for the pinned weighted action. -/

import D5.S3.Geometry.UnitQuaternions.ProjectiveArc.PositiveWeightComparison

/-! Omega original.

Projective short-arc rigidity for the pinned weighted action.
-/

set_option autoImplicit false

open InnerProductGeometry
open scoped RealInnerProductSpace

namespace PositiveWeightComparison

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "p" => projectiveAngle

private theorem angle_pinArc {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0)
    {s t : ℝ} (hst : s ≤ t) (hhalf : t - s ≤ Real.pi / 2) :
    angle (pinArc e f s) (pinArc e f t) = t - s := by
  have hfe : ⟪f, e⟫ = 0 := real_inner_comm f e ▸ hef
  have hinner : ⟪pinArc e f s, pinArc e f t⟫ = Real.cos (t - s) := by
    simp only [pinArc, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he, hf, hef, hfe, Real.cos_sub]
    ring
  rw [angle, norm_pinArc he hf hef, norm_pinArc he hf hef, mul_one, div_one, hinner]
  exact Real.arccos_cos (sub_nonneg.mpr hst) (by linarith [Real.pi_pos])

/-- Equality in a projective triangle with endpoints on a short arc locates the
    middle unit lift up to sign, at its distance from the first endpoint. -/
theorem eq_or_eq_neg_pinArc_of_projectiveAngle_add {e f z : V}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) (hz : ‖z‖ = 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < Real.pi / 2)
    (h : p e z + p z (pinArc e f δ) = δ) :
    z = pinArc e f (p e z) ∨ z = -pinArc e f (p e z) := by
  let B := pinArc e f δ
  let t := p e z
  let q := pinArc e f t
  have hB : ‖B‖ = 1 := norm_pinArc he hf hef δ
  have hq : ‖q‖ = 1 := norm_pinArc he hf hef t
  have ht₀ : 0 ≤ t := Real.arccos_nonneg _
  have htδ : t ≤ δ := by
    have : 0 ≤ p z B := Real.arccos_nonneg _
    linarith
  have hzero : pinArc e f 0 = e := by simp [pinArc]
  have heB : angle e B = δ := by
    simpa only [hzero, sub_zero] using angle_pinArc he hf hef hδ₀.le (by simpa using hδ.le)
  have heq : angle e q = t := by
    simpa only [hzero, sub_zero] using
      angle_pinArc he hf hef ht₀ (by simpa using htδ.trans hδ.le)
  have hqB : angle q B = δ - t := angle_pinArc he hf hef htδ (by linarith)
  let z' := if 0 ≤ ⟪e, z⟫ then z else -z
  have hz' : ‖z'‖ = 1 := by by_cases hs : 0 ≤ ⟪e, z⟫ <;> simp [z', hs, hz]
  have hez' : angle e z' = t := by
    by_cases hs : 0 ≤ ⟪e, z⟫
    · simp [z', hs, t, projectiveAngle, angle, he, hz, abs_of_nonneg hs]
    · simp [z', hs, t, projectiveAngle, angle, he, hz, abs_of_neg (lt_of_not_ge hs),
        inner_neg_right]
  have hpz' : p z' B = p z B := by
    by_cases hs : 0 ≤ ⟪e, z⟫ <;> simp [z', hs, projectiveAngle_neg_left]
  have hz'B : angle z' B = δ - t := by
    have hp : p z' B = δ - t := by rw [hpz']; linarith
    have hs : 0 ≤ ⟪z', B⟫ := by
      by_contra! hneg
      have hshort : angle z' (-B) = p z' B := by
        simp [angle, hz', hB, projectiveAngle, inner_neg_right, abs_of_neg hneg]
      have htri := angle_le_angle_add_angle e z' (-B)
      rw [angle_neg_right, heB, hez', hshort, hp] at htri
      linarith
    rw [← hp]
    simp [angle, hz', hB, projectiveAngle, abs_of_nonneg hs]
  have hInnerE : ⟪z', e⟫ = ⟪q, e⟫ := by
    rw [real_inner_comm e z', real_inner_comm e q,
      inner_eq_cos_angle_of_norm_eq_one he hz', inner_eq_cos_angle_of_norm_eq_one he hq,
      hez', heq]
  have hInnerB : ⟪z', B⟫ = ⟪q, B⟫ := by
    rw [inner_eq_cos_angle_of_norm_eq_one hz' hB, inner_eq_cos_angle_of_norm_eq_one hq hB,
      hz'B, hqB]
  have hInnerF : ⟪z', f⟫ = ⟪q, f⟫ := by
    change ⟪z', pinArc e f δ⟫ = ⟪q, pinArc e f δ⟫ at hInnerB
    simp only [pinArc, inner_add_right, real_inner_smul_right, hInnerE, add_right_inj] at hInnerB
    exact (mul_right_inj' (Real.sin_pos_of_pos_of_lt_pi hδ₀ (by linarith [Real.pi_pos])).ne').mp hInnerB
  have hInnerQ : ⟪z', q⟫ = ⟪q, q⟫ := by
    change ⟪z', pinArc e f t⟫ = ⟪q, pinArc e f t⟫
    simp only [pinArc, inner_add_right, real_inner_smul_right, hInnerE, hInnerF]
  have heq' : z' = q := (inner_eq_one_iff_of_norm_eq_one hz' hq).mp
    (hInnerQ.trans (inner_self_eq_one_of_norm_eq_one hq))
  by_cases hs : 0 ≤ ⟪e, z⟫
  · exact Or.inl (by simpa [z', hs] using heq')
  · exact Or.inr (by simpa [z', hs, neg_eq_iff_eq_neg] using heq')

end PositiveWeightComparison
