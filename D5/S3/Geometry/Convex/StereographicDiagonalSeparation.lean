/- GID: D5/S3/Geometry/Convex/StereographicDiagonalSeparation
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/StereographicDiagonalSeparation
   mirror-E: none(waiver:symbolic-inner-product-separation)
   anchors: [mathlib/module/Mathlib.Geometry.Manifold.Instances.Sphere]
   utility: none
   digest: Opposite pairs with a common midpoint have separable inverse stereographic lifts exactly when their squared diagonal lengths differ. -/

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Affine separation of opposite pairs after inverse stereographic projection. -/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace D5.S3.Geometry.Convex.StereographicDiagonalSeparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev Plane (v : E) := (ℝ ∙ v)ᗮ

private abbrev lift {v : E} (hv : ‖v‖ = 1) (x : Plane v) : E :=
  stereoInvFun hv ((2 : ℝ) • x)

private theorem affine_numerator {v : E} (hv : ‖v‖ = 1)
    (F : E →ᵃ[ℝ] ℝ) (x : Plane v) :
    (1 + ‖x‖ ^ 2) * F (lift hv x) =
      2 * F.linear (x : E) + (‖x‖ ^ 2 - 1) * F.linear v + (1 + ‖x‖ ^ 2) * F 0 := by
  have h := congrFun F.decomp (lift hv x)
  simp only [Pi.add_apply] at h
  rw [h]
  change _ * (F.linear ((stereoInvFun hv ((2 : ℝ) • x) : E)) + F 0) = _
  rw [stereoInvFun_apply, map_smul, map_add, map_smul, map_smul,
    Submodule.coe_smul, map_smul]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    smul_eq_mul]
  have hp : 0 < (2 * ‖x‖) ^ 2 + 4 := by positivity
  field_simp
  ring

private theorem radial_score {v : E} (hv : ‖v‖ = 1) (m : Plane v) (t : ℝ) :
    ∃ F : E →ᵃ[ℝ] ℝ, ∀ x : Plane v,
      (1 + ‖x‖ ^ 2) * F (lift hv x) = ‖x - m‖ ^ 2 - t := by
  let β := ‖m‖ ^ 2 - t
  let L : E →ₗ[ℝ] ℝ :=
    -(innerSL ℝ (m : E)).toLinearMap + ((1 - β) / 2) • (innerSL ℝ v).toLinearMap
  let F : E →ᵃ[ℝ] ℝ := L.toAffineMap + AffineMap.const ℝ E ((1 + β) / 2)
  have hlinear : F.linear = L := by simp [F]
  have hf0 : F 0 = (1 + β) / 2 := by simp [F]
  have hmv : ⟪(m : E), v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp m.property
  have hLv : L v = (1 - β) / 2 := by
    simp [L, hv, hmv]
  refine ⟨F, fun x => ?_⟩
  have hvx : ⟪v, (x : E)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  have hLx : L (x : E) = -⟪(m : E), (x : E)⟫_ℝ := by
    simp [L, hvx]
  have hn : ‖x - m‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪(m : E), (x : E)⟫_ℝ + ‖m‖ ^ 2 := by
    have q := norm_sub_sq_real (x : E) (m : E)
    rw [real_inner_comm (m : E) (x : E)] at q
    exact q
  rw [affine_numerator hv, hlinear, hLx, hLv, hf0, hn]
  dsimp [β]
  ring

/-- The lifted opposite pairs can be strictly separated exactly when their
original squared diagonal lengths differ. -/
theorem separates_iff_diagonal_sq_ne {v : E} (hv : ‖v‖ = 1) (a b c d : (ℝ ∙ v)ᗮ)
    (hmid : a + d = b + c) :
    (∃ F : E →ᵃ[ℝ] ℝ,
      0 < F (stereoInvFun hv ((2 : ℝ) • a)) ∧ 0 < F (stereoInvFun hv ((2 : ℝ) • d)) ∧
      F (stereoInvFun hv ((2 : ℝ) • b)) ≤ 0 ∧ F (stereoInvFun hv ((2 : ℝ) • c)) ≤ 0) ↔
      ‖a - d‖ ^ 2 ≠ ‖b - c‖ ^ 2 := by
  constructor
  · rintro ⟨F, ha, hd, hb, hc⟩ hdiag
    have hup : ‖a‖ ^ 2 + ‖d‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
      have h₁ := parallelogram_law_with_norm ℝ a d
      have h₂ := parallelogram_law_with_norm ℝ b c
      rw [hmid, hdiag] at h₁
      linarith
    have hlin : F.linear (a : E) + F.linear (d : E) =
        F.linear (b : E) + F.linear (c : E) := by
      simpa [map_add] using congrArg (fun x : Plane v => F.linear (x : E)) hmid
    have ha' : 0 < (1 + ‖a‖ ^ 2) * F (lift hv a) := mul_pos (by positivity) ha
    have hd' : 0 < (1 + ‖d‖ ^ 2) * F (lift hv d) := mul_pos (by positivity) hd
    have hb' : (1 + ‖b‖ ^ 2) * F (lift hv b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hb
    have hc' : (1 + ‖c‖ ^ 2) * F (lift hv c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    rw [affine_numerator hv] at ha' hd' hb' hc'
    have h₁ := congrArg (fun y : ℝ => y * F.linear v) hup
    have h₂ := congrArg (fun y : ℝ => y * F 0) hup
    linarith only [ha', hd', hb', hc', hlin, h₁, h₂]
  · intro hdiag
    let m := (1 / 2 : ℝ) • (a + d)
    have ha : a - m = (1 / 2 : ℝ) • (a - d) := by dsimp [m]; module
    have hb : b - m = (1 / 2 : ℝ) • (b - c) := by dsimp [m]; rw [hmid]; module
    have hd : d - m = -(a - m) := by dsimp [m]; module
    have hc : c - m = -(b - m) := by dsimp [m]; rw [hmid]; module
    have hne : ‖a - m‖ ^ 2 ≠ ‖b - m‖ ^ 2 := by
      rw [ha, hb, norm_smul, norm_smul]
      norm_num [Real.norm_eq_abs]
      intro h
      exact hdiag (congrArg (fun q : ℝ => q ^ 2) h)
    let A : ℝ := ‖a - m‖ ^ 2
    let B : ℝ := ‖b - m‖ ^ 2
    let t := (A + B) / 2
    obtain ⟨F, hF⟩ := radial_score hv m t
    have hd' : ‖d - m‖ ^ 2 = ‖a - m‖ ^ 2 := by rw [hd, norm_neg]
    have hc' : ‖c - m‖ ^ 2 = ‖b - m‖ ^ 2 := by rw [hc, norm_neg]
    have hsign (x : Plane v) : F (lift hv x) = (‖x - m‖ ^ 2 - t) / (1 + ‖x‖ ^ 2) := by
      have hpos : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
      apply (eq_div_iff hpos).mpr
      simpa only [mul_comm] using hF x
    rcases lt_or_gt_of_ne hne with hab | hab
    · change A < B at hab
      refine ⟨-F, ?_⟩
      simp only [AffineMap.coe_neg, Pi.neg_apply, hsign, hc', hd']
      have ha'' : ‖a - m‖ ^ 2 - t < 0 := by change A - (A + B) / 2 < 0; linarith
      have hb'' : 0 ≤ ‖b - m‖ ^ 2 - t := by change 0 ≤ B - (A + B) / 2; linarith
      exact ⟨neg_pos.mpr (div_neg_of_neg_of_pos ha'' (by positivity)),
        neg_pos.mpr (div_neg_of_neg_of_pos ha'' (by positivity)),
        neg_nonpos.mpr (div_nonneg hb'' (by positivity)),
        neg_nonpos.mpr (div_nonneg hb'' (by positivity))⟩
    · change B < A at hab
      refine ⟨F, ?_⟩
      simp only [hsign, hd', hc']
      have ha'' : 0 < ‖a - m‖ ^ 2 - t := by change 0 < A - (A + B) / 2; linarith
      have hb'' : ‖b - m‖ ^ 2 - t ≤ 0 := by change B - (A + B) / 2 ≤ 0; linarith
      exact ⟨div_pos ha'' (by positivity), div_pos ha'' (by positivity),
        div_nonpos_of_nonpos_of_nonneg hb'' (by positivity),
        div_nonpos_of_nonpos_of_nonneg hb'' (by positivity)⟩

end D5.S3.Geometry.Convex.StereographicDiagonalSeparation
