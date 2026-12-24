/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/Signotope
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Signotope for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.HullOrderType

namespace CompatibleTriangulations

/-- With the points ordered by their first coordinates, the four triple signs are
monotone in one of the two directions. -/
def ctSignotope (u v w z : ℝ) : Prop :=
  ((0 < u → 0 < v) ∧ (0 < v → 0 < w) ∧ (0 < w → 0 < z)) ∨
  ((0 < v → 0 < u) ∧ (0 < w → 0 < v) ∧ (0 < z → 0 < w))

private theorem signotope_of_weights (u v w z x y l r total : ℝ)
    (hx : 0 < x) (hy : x < y) (hr : 0 < r) (hl : r < l) (htotal : 0 < total)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hu : total * u = y*v - x*w) (hz : total * z = l*w - r*v) :
    ctSignotope u v w z := by
  have pos (t : ℝ) : 0 < total * t ↔ 0 < t := mul_pos_iff_of_pos_left htotal
  have noPos (t : ℝ) : total * t ≤ 0 → ¬ 0 < t :=
    fun h ht => (not_lt_of_ge h) ((pos t).mpr ht)
  rcases lt_or_gt_of_ne hv with hvn | hvp <;>
    rcases lt_or_gt_of_ne hw with hwn | hwp
  · have houter : ¬ (0 < u ∧ 0 < z) := by
      rintro ⟨hup, hzp⟩
      rcases le_total v w with hvw | hwv
      · have h₁ := mul_le_mul_of_nonneg_left hvw hx.le
        have h₂ := mul_neg_of_pos_of_neg (sub_pos.mpr hy) hvn
        exact noPos u (by nlinarith only [hu, h₁, h₂]) hup
      · have h₁ := mul_le_mul_of_nonneg_left hwv hr.le
        have h₂ := mul_neg_of_pos_of_neg (sub_pos.mpr hl) hwn
        exact noPos z (by nlinarith only [hz, h₁, h₂]) hzp
    by_cases hup : 0 < u
    · exact Or.inr ⟨fun h => (hvn.not_gt h).elim, fun h => (hwn.not_gt h).elim,
        fun h => (houter ⟨hup,h⟩).elim⟩
    · exact Or.inl ⟨fun h => (hup h).elim, fun h => (hvn.not_gt h).elim,
        fun h => (hwn.not_gt h).elim⟩
  · have hup : ¬ 0 < u := by
      have h₁ := mul_neg_of_pos_of_neg (hx.trans hy) hvn
      have h₂ := mul_pos hx hwp
      exact noPos u (by linarith only [hu,h₁,h₂])
    have hzp : 0 < z := by
      apply (pos z).mp
      have h₁ := mul_pos (hr.trans hl) hwp
      have h₂ := mul_neg_of_pos_of_neg hr hvn
      linarith only [hz,h₁,h₂]
    exact Or.inl ⟨fun h => (hup h).elim, fun _ => hwp, fun _ => hzp⟩
  · have hup : 0 < u := by
      apply (pos u).mp
      have h₁ := mul_pos (hx.trans hy) hvp
      have h₂ := mul_neg_of_pos_of_neg hx hwn
      linarith only [hu,h₁,h₂]
    have hzp : ¬ 0 < z := by
      have h₁ := mul_neg_of_pos_of_neg (hr.trans hl) hwn
      have h₂ := mul_pos hr hvp
      exact noPos z (by linarith only [hz,h₁,h₂])
    exact Or.inr ⟨fun _ => hup, fun _ => hvp, fun h => (hzp h).elim⟩
  · have houter : 0 < u ∨ 0 < z := by
      rcases le_total v w with hvw | hwv
      · right
        apply (pos z).mp
        have h₁ := mul_le_mul_of_nonneg_left hvw hr.le
        have h₂ := mul_pos (sub_pos.mpr hl) hwp
        nlinarith only [hz,h₁,h₂]
      · left
        apply (pos u).mp
        have h₁ := mul_le_mul_of_nonneg_left hwv hx.le
        have h₂ := mul_pos (sub_pos.mpr hy) hvp
        nlinarith only [hu,h₁,h₂]
    rcases houter with hup | hzp
    · exact Or.inr ⟨fun _ => hup, fun _ => hvp, fun _ => hwp⟩
    · exact Or.inl ⟨fun _ => hvp, fun _ => hwp, fun _ => hzp⟩

theorem ctSignotope_of_horizontal_order (a b c d : CTPoint)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (habd : ctDet a b d ≠ 0) (hacd : ctDet a c d ≠ 0) :
    ctSignotope (ctDet a b c) (ctDet a b d) (ctDet a c d) (ctDet b c d) := by
  refine signotope_of_weights _ _ _ _ (b.1-a.1) (c.1-a.1) (d.1-b.1) (d.1-c.1)
    (d.1-a.1) (sub_pos.mpr hab) (sub_lt_sub_right hbc _)
    (sub_pos.mpr hcd) (sub_lt_sub_left hbc _) (sub_pos.mpr (hab.trans (hbc.trans hcd)))
    habd hacd ?_ ?_
  · unfold ctDet
    ring
  · unfold ctDet
    ring

end CompatibleTriangulations
