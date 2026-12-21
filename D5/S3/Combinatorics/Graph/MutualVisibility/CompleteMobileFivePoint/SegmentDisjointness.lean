/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/SegmentDisjointness
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Orientation signs determine disjointness of closed segments. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.OrientationSigns
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.EquivFin

namespace VisibilityGeometry.FiveOrderTypes

private theorem orientation_lineMap_real (a b c d : RPoint) (t : ℝ) :
    orientation a b (AffineMap.lineMap c d t) =
      (1 - t) * orientation a b c + t * orientation a b d := by
  rw [AffineMap.lineMap_apply_module]
  simp [orientation, smul_eq_mul]
  ring

private theorem sign_on_lineMap {a b c d : RPoint} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hc : orientation a b c ≠ 0) (hd : orientation a b d ≠ 0)
    (h : sign (orientation a b c) = sign (orientation a b d)) :
    orientation a b (AffineMap.lineMap c d t) ≠ 0 := by
  rw [orientation_lineMap_real]
  have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht₀ : 0 ≤ t := ht.1
  by_cases hz : t = 0
  · simpa [hz] using hc
  have ht' := lt_of_le_of_ne ht₀ (Ne.symm hz)
  cases hs : sign (orientation a b c)
  · have hs' := h.symm.trans hs
    exact ne_of_lt (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos ht₁ ((sign_neg hc).1 hs).le)
      (mul_neg_of_pos_of_neg ht' ((sign_neg hd).1 hs')))
  · have hs' := h.symm.trans hs
    exact ne_of_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg ht₁ (sign_pos.1 hs).le) (mul_pos ht' (sign_pos.1 hs')))

private theorem disjoint_same_sign {a b c d : RPoint}
    (hc : orientation a b c ≠ 0) (hd : orientation a b d ≠ 0)
    (h : sign (orientation a b c) = sign (orientation a b d)) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨u, _, hu⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  apply sign_on_lineMap hv hc hd h
  rw [← hu, orientation_lineMap_real]
  unfold orientation
  ring

private theorem ratio_mem_of_sign_ne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : sign x ≠ sign y) :
    x - y ≠ 0 ∧ x / (x - y) ∈ Set.Ioo 0 1 := by
  have hz : x - y ≠ 0 := sub_ne_zero.mpr (fun h => hs (congrArg sign h))
  have hrest : 1 - x / (x - y) = -y / (x - y) := by
    field_simp [hz]
    ring
  refine ⟨hz, ?_⟩
  have hstrict (h₁ : 0 < x / (x - y)) (h₂ : 0 < -y / (x - y)) :
      x / (x - y) ∈ Set.Ioo 0 1 := ⟨h₁, sub_pos.mp (hrest ▸ h₂)⟩
  cases hxs : sign x <;> cases hys : sign y
  · exact (hs (hxs.trans hys.symm)).elim
  · have hxn := (sign_neg hx).1 hxs
    have hyp := sign_pos.1 hys
    have hden : x - y < 0 := sub_neg.mpr (hxn.trans hyp)
    exact hstrict (div_pos_of_neg_of_neg hxn hden) (div_pos_of_neg_of_neg (neg_lt_zero.mpr hyp) hden)
  · have hxp := sign_pos.1 hxs
    have hyn := (sign_neg hy).1 hys
    have hden : 0 < x - y := sub_pos.mpr (hyn.trans hxp)
    exact hstrict (div_pos hxp hden) (div_pos (neg_pos.mpr hyn) hden)
  · exact (hs (hxs.trans hys.symm)).elim

private theorem intersect_opposite_signs {a b c d : RPoint}
    (hc : orientation a b c ≠ 0) (hd : orientation a b d ≠ 0)
    (ha : orientation c d a ≠ 0) (hb : orientation c d b ≠ 0)
    (hab : sign (orientation a b c) ≠ sign (orientation a b d))
    (hcd : sign (orientation c d a) ≠ sign (orientation c d b)) :
    ¬ Disjoint (segment ℝ a b) (segment ℝ c d) := by
  obtain ⟨hdenT, ht⟩ := ratio_mem_of_sign_ne ha hb hcd
  obtain ⟨hdenS, hs⟩ := ratio_mem_of_sign_ne hc hd hab
  let t := orientation c d a / (orientation c d a - orientation c d b)
  let s := orientation a b c / (orientation a b c - orientation a b d)
  have hcross : AffineMap.lineMap a b t = AffineMap.lineMap c d s := by
    simp only [t, s, AffineMap.lineMap_apply_module]
    apply Prod.ext
    · change (1 - _) * a.1 + _ * b.1 = (1 - _) * c.1 + _ * d.1
      field_simp [hdenT, hdenS]
      unfold orientation
      ring
    · change (1 - _) * a.2 + _ * b.2 = (1 - _) * c.2 + _ * d.2
      field_simp [hdenT, hdenS]
      unfold orientation
      ring
  rw [Set.disjoint_left]
  intro h
  apply h (a := AffineMap.lineMap a b t)
  · exact lineMap_mem_segment ℝ a b ⟨ht.1.le, ht.2.le⟩
  · rw [hcross]
    exact lineMap_mem_segment ℝ c d ⟨hs.1.le, hs.2.le⟩

private theorem disjoint_iff_same_sign {a b c d : RPoint}
    (hc : orientation a b c ≠ 0) (hd : orientation a b d ≠ 0)
    (ha : orientation c d a ≠ 0) (hb : orientation c d b ≠ 0) :
    Disjoint (segment ℝ a b) (segment ℝ c d) ↔
      sign (orientation a b c) = sign (orientation a b d) ∨
      sign (orientation c d a) = sign (orientation c d b) := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact intersect_opposite_signs hc hd ha hb hn.1 hn.2 h
  · rintro (h | h)
    · exact disjoint_same_sign hc hd h
    · exact (disjoint_same_sign ha hb h).symm

theorem disjoint_of_sign_agreement
    {p q : PointIndex → RPoint} (hp : NonzeroOrientations p) (hq : NonzeroOrientations q)
    (reverse : Bool)
    (hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      sign (orientation (p i) (p j) (p k)) =
        flip reverse (sign (orientation (q i) (q j) (q k))))
    {a b c d : PointIndex} (hab : a ≠ b) (hcd : c ≠ d) :
    Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d)) ↔
      Disjoint (segment ℝ (q a) (q b)) (segment ℝ (q c) (q d)) := by
  by_cases hac : a = c
  · subst c
    have h (r : PointIndex → RPoint) :
        ¬ Disjoint (segment ℝ (r a) (r b)) (segment ℝ (r a) (r d)) := by
      rw [Set.disjoint_left]
      intro hd
      exact hd (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    exact iff_of_false (h p) (h q)
  by_cases had : a = d
  · subst d
    have h (r : PointIndex → RPoint) :
        ¬ Disjoint (segment ℝ (r a) (r b)) (segment ℝ (r c) (r a)) := by
      rw [Set.disjoint_left]
      intro hd
      exact hd (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    exact iff_of_false (h p) (h q)
  by_cases hbc : b = c
  · subst c
    have h (r : PointIndex → RPoint) :
        ¬ Disjoint (segment ℝ (r a) (r b)) (segment ℝ (r b) (r d)) := by
      rw [Set.disjoint_left]
      intro hd
      exact hd (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    exact iff_of_false (h p) (h q)
  by_cases hbd : b = d
  · subst d
    have h (r : PointIndex → RPoint) :
        ¬ Disjoint (segment ℝ (r a) (r b)) (segment ℝ (r c) (r b)) := by
      rw [Set.disjoint_left]
      intro hd
      exact hd (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    exact iff_of_false (h p) (h q)
  rw [disjoint_iff_same_sign (hp a b c hab hac hbc) (hp a b d hab had hbd)
      (hp c d a hcd (Ne.symm hac) (Ne.symm had)) (hp c d b hcd (Ne.symm hbc) (Ne.symm hbd)),
    disjoint_iff_same_sign (hq a b c hab hac hbc) (hq a b d hab had hbd)
      (hq c d a hcd (Ne.symm hac) (Ne.symm had)) (hq c d b hcd (Ne.symm hbc) (Ne.symm hbd)),
    hs a b c hab hac hbc, hs a b d hab had hbd,
    hs c d a hcd (Ne.symm hac) (Ne.symm had), hs c d b hcd (Ne.symm hbc) (Ne.symm hbd)]
  cases reverse <;> simp [flip]

end VisibilityGeometry.FiveOrderTypes
