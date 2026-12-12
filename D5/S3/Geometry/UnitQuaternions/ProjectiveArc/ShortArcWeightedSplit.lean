/- GID: D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ShortArcWeightedSplit
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ProjectiveArc/ShortArcWeightedSplit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordering and rigidity of the short-arc five-face weighted split. -/

import D5.S3.Geometry.UnitQuaternions.ProjectiveArc.WeightedAngleMinimum

/-! Omega original.

Ordering and rigidity of the short-arc five-face weighted split.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace PositiveWeightComparison

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "p" => projectiveAngle

private theorem projectiveAngle_self_unit {z : V} (hz : ‖z‖ = 1) : p z z = 0 := by
  simp [projectiveAngle, hz]

private theorem angle_eq_of_signed {x y x' y' : V}
    (hx : x = x' ∨ x = -x') (hy : y = y' ∨ y = -y') :
    p x y = p x' y' := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp only [projectiveAngle_neg_left, projectiveAngle_neg_right]

private theorem weighted_outer_split {A v w B : V} (hA : ‖A‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hB : ‖B‖ = 1) {h k L : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hL₀ : 0 < L) (hL : L < Real.pi / 2) (hspan : p A B = p v w + L) :
    let s := splitAngle h k L
    let cost := h * defect (p A v) + k * defect (p w B)
    splitMinimum h k L ≤ cost ∧
      (cost = splitMinimum h k L ↔ p A v = s ∧ p w B = L - s) := by
  dsimp only
  obtain ⟨_, _, hval, hstrict⟩ := weighted_angle_minimum hh hk hL₀ hL
  obtain ⟨x, y, hx, hy, hxy, hle, hlt⟩ :=
    outer_face_comparison hA hv hw hB hh hk (by rw [hspan]; linarith)
  have hy' : L - x = y := by linarith
  have hC : splitMinimum h k L ≤ splitCost h k L x := by
    by_cases heq : x = splitAngle h k L
    · rw [heq, hval]
    · exact hval ▸ (hstrict x hx (by linarith) heq).le
  have hbound : splitMinimum h k L ≤ h * defect x + k * defect y := by
    simpa only [splitCost, hy'] using hC
  refine ⟨hbound.trans hle, ?_⟩
  constructor
  · intro heq
    have hnoslack : p A v + p w B ≤ L := by
      by_contra! hslack
      have hlt' := hlt (by linarith)
      linarith
    have hsum : p A v + p w B = L := by
      have htri₁ := projectiveAngle_triangle hA hv hB
      have htri₂ := projectiveAngle_triangle hv hw hB
      linarith
    have hx₀ : 0 ≤ p A v := Real.arccos_nonneg _
    have hy₀ : 0 ≤ p w B := Real.arccos_nonneg _
    have hcost : splitCost h k L (p A v) = splitMinimum h k L := by
      rw [splitCost, show L - p A v = p w B by linarith, heq]
    have hs : p A v = splitAngle h k L := by
      by_contra hne
      have hlt' := hstrict (p A v) hx₀ (by linarith) hne
      linarith
    exact ⟨hs, by linarith⟩
  · rintro ⟨hx', hy'⟩
    rw [hx', hy', ← hval]
    rfl

/-- For acute endpoint separation and positive weights, the squared-overlap cost
    over every unit lift has the R253 minimum. Equality determines the lift up
    to sign at the unique interior split on the short arc. -/
theorem unique_short_arc_weighted_split {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) {h k L : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hL₀ : 0 < L) (hL : L < Real.pi / 2) :
    let q := pinArc e f
    let s := splitAngle h k L
    0 < s ∧ s < L ∧ ‖q s‖ = 1 ∧
      ∀ z : V, ‖z‖ = 1 →
        let cost := h * defect (p e z) + k * defect (p z (q L))
        splitMinimum h k L ≤ cost ∧
          (cost = splitMinimum h k L ↔ z = q s ∨ z = -(q s)) := by
  let q := pinArc e f
  let s := splitAngle h k L
  obtain ⟨hs₀, hsL, _, _⟩ := weighted_angle_minimum hh hk hL₀ hL
  have hzero : q 0 = e := by simp [q, pinArc]
  have hdist {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (ht'L : t' ≤ L) :
      p (q t) (q t') = t' - t := projectiveAngle_pinArc he hf hef htt' (by linarith)
  have hspan : p e (q L) = L := by
    simpa only [hzero, sub_zero] using hdist le_rfl hL₀.le le_rfl
  refine ⟨hs₀, hsL, norm_pinArc he hf hef s, fun z hz => ?_⟩
  obtain ⟨hle, heq⟩ := weighted_outer_split he hz hz (norm_pinArc he hf hef L) hh hk
    hL₀ hL (by rw [hspan, projectiveAngle_self_unit hz, zero_add])
  refine ⟨hle, heq.trans ⟨?_, ?_⟩⟩
  · rintro ⟨hs, ht⟩
    have h := eq_or_eq_neg_pinArc_of_projectiveAngle_add he hf hef hz hL₀ hL
      (by rw [hs, ht]; ring)
    simpa only [hs] using h
  · intro hz'
    have hleft : p e (q s) = s := by
      simpa only [hzero, sub_zero] using hdist le_rfl hs₀.le hsL.le
    have hright : p (q s) (q L) = L - s := hdist hs₀.le hsL.le le_rfl
    exact ⟨(angle_eq_of_signed (Or.inl rfl) hz').trans hleft,
      (angle_eq_of_signed hz' (Or.inl rfl)).trans hright⟩

private theorem signed_pinArc_of_dist_le {e f z : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) (hz : ‖z‖ = 1) {δ t : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ < Real.pi / 2) (hspan : p e (pinArc e f δ) = δ)
    (hleft : p e z ≤ t) (hright : p z (pinArc e f δ) ≤ δ - t) :
    z = pinArc e f t ∨ z = -pinArc e f t := by
  have htriangle := projectiveAngle_triangle he hz (norm_pinArc he hf hef δ)
  rw [hspan] at htriangle
  have heq : p e z = t := by linarith
  have h := eq_or_eq_neg_pinArc_of_projectiveAngle_add he hf hef hz hδ₀ hδ
    (by linarith)
  rwa [heq] at h

/-- At fixed interior middle separation, equality in the R253 five-face bound
    specifies all three unit lifts independently up to sign. -/
theorem fixed_middle_short_arc_split {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) {δ d a b η l r : ℝ} (hd₀ : 0 < d) (hdδ : d < δ)
    (hδ : δ < Real.pi / 2) (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (hl : 0 < l) (hr : 0 < r) :
    let q := pinArc e f
    let x := splitAngle l r (δ - d)
    let s := splitAngle a b d
    let E := splitMinimum a b d + η * defect d + splitMinimum l r (δ - d)
    0 < x ∧ x < x + s ∧ x + s < x + d ∧ x + d < δ ∧
      p (q x) (q (x + d)) = d ∧
      action a b η l r e (q δ) (q (x + s)) (q x) (q (x + d)) = E ∧
      ∀ u v w : V, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → p v w = d →
        E ≤ action a b η l r e (q δ) u v w ∧
          (action a b η l r e (q δ) u v w = E ↔
            (v = q x ∨ v = -(q x)) ∧
            (u = q (x + s) ∨ u = -(q (x + s))) ∧
            (w = q (x + d) ∨ w = -(q (x + d)))) := by
  let q := pinArc e f
  let B := q δ
  let x := splitAngle l r (δ - d)
  let s := splitAngle a b d
  have hδ₀ := hd₀.trans hdδ
  have hd := hdδ.trans hδ
  have hD₀ := sub_pos.mpr hdδ
  have hD : δ - d < Real.pi / 2 := by linarith
  have hB := norm_pinArc he hf hef δ
  have hzero : q 0 = e := by simp [q, pinArc]
  have hspan : p e B = δ := by
    simpa only [q, B, hzero, sub_zero] using projectiveAngle_pinArc he hf hef
      hδ₀.le (show δ - 0 ≤ Real.pi / 2 by simpa using hδ.le)
  obtain ⟨hx₀, hxs, hsd, hdend, hsep, hval, hbound⟩ :=
    fixed_middle_angle_minimum he hf hef hd₀ hdδ hδ ha hb hη hl hr
  refine ⟨hx₀, hxs, hsd, hdend, hsep, hval, fun u v w hu hv hw hdvw => ?_⟩
  refine ⟨hbound u v w hu hv hw hdvw, ?_⟩
  constructor
  · intro heq
    obtain ⟨hin, hinEq⟩ := weighted_outer_split hv hu hu hw ha hb hd₀ hd
      (by rw [hdvw, projectiveAngle_self_unit hu, zero_add])
    obtain ⟨hout, houtEq⟩ := weighted_outer_split he hv hw hB hl hr hD₀ hD
      (by rw [hspan, hdvw]; ring)
    rw [action, hdvw] at heq
    obtain ⟨hleft, hright⟩ := houtEq.mp (by linarith)
    obtain ⟨hvu, huw⟩ := hinEq.mp (by linarith)
    have htri_v := projectiveAngle_triangle hv hw hB
    have htri_w := projectiveAngle_triangle he hv hw
    have htri_u₁ := projectiveAngle_triangle he hv hu
    have htri_u₂ := projectiveAngle_triangle hu hw hB
    exact ⟨signed_pinArc_of_dist_le he hf hef hv hδ₀ hδ hspan hleft.le
        (by linarith),
      signed_pinArc_of_dist_le he hf hef hu hδ₀ hδ hspan (by linarith)
        (by linarith),
      signed_pinArc_of_dist_le he hf hef hw hδ₀ hδ hspan (by linarith)
        (by linarith)⟩
  · rintro ⟨hv', hu', hw'⟩
    calc
      _ = action a b η l r e B (q (x + s)) (q x) (q (x + d)) := by
        simp only [action, angle_eq_of_signed hv' hu', angle_eq_of_signed hu' hw',
          angle_eq_of_signed hv' hw', angle_eq_of_signed (Or.inl rfl) hv',
          angle_eq_of_signed hw' (Or.inl rfl), B, q, x, s]
      _ = _ := hval

/-- The fixed-separation equality characterization at the exact accepted #3432
    pin lifts, with the four positive face weights and nonnegative coupling. -/
theorem fixed_middle_short_arc_split_3432 {I J : V}
    (hI : ‖I‖ = 1) (hJ : ‖J‖ = 1) (hIJ : ⟪I, J⟫ = 0)
    {d a b η l r : ℝ} (hd₀ : 0 < d) (hdδ : d < Real.arccos (7 / 25))
    (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η) (hl : 0 < l) (hr : 0 < r) :
    let δ := Real.arccos (7 / 25)
    let A := (3 / 5 : ℝ) • I + (4 / 5 : ℝ) • J
    let B := (-3 / 5 : ℝ) • I + (4 / 5 : ℝ) • J
    let q := pinArc A ((-4 / 5 : ℝ) • I + (3 / 5 : ℝ) • J)
    let x := splitAngle l r (δ - d)
    let s := splitAngle a b d
    let E := splitMinimum a b d + η * defect d + splitMinimum l r (δ - d)
    δ < Real.pi / 2 ∧ 0 < x ∧ x < x + s ∧ x + s < x + d ∧ x + d < δ ∧
      ‖q (x + s)‖ = 1 ∧ ‖q x‖ = 1 ∧ ‖q (x + d)‖ = 1 ∧
      p (q x) (q (x + d)) = d ∧
      action a b η l r A B (q (x + s)) (q x) (q (x + d)) = E ∧
      ∀ u v w : V, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → p v w = d →
        E ≤ action a b η l r A B u v w ∧
          (action a b η l r A B u v w = E ↔
            (v = q x ∨ v = -(q x)) ∧
            (u = q (x + s) ∨ u = -(q (x + s))) ∧
            (w = q (x + d) ∨ w = -(q (x + d)))) := by
  dsimp only
  obtain ⟨_, hδ, hA, hf, hAf, _, hB⟩ := pins3432_on_arc hI hJ hIJ
  obtain ⟨hx₀, hxs, hsd, hdend, hsep, hval, hrigid⟩ :=
    fixed_middle_short_arc_split hA hf hAf hd₀ hdδ hδ ha hb hη hl hr
  rw [hB] at hval hrigid
  exact ⟨hδ, hx₀, hxs, hsd, hdend, norm_pinArc hA hf hAf _, norm_pinArc hA hf hAf _,
    norm_pinArc hA hf hAf _, hsep, hval, hrigid⟩

end
end PositiveWeightComparison
