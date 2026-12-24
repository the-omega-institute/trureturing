/- GID: D5/S3/Geometry/PlanarTriangulation/Flip/QuadBoundary
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal quad boundary lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Flip.HullInterior

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

/-- A point with a positive convex representation in a full dimensional
    triangle belongs to the interior of that triangle. -/
theorem interior_of_positive_triangle (p : Fin 3 → Point)
    (hp : AffineIndependent ℝ p) {w : Fin 3 → ℝ} {x : Point}
    (hw : represents p x w) (hpos : ∀ i, 0 < w i) :
    x ∈ interior (convexHull ℝ (Set.range p)) := by
  have htop := hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [Module.finrank_fintype_fun_eq_card])
  let b : AffineBasis (Fin 3) ℝ Point := ⟨p,hp,htop⟩
  have hlin : (Finset.univ.affineCombination ℝ b w) = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw.2.1]
    exact hw.2.2
  change x ∈ interior (convexHull ℝ (Set.range b))
  rw [b.interior_convexHull]
  intro i
  rw [← hlin, b.coord_apply_combination_of_mem (Finset.mem_univ _) hw.2.1]
  exact hpos i

theorem interior_of_positive_quad (p : Fin 4 → Point)
    (hp : AffineIndependent ℝ (fun i : Fin 3 => p i.succ))
    {w : Fin 4 → ℝ} {x : Point}
    (hw : represents p x w) (hpos : ∀ i, 0 < w i) :
    x ∈ interior (convexHull ℝ (Set.range p)) := by
  let q (i : Fin 3) := p i.succ
  let a : ℝ := ∑ i : Fin 3, w i.succ
  have ha : 0 < a := Finset.sum_pos (fun i _ => hpos i.succ) Finset.univ_nonempty
  let v (i : Fin 3) := a⁻¹ * w i.succ
  let y : Point := ∑ i, v i • q i
  have hv : represents q y v := by
    refine ⟨fun i => mul_nonneg (inv_pos.mpr ha).le (hw.1 i.succ), ?_, rfl⟩
    change (∑ i : Fin 3, a⁻¹ * w i.succ) = 1
    rw [← mul_sum, show (∑ i : Fin 3, w i.succ) = a from rfl, inv_mul_cancel₀ ha.ne']
  have hy := interior_of_positive_triangle q hp hv (fun i => mul_pos (inv_pos.mpr ha) (hpos i.succ))
  have hsub : Set.range q ⊆ Set.range p := by
    rintro _ ⟨i,hi⟩
    exact ⟨i.succ,hi⟩
  have hin : y ∈ interior (convexHull ℝ (Set.range p)) :=
    interior_mono (convexHull_mono hsub) hy
  have hsum := hw.2.1
  rw [Fin.sum_univ_succ] at hsum
  have hab : a + w 0 = 1 := by change w 0 + a = 1 at hsum; linarith
  have hvec : a • y + w 0 • p 0 = x := by
    have hxy : a • y = ∑ i : Fin 3, w i.succ • p i.succ := by
      simp only [y, smul_sum, v, q, smul_smul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [hxy,add_comm]
    have he := hw.2.2
    rw [Fin.sum_univ_succ] at he
    exact he
  rw [← hvec]
  exact (convex_convexHull ℝ _).combo_interior_self_mem_interior hin
    (subset_convexHull ℝ _ (Set.mem_range_self 0)) ha (hw.1 0) hab

/-- On the boundary of a convex quadrilateral, convex weights on its four
    vertices are unique. -/
theorem unique_quad_boundary_weights (p : Fin 4 → Point)
    (hp : AffineIndependent ℝ (fun i : Fin 3 => p i.succ))
    (hc : (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty)
    {x : Point} (hx : x ∉ interior (convexHull ℝ (Set.range p)))
    {u v : Fin 4 → ℝ} (hu : represents p x u) (hv : represents p x v) : u = v := by
  obtain ⟨d,h0,h1,h2,h3,hd,hvec⟩ := crossing_diagonals_circuit p hc
  have hdne (i : Fin 4) : d i ≠ 0 := by
    fin_cases i
    · exact h0.ne'
    · exact h1.ne'
    · exact h2.ne
    · exact h3.ne
  have huv1 : (∑ i, (u i - v i)) = 0 := by simp only [sum_sub_distrib,hu.2.1,hv.2.1,sub_self]
  have huv2 : (∑ i, (u i - v i) • p i) = 0 := by
    simp only [sub_smul,sum_sub_distrib,hu.2.2,hv.2.2,sub_self]
  obtain ⟨c,hc'⟩ := affine_circuit_unique p hp d h0.ne' hd hvec (fun i => u i - v i) huv1 huv2
  by_cases hz : c = 0
  · funext i
    exact sub_eq_zero.mp (by simpa [hz] using hc' i)
  · exfalso
    apply hx
    let w (i : Fin 4) : ℝ := (2 : ℝ)⁻¹ * (u i + v i)
    have hwpos (i : Fin 4) : 0 < w i := by
      have hn : u i ≠ v i := fun e => (mul_ne_zero hz (hdne i)) (by rw [← hc' i,e,sub_self])
      have a := hu.1 i
      have b := hv.1 i
      apply mul_pos (by norm_num)
      by_contra! hh
      exact hn (by linarith)
    have hw : represents p x w := by
      refine ⟨fun i => (hwpos i).le, ?_, ?_⟩
      · simp only [w,← mul_sum,sum_add_distrib,hu.2.1,hv.2.1]
        norm_num
      · simp only [w,mul_smul,add_smul,← smul_sum,sum_add_distrib,hu.2.2,hv.2.2]
        module
    exact interior_of_positive_quad p hp hw hwpos

end D5.S3.Geometry.PlanarTriangulation
