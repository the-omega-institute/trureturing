/- GID: D5/S3/Geometry/PlanarTriangulation/Flip/Circuit
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal circuit lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Definitions
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

/-- The relation among the four vertices of two intersecting open
    diagonals has positive coefficients on one diagonal and negative
    coefficients on the other. -/
theorem crossing_diagonals_circuit (p : Fin 4 → Point)
    (hx : (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty) :
    ∃ d : Fin 4 → ℝ,
      0 < d 0 ∧ 0 < d 1 ∧ d 2 < 0 ∧ d 3 < 0 ∧
      (∑ i, d i) = 0 ∧ (∑ i, d i • p i) = 0 := by
  obtain ⟨z, hz₁, hz₂⟩ := hx
  obtain ⟨a,b,ha,hb,hab,hz₁⟩ := hz₁
  obtain ⟨c,e,hc,he,hce,hz₂⟩ := hz₂
  let d : Fin 4 → ℝ := ![a,b,-c,-e]
  refine ⟨d,ha,hb,neg_neg_of_pos hc,neg_neg_of_pos he,?_,?_⟩
  · rw [Fin.sum_univ_four]
    change a + b + -c + -e = 0
    linarith only [hab,hce]
  · rw [Fin.sum_univ_four]
    change a • p 0 + b • p 1 + (-c) • p 2 + (-e) • p 3 = 0
    simp only [neg_smul]
    rw [← sub_eq_zero] at hz₁
    rw [← sub_eq_zero] at hz₂
    linear_combination hz₁ - hz₂

end D5.S3.Geometry.PlanarTriangulation
