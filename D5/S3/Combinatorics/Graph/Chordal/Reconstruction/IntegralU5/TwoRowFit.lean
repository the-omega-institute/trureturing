/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5/TwoRowFit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Splitting a difference word constructs a common right multiplier. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric

set_option autoImplicit false

namespace IntegralU5

theorem two_rows_admit_length_three_fit {X Y : U5} (hXY : WordDistLe 6 X Y) :
    ∃ Z : U5, HasWordLenLe 3 (X * Z) ∧ HasWordLenLe 3 (Y * Z) := by
  obtain ⟨w, hlen, hw, hprod⟩ := hXY
  let u := w.take 3
  let v := w.drop 3
  have hu : HasWordLenLe 3 u.prod :=
    ⟨u, by simp [u], fun L hL => hw L (List.mem_of_mem_take hL), rfl⟩
  have hv : HasWordLenLe 3 v.prod :=
    ⟨v, by simp [v]; omega, fun L hL => hw L (List.mem_of_mem_drop hL), rfl⟩
  have hs : u.prod * v.prod = X * Y⁻¹ := by
    rw [← List.prod_append, List.take_append_drop]
    exact hprod
  refine ⟨Y⁻¹ * v.prod⁻¹, ?_, ?_⟩
  · rw [← mul_assoc, ← hs, mul_assoc, mul_inv_cancel, mul_one]
    exact hu
  · simpa [← mul_assoc] using wordLen_inv hv

end IntegralU5
