/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The greatest attainable interval edge-coloring span at order 15 is 23. -/

/-
admission_basis: open-problem-resolution
Direct frozen dependencies: none.
proof_shape and live content
noColoring24 applies the finite comparison to the cut profile.
span_le23 uses the obstruction via initial palette truncation.
exactOptimum15 combines the checked attaining coloring with the universal bound.
This case of Lin, arXiv:2612.05310v1, §11, p. 31, is the scope of issue #40692.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.EventCuts
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15.Potential15
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15.Witness15

/-! Attainment and the universal upper bound for order 15. -/

set_option autoImplicit false

namespace IntervalOrder15
open IntervalColoring

/-- No simple interval edge-coloring on 15 vertices uses 24 colors. -/
theorem noColoring24 : IsEmpty (Coloring 15 24) := by
  refine ⟨fun G => ?_⟩
  obtain ⟨coord, hprofile⟩ := G.exists_cut_profile
  have hend := comparison_endpoint_bound (k := 1) (V := comparison)
    (by decide) (by decide) hprofile (by decide) (by decide)
    (fun x b hx hb hr => by simpa using comparison_diff x b hx hb hr)
  exact (not_le_of_gt (by decide : 15 * (2 * (15 : ℤ) - 2 - 24) <
    comparison 1 + comparison (15 - 1))) hend

/-- Truncation rules out every larger natural span. -/
theorem span_le23 {span : ℕ} (G : Coloring 15 span) : span ≤ 23 := by
  by_contra! h
  exact noColoring24.false (G.truncate 24 (by omega))

/-- The greatest attainable interval edge-coloring span on 15 vertices. -/
theorem exactOptimum15 : IsGreatest {span : ℕ | Nonempty (Coloring 15 span)} 23 := by
  refine ⟨⟨witness23⟩, ?_⟩
  rintro span ⟨G⟩
  exact span_le23 G

end IntervalOrder15
