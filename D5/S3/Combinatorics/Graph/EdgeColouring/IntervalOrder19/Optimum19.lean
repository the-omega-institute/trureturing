/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The greatest attainable interval edge-coloring span at order 19 is 31. -/

/-
admission_basis: open-problem-resolution
Direct frozen dependencies: none.
proof_shape and live content
noColoring32 applies the finite comparison to the cut profile.
span_le31 uses the obstruction via initial palette truncation.
exactOptimum19 combines the checked attaining coloring with the universal bound.
This case of Lin, arXiv:2612.05310v1, §11, p. 31, is the scope of issue #40703.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.EventCuts
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder19.Potential19
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder19.Witness19

/-! Attainment and the universal upper bound for order 19. -/

set_option autoImplicit false

namespace IntervalOrder19
open IntervalColoring

/-- No simple interval edge-coloring on 19 vertices uses 32 colors. -/
theorem noColoring32 : IsEmpty (Coloring 19 32) := by
  refine ⟨fun G => ?_⟩
  obtain ⟨coord, hprofile⟩ := G.exists_cut_profile
  have hend := comparison_endpoint_bound (k := 511) (V := comparison)
    (by decide) (by decide) hprofile (by decide) (by decide)
    (fun x b hx hb hr => by simpa using comparison_diff x b hx hb hr)
  exact (not_le_of_gt (by decide : 9709 * (2 * (19 : ℤ) - 2 - 32) <
    comparison 1 + comparison (19 - 1))) hend

/-- Truncation rules out every larger natural span. -/
theorem span_le31 {span : ℕ} (G : Coloring 19 span) : span ≤ 31 := by
  by_contra! h
  exact noColoring32.false (G.truncate 32 (by omega))

/-- The greatest attainable interval edge-coloring span on 19 vertices. -/
theorem exactOptimum19 : IsGreatest {span : ℕ | Nonempty (Coloring 19 span)} 31 := by
  refine ⟨⟨witness31⟩, ?_⟩
  rintro span ⟨G⟩
  exact span_le31 G

end IntervalOrder19
