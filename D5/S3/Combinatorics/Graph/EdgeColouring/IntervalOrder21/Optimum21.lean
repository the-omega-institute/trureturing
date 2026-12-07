/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The greatest attainable interval edge-coloring span at order 21 is 34. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder21.Arithmetic
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder21.Witness21

set_option autoImplicit false

namespace IntervalOrder21
open IntervalColoring

/-- No simple interval edge-coloring on 21 vertices uses 35 colors. -/
theorem noColoring35 : IsEmpty (Coloring 21 35) := by
  refine ⟨fun G => ?_⟩
  obtain ⟨H, z, b, hH, h, p⟩ := normalized_profile G
  exact arithmetic_exclusion H z b hH h p

/-- Truncation rules out every higher natural span. -/
theorem span_le34 {s : Nat} (G : Coloring 21 s) : s ≤ 34 := by
  by_contra! h
  exact noColoring35.false (G.truncate 35 (by omega))

/-- The greatest attainable interval edge-coloring span on 21 vertices. -/
theorem exactOptimum21 : IsGreatest {s : Nat | Nonempty (IntervalColoring.Coloring 21 s)} 34 := by
  refine ⟨⟨witness34⟩, ?_⟩
  rintro s ⟨G⟩
  exact span_le34 G

end IntervalOrder21
