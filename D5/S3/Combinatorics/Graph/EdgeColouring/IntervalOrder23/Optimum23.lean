/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The greatest attainable interval edge-coloring span at order 23 is 38. -/

/-
 admission_basis: open-problem-resolution
 Direct frozen dependencies:
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring
   statement_id: sha256:58487ee5203a70926b2827aa43813876104d96feb8a5d42f148fd474498c3b8e
 proof_shape and live content
 span_le38 applies noColoring39 to Coloring.truncate at 39.
 exactOptimum23 combines the checked attaining coloring with the universal bound.
 This case of Lin, arXiv:2612.05310v1, §11, is the scope of issue #41163.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Potential23
import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23.Witness23

/-! Attainment and the universal upper bound for order 23. -/

set_option autoImplicit false

namespace IntervalOrder23
open IntervalColoring

/-- Truncation rules out every larger natural span. -/
theorem span_le38 {span : Nat} (G : Coloring 23 span) : span ≤ 38 := by
  by_contra! h
  exact noColoring39.false (G.truncate 39 (by omega))

/-- The greatest attainable interval edge-coloring span on order 23. -/
theorem exactOptimum23 : IsGreatest {span : Nat | Nonempty (Coloring 23 span)} 38 := by
  refine ⟨⟨witness38⟩, ?_⟩
  rintro span ⟨G⟩
  exact span_le38 G

end IntervalOrder23
