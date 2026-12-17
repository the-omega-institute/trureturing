/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/PatternsNine
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.exceptionalRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/PatternsNine.patternsnine_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns0_2 : ∀ i, 0 ≤ i → i < 2 → checkPattern9 i = true :=
  checkBlock_sound (start := 0) (count := 2) rfl

theorem patternsnine_checked (i : Nat) (hl : 0 ≤ i) (hu : i < 2) :
    checkPattern9 i = true :=
  patterns0_2 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 209

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
