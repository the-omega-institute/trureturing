/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns04
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns04.PatternsShard4
   digest: Replay a range of distinct chain patterns for ECXo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Data

/-! Replay a range of distinct chain patterns for ECXo. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness YoshidaChainProjection

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

private theorem PatternsBlock1152 : ∀ i, 1152 ≤ i → i < 1161 → checkPatternAt i = true :=
  checkBlock_sound (start := 1152) (count := 9) rfl

private theorem PatternsBlock1161 : ∀ i, 1161 ≤ i → i < 1166 → checkPatternAt i = true :=
  checkBlock_sound (start := 1161) (count := 5) rfl

theorem PatternsShard4 : ∀ i, 1152 ≤ i → i < 1166 → checkPatternAt i = true :=
  replay_split PatternsBlock1152 PatternsBlock1161

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 213

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
