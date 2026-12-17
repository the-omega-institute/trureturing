/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/EhW/Patterns04
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/EhW/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/EhW/Patterns04.PatternsRange1152To1170
   digest: Replay a range of distinct chain patterns for E@hW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.EhW.Data

/-! Replay a range of distinct chain patterns for E@hW. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.EhW

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness YoshidaChainProjection

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

private theorem PatternsBlock1152 : ∀ i, 1152 ≤ i → i < 1161 → checkPatternAt i = true :=
  checkBlock_sound (start := 1152) (count := 9) rfl

private theorem PatternsBlock1161 : ∀ i, 1161 ≤ i → i < 1170 → checkPatternAt i = true :=
  checkBlock_sound (start := 1161) (count := 9) rfl

private theorem PatternsBlock1170 : ∀ i, 1170 ≤ i → i < 1179 → checkPatternAt i = true :=
  checkBlock_sound (start := 1170) (count := 9) rfl

private theorem PatternsBlock1179 : ∀ i, 1179 ≤ i → i < 1181 → checkPatternAt i = true :=
  checkBlock_sound (start := 1179) (count := 2) rfl

theorem PatternsRange1152To1170 : ∀ i, 1152 ≤ i → i < 1170 → checkPatternAt i = true :=
  replay_split PatternsBlock1152 PatternsBlock1161

theorem PatternsRange1170To1181 : ∀ i, 1170 ≤ i → i < 1181 → checkPatternAt i = true :=
  replay_split PatternsBlock1170 PatternsBlock1179

theorem PatternsShard4 : ∀ i, 1152 ≤ i → i < 1181 → checkPatternAt i = true :=
  replay_split PatternsRange1152To1170 PatternsRange1170To1181

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 220

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.EhW
