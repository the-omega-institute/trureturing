/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target09/Patterns81024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target09/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target09/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for E?NW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target09.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target09.Patterns81024

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → (fun i => checkPatternAt Target09.edges 8 (Target09.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1024) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1032_1040 : ∀ i, 1032 ≤ i → i < 1040 → (fun i => checkPatternAt Target09.edges 8 (Target09.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1032) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1040_1046 : ∀ i, 1040 ≤ i → i < 1046 → (fun i => checkPatternAt Target09.edges 8 (Target09.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1040) (count := 6) rfl

private theorem checked1032_1046 : ∀ i, 1032 ≤ i → i < 1046 → (fun i => checkPatternAt Target09.edges 8 (Target09.table.read 8 i)) i = true :=
  replay_split checked1032_1040 checked1040_1046

theorem checked1024_1046 : ∀ i, 1024 ≤ i → i < 1046 → (fun i => checkPatternAt Target09.edges 8 (Target09.table.read 8 i)) i = true :=
  replay_split checked1024_1032 checked1032_1046

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target09.Patterns81024
