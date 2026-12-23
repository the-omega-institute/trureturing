/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target11/Patterns90000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target11/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target11/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for E@po. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target11.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target11.Patterns90000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPatternAt Target11.edges 9 (Target11.table.read 9 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → (fun i => checkPatternAt Target11.edges 9 (Target11.table.read 9 i)) i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked16_22 : ∀ i, 16 ≤ i → i < 22 → (fun i => checkPatternAt Target11.edges 9 (Target11.table.read 9 i)) i = true :=
  checkBlock_sound (start := 16) (count := 6) rfl

private theorem checked8_22 : ∀ i, 8 ≤ i → i < 22 → (fun i => checkPatternAt Target11.edges 9 (Target11.table.read 9 i)) i = true :=
  replay_split checked8_16 checked16_22

theorem checked0_22 : ∀ i, 0 ≤ i → i < 22 → (fun i => checkPatternAt Target11.edges 9 (Target11.table.read 9 i)) i = true :=
  replay_split checked0_8 checked8_22

set_option linter.style.longLine.maxLineLength 135

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target11.Patterns90000
