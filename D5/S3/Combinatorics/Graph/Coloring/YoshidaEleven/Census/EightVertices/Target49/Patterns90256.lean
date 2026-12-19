/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Patterns90256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G_K?GK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Patterns90256

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked256_264 : ∀ i, 256 ≤ i → i < 264 → (fun i => checkPatternAt Target49.edges 9 (Target49.table.read 9 i)) i = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked264_272 : ∀ i, 264 ≤ i → i < 272 → (fun i => checkPatternAt Target49.edges 9 (Target49.table.read 9 i)) i = true :=
  checkBlock_sound (start := 264) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked272_280 : ∀ i, 272 ≤ i → i < 280 → (fun i => checkPatternAt Target49.edges 9 (Target49.table.read 9 i)) i = true :=
  checkBlock_sound (start := 272) (count := 8) rfl

private theorem checked264_280 : ∀ i, 264 ≤ i → i < 280 → (fun i => checkPatternAt Target49.edges 9 (Target49.table.read 9 i)) i = true :=
  replay_split checked264_272 checked272_280

theorem checked256_280 : ∀ i, 256 ≤ i → i < 280 → (fun i => checkPatternAt Target49.edges 9 (Target49.table.read 9 i)) i = true :=
  replay_split checked256_264 checked264_280

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Patterns90256
