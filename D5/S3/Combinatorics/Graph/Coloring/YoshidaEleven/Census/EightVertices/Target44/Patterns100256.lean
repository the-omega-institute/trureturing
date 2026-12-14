/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns100256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns100256

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked256_264 : ∀ i, 256 ≤ i → i < 264 → (fun i => checkPatternAt Target44.edges 10 (Target44.table.read 10 i)) i = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked264_272 : ∀ i, 264 ≤ i → i < 272 → (fun i => checkPatternAt Target44.edges 10 (Target44.table.read 10 i)) i = true :=
  checkBlock_sound (start := 264) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked272_275 : ∀ i, 272 ≤ i → i < 275 → (fun i => checkPatternAt Target44.edges 10 (Target44.table.read 10 i)) i = true :=
  checkBlock_sound (start := 272) (count := 3) rfl

private theorem checked264_275 : ∀ i, 264 ≤ i → i < 275 → (fun i => checkPatternAt Target44.edges 10 (Target44.table.read 10 i)) i = true :=
  replay_split checked264_272 checked272_275

theorem checked256_275 : ∀ i, 256 ≤ i → i < 275 → (fun i => checkPatternAt Target44.edges 10 (Target44.table.read 10 i)) i = true :=
  replay_split checked256_264 checked264_275

set_option linter.style.longLine.maxLineLength 141

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns100256
