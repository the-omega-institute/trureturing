/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47/Patterns81024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for GGC?KK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns81024

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1024) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1032_1040 : ∀ i, 1032 ≤ i → i < 1040 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1032) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1040_1048 : ∀ i, 1040 ≤ i → i < 1048 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1040) (count := 8) rfl

private theorem checked1032_1048 : ∀ i, 1032 ≤ i → i < 1048 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  replay_split checked1032_1040 checked1040_1048

private theorem checked1024_1048 : ∀ i, 1024 ≤ i → i < 1048 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  replay_split checked1024_1032 checked1032_1048

set_option maxHeartbeats 1000000 in
private theorem checked1048_1056 : ∀ i, 1048 ≤ i → i < 1056 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1048) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1056_1064 : ∀ i, 1056 ≤ i → i < 1064 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1056) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1064_1071 : ∀ i, 1064 ≤ i → i < 1071 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1064) (count := 7) rfl

private theorem checked1056_1071 : ∀ i, 1056 ≤ i → i < 1071 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  replay_split checked1056_1064 checked1064_1071

private theorem checked1048_1071 : ∀ i, 1048 ≤ i → i < 1071 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  replay_split checked1048_1056 checked1056_1071

theorem checked1024_1071 : ∀ i, 1024 ≤ i → i < 1071 → (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  replay_split checked1024_1048 checked1048_1071

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns81024
