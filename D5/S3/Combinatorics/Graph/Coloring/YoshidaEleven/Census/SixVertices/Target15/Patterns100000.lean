/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15/Patterns100000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for EGcw. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Patterns100000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPatternAt Target15.edges 10 (Target15.table.read 10 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → (fun i => checkPatternAt Target15.edges 10 (Target15.table.read 10 i)) i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

private theorem checked0_16 : ∀ i, 0 ≤ i → i < 16 → (fun i => checkPatternAt Target15.edges 10 (Target15.table.read 10 i)) i = true :=
  replay_split checked0_8 checked8_16

set_option maxHeartbeats 1000000 in
private theorem checked16_24 : ∀ i, 16 ≤ i → i < 24 → (fun i => checkPatternAt Target15.edges 10 (Target15.table.read 10 i)) i = true :=
  checkBlock_sound (start := 16) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked24_32 : ∀ i, 24 ≤ i → i < 32 → (fun i => checkPatternAt Target15.edges 10 (Target15.table.read 10 i)) i = true :=
  checkBlock_sound (start := 24) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked32_37 : ∀ i, 32 ≤ i → i < 37 → (fun i => checkPatternAt Target15.edges 10 (Target15.table.read 10 i)) i = true :=
  checkBlock_sound (start := 32) (count := 5) rfl

private theorem checked24_37 : ∀ i, 24 ≤ i → i < 37 → (fun i => checkPatternAt Target15.edges 10 (Target15.table.read 10 i)) i = true :=
  replay_split checked24_32 checked32_37

private theorem checked16_37 : ∀ i, 16 ≤ i → i < 37 → (fun i => checkPatternAt Target15.edges 10 (Target15.table.read 10 i)) i = true :=
  replay_split checked16_24 checked24_37

theorem checked0_37 : ∀ i, 0 ≤ i → i < 37 → (fun i => checkPatternAt Target15.edges 10 (Target15.table.read 10 i)) i = true :=
  replay_split checked0_16 checked16_37

set_option linter.style.longLine.maxLineLength 137

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Patterns100000
