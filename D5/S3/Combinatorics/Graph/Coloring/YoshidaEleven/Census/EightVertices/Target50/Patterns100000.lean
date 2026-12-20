/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Patterns100000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G`?GOK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Patterns100000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

private theorem checked0_16 : ∀ i, 0 ≤ i → i < 16 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  replay_split checked0_8 checked8_16

set_option maxHeartbeats 1000000 in
private theorem checked16_24 : ∀ i, 16 ≤ i → i < 24 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  checkBlock_sound (start := 16) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked24_32 : ∀ i, 24 ≤ i → i < 32 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  checkBlock_sound (start := 24) (count := 8) rfl

private theorem checked16_32 : ∀ i, 16 ≤ i → i < 32 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  replay_split checked16_24 checked24_32

private theorem checked0_32 : ∀ i, 0 ≤ i → i < 32 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  replay_split checked0_16 checked16_32

set_option maxHeartbeats 1000000 in
private theorem checked32_40 : ∀ i, 32 ≤ i → i < 40 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  checkBlock_sound (start := 32) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked40_48 : ∀ i, 40 ≤ i → i < 48 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  checkBlock_sound (start := 40) (count := 8) rfl

private theorem checked32_48 : ∀ i, 32 ≤ i → i < 48 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  replay_split checked32_40 checked40_48

set_option maxHeartbeats 1000000 in
private theorem checked48_56 : ∀ i, 48 ≤ i → i < 56 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  checkBlock_sound (start := 48) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked56_63 : ∀ i, 56 ≤ i → i < 63 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  checkBlock_sound (start := 56) (count := 7) rfl

private theorem checked48_63 : ∀ i, 48 ≤ i → i < 63 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  replay_split checked48_56 checked56_63

private theorem checked32_63 : ∀ i, 32 ≤ i → i < 63 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  replay_split checked32_48 checked48_63

theorem checked0_63 : ∀ i, 0 ≤ i → i < 63 → (fun i => checkPatternAt Target50.edges 10 (Target50.table.read 10 i)) i = true :=
  replay_split checked0_32 checked32_63

set_option linter.style.longLine.maxLineLength 137

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Patterns100000
