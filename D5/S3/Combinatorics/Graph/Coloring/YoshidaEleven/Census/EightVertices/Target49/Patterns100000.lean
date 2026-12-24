/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Patterns100000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G_K?GK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Patterns100000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked16_24 : ∀ i, 16 ≤ i → i < 24 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 16) (count := 8) rfl

private theorem checked8_24 : ∀ i, 8 ≤ i → i < 24 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked8_16 checked16_24

private theorem checked0_24 : ∀ i, 0 ≤ i → i < 24 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked0_8 checked8_24

set_option maxHeartbeats 1000000 in
private theorem checked24_32 : ∀ i, 24 ≤ i → i < 32 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 24) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked32_40 : ∀ i, 32 ≤ i → i < 40 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 32) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked40_48 : ∀ i, 40 ≤ i → i < 48 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 40) (count := 8) rfl

private theorem checked32_48 : ∀ i, 32 ≤ i → i < 48 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked32_40 checked40_48

private theorem checked24_48 : ∀ i, 24 ≤ i → i < 48 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked24_32 checked32_48

private theorem checked0_48 : ∀ i, 0 ≤ i → i < 48 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked0_24 checked24_48

set_option maxHeartbeats 1000000 in
private theorem checked48_56 : ∀ i, 48 ≤ i → i < 56 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 48) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked56_64 : ∀ i, 56 ≤ i → i < 64 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 56) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked64_72 : ∀ i, 64 ≤ i → i < 72 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 64) (count := 8) rfl

private theorem checked56_72 : ∀ i, 56 ≤ i → i < 72 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked56_64 checked64_72

private theorem checked48_72 : ∀ i, 48 ≤ i → i < 72 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked48_56 checked56_72

set_option maxHeartbeats 1000000 in
private theorem checked72_80 : ∀ i, 72 ≤ i → i < 80 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 72) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked80_88 : ∀ i, 80 ≤ i → i < 88 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 80) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked88_91 : ∀ i, 88 ≤ i → i < 91 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  checkBlock_sound (start := 88) (count := 3) rfl

private theorem checked80_91 : ∀ i, 80 ≤ i → i < 91 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked80_88 checked88_91

private theorem checked72_91 : ∀ i, 72 ≤ i → i < 91 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked72_80 checked80_91

private theorem checked48_91 : ∀ i, 48 ≤ i → i < 91 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked48_72 checked72_91

theorem checked0_91 : ∀ i, 0 ≤ i → i < 91 → (fun i => checkPatternAt Target49.edges 10 (Target49.table.read 10 i)) i = true :=
  replay_split checked0_48 checked48_91

set_option linter.style.longLine.maxLineLength 137

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Patterns100000
