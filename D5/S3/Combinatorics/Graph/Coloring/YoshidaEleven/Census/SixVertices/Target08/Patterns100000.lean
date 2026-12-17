/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08/Patterns100000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for E?Fw. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Patterns100000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

private theorem checked0_16 : ∀ i, 0 ≤ i → i < 16 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked0_8 checked8_16

set_option maxHeartbeats 1000000 in
private theorem checked16_24 : ∀ i, 16 ≤ i → i < 24 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 16) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked24_32 : ∀ i, 24 ≤ i → i < 32 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 24) (count := 8) rfl

private theorem checked16_32 : ∀ i, 16 ≤ i → i < 32 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked16_24 checked24_32

private theorem checked0_32 : ∀ i, 0 ≤ i → i < 32 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked0_16 checked16_32

set_option maxHeartbeats 1000000 in
private theorem checked32_40 : ∀ i, 32 ≤ i → i < 40 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 32) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked40_48 : ∀ i, 40 ≤ i → i < 48 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 40) (count := 8) rfl

private theorem checked32_48 : ∀ i, 32 ≤ i → i < 48 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked32_40 checked40_48

set_option maxHeartbeats 1000000 in
private theorem checked48_56 : ∀ i, 48 ≤ i → i < 56 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 48) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked56_64 : ∀ i, 56 ≤ i → i < 64 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 56) (count := 8) rfl

private theorem checked48_64 : ∀ i, 48 ≤ i → i < 64 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked48_56 checked56_64

private theorem checked32_64 : ∀ i, 32 ≤ i → i < 64 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked32_48 checked48_64

private theorem checked0_64 : ∀ i, 0 ≤ i → i < 64 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked0_32 checked32_64

set_option maxHeartbeats 1000000 in
private theorem checked64_72 : ∀ i, 64 ≤ i → i < 72 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 64) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked72_80 : ∀ i, 72 ≤ i → i < 80 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 72) (count := 8) rfl

private theorem checked64_80 : ∀ i, 64 ≤ i → i < 80 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked64_72 checked72_80

set_option maxHeartbeats 1000000 in
private theorem checked80_88 : ∀ i, 80 ≤ i → i < 88 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 80) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked88_96 : ∀ i, 88 ≤ i → i < 96 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 88) (count := 8) rfl

private theorem checked80_96 : ∀ i, 80 ≤ i → i < 96 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked80_88 checked88_96

private theorem checked64_96 : ∀ i, 64 ≤ i → i < 96 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked64_80 checked80_96

set_option maxHeartbeats 1000000 in
private theorem checked96_104 : ∀ i, 96 ≤ i → i < 104 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 96) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked104_112 : ∀ i, 104 ≤ i → i < 112 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 104) (count := 8) rfl

private theorem checked96_112 : ∀ i, 96 ≤ i → i < 112 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked96_104 checked104_112

set_option maxHeartbeats 1000000 in
private theorem checked112_120 : ∀ i, 112 ≤ i → i < 120 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 112) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked120_123 : ∀ i, 120 ≤ i → i < 123 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  checkBlock_sound (start := 120) (count := 3) rfl

private theorem checked112_123 : ∀ i, 112 ≤ i → i < 123 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked112_120 checked120_123

private theorem checked96_123 : ∀ i, 96 ≤ i → i < 123 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked96_112 checked112_123

private theorem checked64_123 : ∀ i, 64 ≤ i → i < 123 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked64_96 checked96_123

theorem checked0_123 : ∀ i, 0 ≤ i → i < 123 → (fun i => checkPatternAt Target08.edges 10 (Target08.table.read 10 i)) i = true :=
  replay_split checked0_64 checked64_123

set_option linter.style.longLine.maxLineLength 141

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Patterns100000
