/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target46/Patterns90000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target46/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target46/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for GG?OSK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target46.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target46.Patterns90000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

private theorem checked0_16 : ∀ i, 0 ≤ i → i < 16 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked0_8 checked8_16

set_option maxHeartbeats 1000000 in
private theorem checked16_24 : ∀ i, 16 ≤ i → i < 24 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 16) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked24_32 : ∀ i, 24 ≤ i → i < 32 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 24) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked32_40 : ∀ i, 32 ≤ i → i < 40 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 32) (count := 8) rfl

private theorem checked24_40 : ∀ i, 24 ≤ i → i < 40 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked24_32 checked32_40

private theorem checked16_40 : ∀ i, 16 ≤ i → i < 40 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked16_24 checked24_40

private theorem checked0_40 : ∀ i, 0 ≤ i → i < 40 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked0_16 checked16_40

set_option maxHeartbeats 1000000 in
private theorem checked40_48 : ∀ i, 40 ≤ i → i < 48 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 40) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked48_56 : ∀ i, 48 ≤ i → i < 56 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 48) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked56_64 : ∀ i, 56 ≤ i → i < 64 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 56) (count := 8) rfl

private theorem checked48_64 : ∀ i, 48 ≤ i → i < 64 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked48_56 checked56_64

private theorem checked40_64 : ∀ i, 40 ≤ i → i < 64 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked40_48 checked48_64

set_option maxHeartbeats 1000000 in
private theorem checked64_72 : ∀ i, 64 ≤ i → i < 72 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 64) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked72_80 : ∀ i, 72 ≤ i → i < 80 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 72) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked80_88 : ∀ i, 80 ≤ i → i < 88 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 80) (count := 8) rfl

private theorem checked72_88 : ∀ i, 72 ≤ i → i < 88 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked72_80 checked80_88

private theorem checked64_88 : ∀ i, 64 ≤ i → i < 88 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked64_72 checked72_88

private theorem checked40_88 : ∀ i, 40 ≤ i → i < 88 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked40_64 checked64_88

private theorem checked0_88 : ∀ i, 0 ≤ i → i < 88 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked0_40 checked40_88

set_option maxHeartbeats 1000000 in
private theorem checked88_96 : ∀ i, 88 ≤ i → i < 96 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 88) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked96_104 : ∀ i, 96 ≤ i → i < 104 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 96) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked104_112 : ∀ i, 104 ≤ i → i < 112 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 104) (count := 8) rfl

private theorem checked96_112 : ∀ i, 96 ≤ i → i < 112 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked96_104 checked104_112

private theorem checked88_112 : ∀ i, 88 ≤ i → i < 112 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked88_96 checked96_112

set_option maxHeartbeats 1000000 in
private theorem checked112_120 : ∀ i, 112 ≤ i → i < 120 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 112) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked120_128 : ∀ i, 120 ≤ i → i < 128 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 120) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked128_136 : ∀ i, 128 ≤ i → i < 136 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 128) (count := 8) rfl

private theorem checked120_136 : ∀ i, 120 ≤ i → i < 136 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked120_128 checked128_136

private theorem checked112_136 : ∀ i, 112 ≤ i → i < 136 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked112_120 checked120_136

private theorem checked88_136 : ∀ i, 88 ≤ i → i < 136 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked88_112 checked112_136

set_option maxHeartbeats 1000000 in
private theorem checked136_144 : ∀ i, 136 ≤ i → i < 144 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 136) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked144_152 : ∀ i, 144 ≤ i → i < 152 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 144) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked152_160 : ∀ i, 152 ≤ i → i < 160 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 152) (count := 8) rfl

private theorem checked144_160 : ∀ i, 144 ≤ i → i < 160 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked144_152 checked152_160

private theorem checked136_160 : ∀ i, 136 ≤ i → i < 160 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked136_144 checked144_160

set_option maxHeartbeats 1000000 in
private theorem checked160_168 : ∀ i, 160 ≤ i → i < 168 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 160) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked168_176 : ∀ i, 168 ≤ i → i < 176 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 168) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked176_182 : ∀ i, 176 ≤ i → i < 182 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  checkBlock_sound (start := 176) (count := 6) rfl

private theorem checked168_182 : ∀ i, 168 ≤ i → i < 182 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked168_176 checked176_182

private theorem checked160_182 : ∀ i, 160 ≤ i → i < 182 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked160_168 checked168_182

private theorem checked136_182 : ∀ i, 136 ≤ i → i < 182 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked136_160 checked160_182

private theorem checked88_182 : ∀ i, 88 ≤ i → i < 182 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked88_136 checked136_182

theorem checked0_182 : ∀ i, 0 ≤ i → i < 182 → (fun i => checkPatternAt Target46.edges 9 (Target46.table.read 9 i)) i = true :=
  replay_split checked0_88 checked88_182

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target46.Patterns90000
