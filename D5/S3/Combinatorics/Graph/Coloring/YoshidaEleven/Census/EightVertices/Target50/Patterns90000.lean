/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Patterns90000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G`?GOK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Patterns90000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked16_24 : ∀ i, 16 ≤ i → i < 24 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 16) (count := 8) rfl

private theorem checked8_24 : ∀ i, 8 ≤ i → i < 24 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked8_16 checked16_24

private theorem checked0_24 : ∀ i, 0 ≤ i → i < 24 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked0_8 checked8_24

set_option maxHeartbeats 1000000 in
private theorem checked24_32 : ∀ i, 24 ≤ i → i < 32 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 24) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked32_40 : ∀ i, 32 ≤ i → i < 40 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 32) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked40_48 : ∀ i, 40 ≤ i → i < 48 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 40) (count := 8) rfl

private theorem checked32_48 : ∀ i, 32 ≤ i → i < 48 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked32_40 checked40_48

private theorem checked24_48 : ∀ i, 24 ≤ i → i < 48 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked24_32 checked32_48

private theorem checked0_48 : ∀ i, 0 ≤ i → i < 48 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked0_24 checked24_48

set_option maxHeartbeats 1000000 in
private theorem checked48_56 : ∀ i, 48 ≤ i → i < 56 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 48) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked56_64 : ∀ i, 56 ≤ i → i < 64 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 56) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked64_72 : ∀ i, 64 ≤ i → i < 72 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 64) (count := 8) rfl

private theorem checked56_72 : ∀ i, 56 ≤ i → i < 72 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked56_64 checked64_72

private theorem checked48_72 : ∀ i, 48 ≤ i → i < 72 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked48_56 checked56_72

set_option maxHeartbeats 1000000 in
private theorem checked72_80 : ∀ i, 72 ≤ i → i < 80 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 72) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked80_88 : ∀ i, 80 ≤ i → i < 88 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 80) (count := 8) rfl

private theorem checked72_88 : ∀ i, 72 ≤ i → i < 88 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked72_80 checked80_88

set_option maxHeartbeats 1000000 in
private theorem checked88_96 : ∀ i, 88 ≤ i → i < 96 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 88) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked96_104 : ∀ i, 96 ≤ i → i < 104 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 96) (count := 8) rfl

private theorem checked88_104 : ∀ i, 88 ≤ i → i < 104 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked88_96 checked96_104

private theorem checked72_104 : ∀ i, 72 ≤ i → i < 104 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked72_88 checked88_104

private theorem checked48_104 : ∀ i, 48 ≤ i → i < 104 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked48_72 checked72_104

private theorem checked0_104 : ∀ i, 0 ≤ i → i < 104 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked0_48 checked48_104

set_option maxHeartbeats 1000000 in
private theorem checked104_112 : ∀ i, 104 ≤ i → i < 112 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 104) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked112_120 : ∀ i, 112 ≤ i → i < 120 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 112) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked120_128 : ∀ i, 120 ≤ i → i < 128 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 120) (count := 8) rfl

private theorem checked112_128 : ∀ i, 112 ≤ i → i < 128 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked112_120 checked120_128

private theorem checked104_128 : ∀ i, 104 ≤ i → i < 128 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked104_112 checked112_128

set_option maxHeartbeats 1000000 in
private theorem checked128_136 : ∀ i, 128 ≤ i → i < 136 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 128) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked136_144 : ∀ i, 136 ≤ i → i < 144 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 136) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked144_152 : ∀ i, 144 ≤ i → i < 152 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 144) (count := 8) rfl

private theorem checked136_152 : ∀ i, 136 ≤ i → i < 152 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked136_144 checked144_152

private theorem checked128_152 : ∀ i, 128 ≤ i → i < 152 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked128_136 checked136_152

private theorem checked104_152 : ∀ i, 104 ≤ i → i < 152 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked104_128 checked128_152

set_option maxHeartbeats 1000000 in
private theorem checked152_160 : ∀ i, 152 ≤ i → i < 160 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 152) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked160_168 : ∀ i, 160 ≤ i → i < 168 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 160) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked168_176 : ∀ i, 168 ≤ i → i < 176 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 168) (count := 8) rfl

private theorem checked160_176 : ∀ i, 160 ≤ i → i < 176 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked160_168 checked168_176

private theorem checked152_176 : ∀ i, 152 ≤ i → i < 176 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked152_160 checked160_176

set_option maxHeartbeats 1000000 in
private theorem checked176_184 : ∀ i, 176 ≤ i → i < 184 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 176) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked184_192 : ∀ i, 184 ≤ i → i < 192 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 184) (count := 8) rfl

private theorem checked176_192 : ∀ i, 176 ≤ i → i < 192 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked176_184 checked184_192

set_option maxHeartbeats 1000000 in
private theorem checked192_200 : ∀ i, 192 ≤ i → i < 200 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 192) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked200_207 : ∀ i, 200 ≤ i → i < 207 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  checkBlock_sound (start := 200) (count := 7) rfl

private theorem checked192_207 : ∀ i, 192 ≤ i → i < 207 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked192_200 checked200_207

private theorem checked176_207 : ∀ i, 176 ≤ i → i < 207 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked176_192 checked192_207

private theorem checked152_207 : ∀ i, 152 ≤ i → i < 207 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked152_176 checked176_207

private theorem checked104_207 : ∀ i, 104 ≤ i → i < 207 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked104_152 checked152_207

theorem checked0_207 : ∀ i, 0 ≤ i → i < 207 → (fun i => checkPatternAt Target50.edges 9 (Target50.table.read 9 i)) i = true :=
  replay_split checked0_104 checked104_207

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Patterns90000
