/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns95120
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns95120

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked5120_5128 : ∀ i, 5120 ≤ i → i < 5128 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5120) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5128_5136 : ∀ i, 5128 ≤ i → i < 5136 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5128) (count := 8) rfl

private theorem checked5120_5136 : ∀ i, 5120 ≤ i → i < 5136 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5120_5128 checked5128_5136

set_option maxHeartbeats 1000000 in
private theorem checked5136_5144 : ∀ i, 5136 ≤ i → i < 5144 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5136) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5144_5152 : ∀ i, 5144 ≤ i → i < 5152 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5144) (count := 8) rfl

private theorem checked5136_5152 : ∀ i, 5136 ≤ i → i < 5152 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5136_5144 checked5144_5152

private theorem checked5120_5152 : ∀ i, 5120 ≤ i → i < 5152 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5120_5136 checked5136_5152

set_option maxHeartbeats 1000000 in
private theorem checked5152_5160 : ∀ i, 5152 ≤ i → i < 5160 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5152) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5160_5168 : ∀ i, 5160 ≤ i → i < 5168 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5160) (count := 8) rfl

private theorem checked5152_5168 : ∀ i, 5152 ≤ i → i < 5168 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5152_5160 checked5160_5168

set_option maxHeartbeats 1000000 in
private theorem checked5168_5176 : ∀ i, 5168 ≤ i → i < 5176 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5168) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5176_5184 : ∀ i, 5176 ≤ i → i < 5184 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5176) (count := 8) rfl

private theorem checked5168_5184 : ∀ i, 5168 ≤ i → i < 5184 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5168_5176 checked5176_5184

private theorem checked5152_5184 : ∀ i, 5152 ≤ i → i < 5184 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5152_5168 checked5168_5184

private theorem checked5120_5184 : ∀ i, 5120 ≤ i → i < 5184 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5120_5152 checked5152_5184

set_option maxHeartbeats 1000000 in
private theorem checked5184_5192 : ∀ i, 5184 ≤ i → i < 5192 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5184) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5192_5200 : ∀ i, 5192 ≤ i → i < 5200 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5192) (count := 8) rfl

private theorem checked5184_5200 : ∀ i, 5184 ≤ i → i < 5200 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5184_5192 checked5192_5200

set_option maxHeartbeats 1000000 in
private theorem checked5200_5208 : ∀ i, 5200 ≤ i → i < 5208 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5200) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5208_5216 : ∀ i, 5208 ≤ i → i < 5216 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5208) (count := 8) rfl

private theorem checked5200_5216 : ∀ i, 5200 ≤ i → i < 5216 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5200_5208 checked5208_5216

private theorem checked5184_5216 : ∀ i, 5184 ≤ i → i < 5216 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5184_5200 checked5200_5216

set_option maxHeartbeats 1000000 in
private theorem checked5216_5224 : ∀ i, 5216 ≤ i → i < 5224 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5216) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5224_5232 : ∀ i, 5224 ≤ i → i < 5232 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5224) (count := 8) rfl

private theorem checked5216_5232 : ∀ i, 5216 ≤ i → i < 5232 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5216_5224 checked5224_5232

set_option maxHeartbeats 1000000 in
private theorem checked5232_5240 : ∀ i, 5232 ≤ i → i < 5240 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5232) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5240_5248 : ∀ i, 5240 ≤ i → i < 5248 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5240) (count := 8) rfl

private theorem checked5232_5248 : ∀ i, 5232 ≤ i → i < 5248 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5232_5240 checked5240_5248

private theorem checked5216_5248 : ∀ i, 5216 ≤ i → i < 5248 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5216_5232 checked5232_5248

private theorem checked5184_5248 : ∀ i, 5184 ≤ i → i < 5248 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5184_5216 checked5216_5248

private theorem checked5120_5248 : ∀ i, 5120 ≤ i → i < 5248 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5120_5184 checked5184_5248

set_option maxHeartbeats 1000000 in
private theorem checked5248_5256 : ∀ i, 5248 ≤ i → i < 5256 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5248) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5256_5264 : ∀ i, 5256 ≤ i → i < 5264 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5256) (count := 8) rfl

private theorem checked5248_5264 : ∀ i, 5248 ≤ i → i < 5264 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5248_5256 checked5256_5264

set_option maxHeartbeats 1000000 in
private theorem checked5264_5272 : ∀ i, 5264 ≤ i → i < 5272 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5264) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5272_5280 : ∀ i, 5272 ≤ i → i < 5280 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5272) (count := 8) rfl

private theorem checked5264_5280 : ∀ i, 5264 ≤ i → i < 5280 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5264_5272 checked5272_5280

private theorem checked5248_5280 : ∀ i, 5248 ≤ i → i < 5280 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5248_5264 checked5264_5280

set_option maxHeartbeats 1000000 in
private theorem checked5280_5288 : ∀ i, 5280 ≤ i → i < 5288 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5280) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5288_5296 : ∀ i, 5288 ≤ i → i < 5296 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5288) (count := 8) rfl

private theorem checked5280_5296 : ∀ i, 5280 ≤ i → i < 5296 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5280_5288 checked5288_5296

set_option maxHeartbeats 1000000 in
private theorem checked5296_5304 : ∀ i, 5296 ≤ i → i < 5304 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5296) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5304_5312 : ∀ i, 5304 ≤ i → i < 5312 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5304) (count := 8) rfl

private theorem checked5296_5312 : ∀ i, 5296 ≤ i → i < 5312 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5296_5304 checked5304_5312

private theorem checked5280_5312 : ∀ i, 5280 ≤ i → i < 5312 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5280_5296 checked5296_5312

private theorem checked5248_5312 : ∀ i, 5248 ≤ i → i < 5312 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5248_5280 checked5280_5312

set_option maxHeartbeats 1000000 in
private theorem checked5312_5320 : ∀ i, 5312 ≤ i → i < 5320 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5312) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5320_5328 : ∀ i, 5320 ≤ i → i < 5328 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5320) (count := 8) rfl

private theorem checked5312_5328 : ∀ i, 5312 ≤ i → i < 5328 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5312_5320 checked5320_5328

set_option maxHeartbeats 1000000 in
private theorem checked5328_5336 : ∀ i, 5328 ≤ i → i < 5336 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5328) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5336_5344 : ∀ i, 5336 ≤ i → i < 5344 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5336) (count := 8) rfl

private theorem checked5328_5344 : ∀ i, 5328 ≤ i → i < 5344 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5328_5336 checked5336_5344

private theorem checked5312_5344 : ∀ i, 5312 ≤ i → i < 5344 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5312_5328 checked5328_5344

set_option maxHeartbeats 1000000 in
private theorem checked5344_5352 : ∀ i, 5344 ≤ i → i < 5352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5344) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5352_5360 : ∀ i, 5352 ≤ i → i < 5360 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5352) (count := 8) rfl

private theorem checked5344_5360 : ∀ i, 5344 ≤ i → i < 5360 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5344_5352 checked5352_5360

set_option maxHeartbeats 1000000 in
private theorem checked5360_5368 : ∀ i, 5360 ≤ i → i < 5368 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5360) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5368_5376 : ∀ i, 5368 ≤ i → i < 5376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5368) (count := 8) rfl

private theorem checked5360_5376 : ∀ i, 5360 ≤ i → i < 5376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5360_5368 checked5368_5376

private theorem checked5344_5376 : ∀ i, 5344 ≤ i → i < 5376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5344_5360 checked5360_5376

private theorem checked5312_5376 : ∀ i, 5312 ≤ i → i < 5376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5312_5344 checked5344_5376

private theorem checked5248_5376 : ∀ i, 5248 ≤ i → i < 5376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5248_5312 checked5312_5376

theorem checked5120_5376 : ∀ i, 5120 ≤ i → i < 5376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5120_5248 checked5248_5376

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns95120
