/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns94096
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns94096

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked4096_4104 : ∀ i, 4096 ≤ i → i < 4104 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4096) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4104_4112 : ∀ i, 4104 ≤ i → i < 4112 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4104) (count := 8) rfl

private theorem checked4096_4112 : ∀ i, 4096 ≤ i → i < 4112 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4096_4104 checked4104_4112

set_option maxHeartbeats 1000000 in
private theorem checked4112_4120 : ∀ i, 4112 ≤ i → i < 4120 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4112) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4120_4128 : ∀ i, 4120 ≤ i → i < 4128 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4120) (count := 8) rfl

private theorem checked4112_4128 : ∀ i, 4112 ≤ i → i < 4128 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4112_4120 checked4120_4128

private theorem checked4096_4128 : ∀ i, 4096 ≤ i → i < 4128 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4096_4112 checked4112_4128

set_option maxHeartbeats 1000000 in
private theorem checked4128_4136 : ∀ i, 4128 ≤ i → i < 4136 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4128) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4136_4144 : ∀ i, 4136 ≤ i → i < 4144 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4136) (count := 8) rfl

private theorem checked4128_4144 : ∀ i, 4128 ≤ i → i < 4144 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4128_4136 checked4136_4144

set_option maxHeartbeats 1000000 in
private theorem checked4144_4152 : ∀ i, 4144 ≤ i → i < 4152 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4144) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4152_4160 : ∀ i, 4152 ≤ i → i < 4160 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4152) (count := 8) rfl

private theorem checked4144_4160 : ∀ i, 4144 ≤ i → i < 4160 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4144_4152 checked4152_4160

private theorem checked4128_4160 : ∀ i, 4128 ≤ i → i < 4160 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4128_4144 checked4144_4160

private theorem checked4096_4160 : ∀ i, 4096 ≤ i → i < 4160 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4096_4128 checked4128_4160

set_option maxHeartbeats 1000000 in
private theorem checked4160_4168 : ∀ i, 4160 ≤ i → i < 4168 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4160) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4168_4176 : ∀ i, 4168 ≤ i → i < 4176 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4168) (count := 8) rfl

private theorem checked4160_4176 : ∀ i, 4160 ≤ i → i < 4176 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4160_4168 checked4168_4176

set_option maxHeartbeats 1000000 in
private theorem checked4176_4184 : ∀ i, 4176 ≤ i → i < 4184 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4176) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4184_4192 : ∀ i, 4184 ≤ i → i < 4192 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4184) (count := 8) rfl

private theorem checked4176_4192 : ∀ i, 4176 ≤ i → i < 4192 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4176_4184 checked4184_4192

private theorem checked4160_4192 : ∀ i, 4160 ≤ i → i < 4192 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4160_4176 checked4176_4192

set_option maxHeartbeats 1000000 in
private theorem checked4192_4200 : ∀ i, 4192 ≤ i → i < 4200 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4192) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4200_4208 : ∀ i, 4200 ≤ i → i < 4208 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4200) (count := 8) rfl

private theorem checked4192_4208 : ∀ i, 4192 ≤ i → i < 4208 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4192_4200 checked4200_4208

set_option maxHeartbeats 1000000 in
private theorem checked4208_4216 : ∀ i, 4208 ≤ i → i < 4216 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4208) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4216_4224 : ∀ i, 4216 ≤ i → i < 4224 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4216) (count := 8) rfl

private theorem checked4208_4224 : ∀ i, 4208 ≤ i → i < 4224 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4208_4216 checked4216_4224

private theorem checked4192_4224 : ∀ i, 4192 ≤ i → i < 4224 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4192_4208 checked4208_4224

private theorem checked4160_4224 : ∀ i, 4160 ≤ i → i < 4224 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4160_4192 checked4192_4224

private theorem checked4096_4224 : ∀ i, 4096 ≤ i → i < 4224 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4096_4160 checked4160_4224

set_option maxHeartbeats 1000000 in
private theorem checked4224_4232 : ∀ i, 4224 ≤ i → i < 4232 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4224) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4232_4240 : ∀ i, 4232 ≤ i → i < 4240 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4232) (count := 8) rfl

private theorem checked4224_4240 : ∀ i, 4224 ≤ i → i < 4240 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4224_4232 checked4232_4240

set_option maxHeartbeats 1000000 in
private theorem checked4240_4248 : ∀ i, 4240 ≤ i → i < 4248 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4240) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4248_4256 : ∀ i, 4248 ≤ i → i < 4256 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4248) (count := 8) rfl

private theorem checked4240_4256 : ∀ i, 4240 ≤ i → i < 4256 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4240_4248 checked4248_4256

private theorem checked4224_4256 : ∀ i, 4224 ≤ i → i < 4256 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4224_4240 checked4240_4256

set_option maxHeartbeats 1000000 in
private theorem checked4256_4264 : ∀ i, 4256 ≤ i → i < 4264 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4256) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4264_4272 : ∀ i, 4264 ≤ i → i < 4272 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4264) (count := 8) rfl

private theorem checked4256_4272 : ∀ i, 4256 ≤ i → i < 4272 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4256_4264 checked4264_4272

set_option maxHeartbeats 1000000 in
private theorem checked4272_4280 : ∀ i, 4272 ≤ i → i < 4280 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4272) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4280_4288 : ∀ i, 4280 ≤ i → i < 4288 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4280) (count := 8) rfl

private theorem checked4272_4288 : ∀ i, 4272 ≤ i → i < 4288 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4272_4280 checked4280_4288

private theorem checked4256_4288 : ∀ i, 4256 ≤ i → i < 4288 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4256_4272 checked4272_4288

private theorem checked4224_4288 : ∀ i, 4224 ≤ i → i < 4288 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4224_4256 checked4256_4288

set_option maxHeartbeats 1000000 in
private theorem checked4288_4296 : ∀ i, 4288 ≤ i → i < 4296 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4288) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4296_4304 : ∀ i, 4296 ≤ i → i < 4304 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4296) (count := 8) rfl

private theorem checked4288_4304 : ∀ i, 4288 ≤ i → i < 4304 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4288_4296 checked4296_4304

set_option maxHeartbeats 1000000 in
private theorem checked4304_4312 : ∀ i, 4304 ≤ i → i < 4312 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4304) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4312_4320 : ∀ i, 4312 ≤ i → i < 4320 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4312) (count := 8) rfl

private theorem checked4304_4320 : ∀ i, 4304 ≤ i → i < 4320 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4304_4312 checked4312_4320

private theorem checked4288_4320 : ∀ i, 4288 ≤ i → i < 4320 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4288_4304 checked4304_4320

set_option maxHeartbeats 1000000 in
private theorem checked4320_4328 : ∀ i, 4320 ≤ i → i < 4328 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4320) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4328_4336 : ∀ i, 4328 ≤ i → i < 4336 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4328) (count := 8) rfl

private theorem checked4320_4336 : ∀ i, 4320 ≤ i → i < 4336 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4320_4328 checked4328_4336

set_option maxHeartbeats 1000000 in
private theorem checked4336_4344 : ∀ i, 4336 ≤ i → i < 4344 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4336) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4344_4352 : ∀ i, 4344 ≤ i → i < 4352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4344) (count := 8) rfl

private theorem checked4336_4352 : ∀ i, 4336 ≤ i → i < 4352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4336_4344 checked4344_4352

private theorem checked4320_4352 : ∀ i, 4320 ≤ i → i < 4352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4320_4336 checked4336_4352

private theorem checked4288_4352 : ∀ i, 4288 ≤ i → i < 4352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4288_4320 checked4320_4352

private theorem checked4224_4352 : ∀ i, 4224 ≤ i → i < 4352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4224_4288 checked4288_4352

theorem checked4096_4352 : ∀ i, 4096 ≤ i → i < 4352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4096_4224 checked4224_4352

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns94096
