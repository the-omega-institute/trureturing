/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns11From04096
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-11 chain patterns at indices 4096 through 6143. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns11From04096

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part04096

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked4096_4104 : ∀ i, 4096 ≤ i → i < 4104 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4104_4112 : ∀ i, 4104 ≤ i → i < 4112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4104) (count := 8) rfl

private theorem checked4096_4112 : ∀ i, 4096 ≤ i → i < 4112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4096_4104 checked4104_4112

set_option maxHeartbeats 2000000 in
private theorem checked4112_4120 : ∀ i, 4112 ≤ i → i < 4120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4120_4128 : ∀ i, 4120 ≤ i → i < 4128 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4120) (count := 8) rfl

private theorem checked4112_4128 : ∀ i, 4112 ≤ i → i < 4128 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4112_4120 checked4120_4128

private theorem checked4096_4128 : ∀ i, 4096 ≤ i → i < 4128 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4096_4112 checked4112_4128

set_option maxHeartbeats 2000000 in
private theorem checked4128_4136 : ∀ i, 4128 ≤ i → i < 4136 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4136_4144 : ∀ i, 4136 ≤ i → i < 4144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4136) (count := 8) rfl

private theorem checked4128_4144 : ∀ i, 4128 ≤ i → i < 4144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4128_4136 checked4136_4144

set_option maxHeartbeats 2000000 in
private theorem checked4144_4152 : ∀ i, 4144 ≤ i → i < 4152 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4152_4160 : ∀ i, 4152 ≤ i → i < 4160 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4152) (count := 8) rfl

private theorem checked4144_4160 : ∀ i, 4144 ≤ i → i < 4160 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4144_4152 checked4152_4160

private theorem checked4128_4160 : ∀ i, 4128 ≤ i → i < 4160 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4128_4144 checked4144_4160

private theorem checked4096_4160 : ∀ i, 4096 ≤ i → i < 4160 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4096_4128 checked4128_4160

set_option maxHeartbeats 2000000 in
private theorem checked4160_4168 : ∀ i, 4160 ≤ i → i < 4168 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4168_4176 : ∀ i, 4168 ≤ i → i < 4176 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4168) (count := 8) rfl

private theorem checked4160_4176 : ∀ i, 4160 ≤ i → i < 4176 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4160_4168 checked4168_4176

set_option maxHeartbeats 2000000 in
private theorem checked4176_4184 : ∀ i, 4176 ≤ i → i < 4184 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4184_4192 : ∀ i, 4184 ≤ i → i < 4192 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4184) (count := 8) rfl

private theorem checked4176_4192 : ∀ i, 4176 ≤ i → i < 4192 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4176_4184 checked4184_4192

private theorem checked4160_4192 : ∀ i, 4160 ≤ i → i < 4192 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4160_4176 checked4176_4192

set_option maxHeartbeats 2000000 in
private theorem checked4192_4200 : ∀ i, 4192 ≤ i → i < 4200 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4200_4208 : ∀ i, 4200 ≤ i → i < 4208 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4200) (count := 8) rfl

private theorem checked4192_4208 : ∀ i, 4192 ≤ i → i < 4208 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4192_4200 checked4200_4208

set_option maxHeartbeats 2000000 in
private theorem checked4208_4216 : ∀ i, 4208 ≤ i → i < 4216 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4216_4224 : ∀ i, 4216 ≤ i → i < 4224 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4216) (count := 8) rfl

private theorem checked4208_4224 : ∀ i, 4208 ≤ i → i < 4224 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4208_4216 checked4216_4224

private theorem checked4192_4224 : ∀ i, 4192 ≤ i → i < 4224 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4192_4208 checked4208_4224

private theorem checked4160_4224 : ∀ i, 4160 ≤ i → i < 4224 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4160_4192 checked4192_4224

private theorem checked4096_4224 : ∀ i, 4096 ≤ i → i < 4224 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4096_4160 checked4160_4224

set_option maxHeartbeats 2000000 in
private theorem checked4224_4232 : ∀ i, 4224 ≤ i → i < 4232 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4232_4240 : ∀ i, 4232 ≤ i → i < 4240 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4232) (count := 8) rfl

private theorem checked4224_4240 : ∀ i, 4224 ≤ i → i < 4240 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4224_4232 checked4232_4240

set_option maxHeartbeats 2000000 in
private theorem checked4240_4248 : ∀ i, 4240 ≤ i → i < 4248 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4248_4256 : ∀ i, 4248 ≤ i → i < 4256 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4248) (count := 8) rfl

private theorem checked4240_4256 : ∀ i, 4240 ≤ i → i < 4256 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4240_4248 checked4248_4256

private theorem checked4224_4256 : ∀ i, 4224 ≤ i → i < 4256 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4224_4240 checked4240_4256

set_option maxHeartbeats 2000000 in
private theorem checked4256_4264 : ∀ i, 4256 ≤ i → i < 4264 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4264_4272 : ∀ i, 4264 ≤ i → i < 4272 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4264) (count := 8) rfl

private theorem checked4256_4272 : ∀ i, 4256 ≤ i → i < 4272 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4256_4264 checked4264_4272

set_option maxHeartbeats 2000000 in
private theorem checked4272_4280 : ∀ i, 4272 ≤ i → i < 4280 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4280_4288 : ∀ i, 4280 ≤ i → i < 4288 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4280) (count := 8) rfl

private theorem checked4272_4288 : ∀ i, 4272 ≤ i → i < 4288 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4272_4280 checked4280_4288

private theorem checked4256_4288 : ∀ i, 4256 ≤ i → i < 4288 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4256_4272 checked4272_4288

private theorem checked4224_4288 : ∀ i, 4224 ≤ i → i < 4288 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4224_4256 checked4256_4288

set_option maxHeartbeats 2000000 in
private theorem checked4288_4296 : ∀ i, 4288 ≤ i → i < 4296 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4296_4304 : ∀ i, 4296 ≤ i → i < 4304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4296) (count := 8) rfl

private theorem checked4288_4304 : ∀ i, 4288 ≤ i → i < 4304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4288_4296 checked4296_4304

set_option maxHeartbeats 2000000 in
private theorem checked4304_4312 : ∀ i, 4304 ≤ i → i < 4312 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4312_4320 : ∀ i, 4312 ≤ i → i < 4320 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4312) (count := 8) rfl

private theorem checked4304_4320 : ∀ i, 4304 ≤ i → i < 4320 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4304_4312 checked4312_4320

private theorem checked4288_4320 : ∀ i, 4288 ≤ i → i < 4320 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4288_4304 checked4304_4320

set_option maxHeartbeats 2000000 in
private theorem checked4320_4328 : ∀ i, 4320 ≤ i → i < 4328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4328_4336 : ∀ i, 4328 ≤ i → i < 4336 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4328) (count := 8) rfl

private theorem checked4320_4336 : ∀ i, 4320 ≤ i → i < 4336 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4320_4328 checked4328_4336

set_option maxHeartbeats 2000000 in
private theorem checked4336_4344 : ∀ i, 4336 ≤ i → i < 4344 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4344_4352 : ∀ i, 4344 ≤ i → i < 4352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4344) (count := 8) rfl

private theorem checked4336_4352 : ∀ i, 4336 ≤ i → i < 4352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4336_4344 checked4344_4352

private theorem checked4320_4352 : ∀ i, 4320 ≤ i → i < 4352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4320_4336 checked4336_4352

private theorem checked4288_4352 : ∀ i, 4288 ≤ i → i < 4352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4288_4320 checked4320_4352

private theorem checked4224_4352 : ∀ i, 4224 ≤ i → i < 4352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4224_4288 checked4288_4352

private theorem checked4096_4352 : ∀ i, 4096 ≤ i → i < 4352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4096_4224 checked4224_4352

end Part04096

namespace Part04352

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked4352_4360 : ∀ i, 4352 ≤ i → i < 4360 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4360_4368 : ∀ i, 4360 ≤ i → i < 4368 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4360) (count := 8) rfl

private theorem checked4352_4368 : ∀ i, 4352 ≤ i → i < 4368 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4352_4360 checked4360_4368

set_option maxHeartbeats 2000000 in
private theorem checked4368_4376 : ∀ i, 4368 ≤ i → i < 4376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4376_4384 : ∀ i, 4376 ≤ i → i < 4384 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4376) (count := 8) rfl

private theorem checked4368_4384 : ∀ i, 4368 ≤ i → i < 4384 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4368_4376 checked4376_4384

private theorem checked4352_4384 : ∀ i, 4352 ≤ i → i < 4384 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4352_4368 checked4368_4384

set_option maxHeartbeats 2000000 in
private theorem checked4384_4392 : ∀ i, 4384 ≤ i → i < 4392 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4392_4400 : ∀ i, 4392 ≤ i → i < 4400 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4392) (count := 8) rfl

private theorem checked4384_4400 : ∀ i, 4384 ≤ i → i < 4400 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4384_4392 checked4392_4400

set_option maxHeartbeats 2000000 in
private theorem checked4400_4408 : ∀ i, 4400 ≤ i → i < 4408 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4408_4416 : ∀ i, 4408 ≤ i → i < 4416 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4408) (count := 8) rfl

private theorem checked4400_4416 : ∀ i, 4400 ≤ i → i < 4416 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4400_4408 checked4408_4416

private theorem checked4384_4416 : ∀ i, 4384 ≤ i → i < 4416 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4384_4400 checked4400_4416

private theorem checked4352_4416 : ∀ i, 4352 ≤ i → i < 4416 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4352_4384 checked4384_4416

set_option maxHeartbeats 2000000 in
private theorem checked4416_4424 : ∀ i, 4416 ≤ i → i < 4424 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4424_4432 : ∀ i, 4424 ≤ i → i < 4432 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4424) (count := 8) rfl

private theorem checked4416_4432 : ∀ i, 4416 ≤ i → i < 4432 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4416_4424 checked4424_4432

set_option maxHeartbeats 2000000 in
private theorem checked4432_4440 : ∀ i, 4432 ≤ i → i < 4440 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4440_4448 : ∀ i, 4440 ≤ i → i < 4448 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4440) (count := 8) rfl

private theorem checked4432_4448 : ∀ i, 4432 ≤ i → i < 4448 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4432_4440 checked4440_4448

private theorem checked4416_4448 : ∀ i, 4416 ≤ i → i < 4448 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4416_4432 checked4432_4448

set_option maxHeartbeats 2000000 in
private theorem checked4448_4456 : ∀ i, 4448 ≤ i → i < 4456 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4456_4464 : ∀ i, 4456 ≤ i → i < 4464 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4456) (count := 8) rfl

private theorem checked4448_4464 : ∀ i, 4448 ≤ i → i < 4464 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4448_4456 checked4456_4464

set_option maxHeartbeats 2000000 in
private theorem checked4464_4472 : ∀ i, 4464 ≤ i → i < 4472 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4472_4480 : ∀ i, 4472 ≤ i → i < 4480 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4472) (count := 8) rfl

private theorem checked4464_4480 : ∀ i, 4464 ≤ i → i < 4480 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4464_4472 checked4472_4480

private theorem checked4448_4480 : ∀ i, 4448 ≤ i → i < 4480 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4448_4464 checked4464_4480

private theorem checked4416_4480 : ∀ i, 4416 ≤ i → i < 4480 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4416_4448 checked4448_4480

private theorem checked4352_4480 : ∀ i, 4352 ≤ i → i < 4480 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4352_4416 checked4416_4480

set_option maxHeartbeats 2000000 in
private theorem checked4480_4488 : ∀ i, 4480 ≤ i → i < 4488 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4488_4496 : ∀ i, 4488 ≤ i → i < 4496 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4488) (count := 8) rfl

private theorem checked4480_4496 : ∀ i, 4480 ≤ i → i < 4496 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4480_4488 checked4488_4496

set_option maxHeartbeats 2000000 in
private theorem checked4496_4504 : ∀ i, 4496 ≤ i → i < 4504 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4504_4512 : ∀ i, 4504 ≤ i → i < 4512 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4504) (count := 8) rfl

private theorem checked4496_4512 : ∀ i, 4496 ≤ i → i < 4512 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4496_4504 checked4504_4512

private theorem checked4480_4512 : ∀ i, 4480 ≤ i → i < 4512 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4480_4496 checked4496_4512

set_option maxHeartbeats 2000000 in
private theorem checked4512_4520 : ∀ i, 4512 ≤ i → i < 4520 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4520_4528 : ∀ i, 4520 ≤ i → i < 4528 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4520) (count := 8) rfl

private theorem checked4512_4528 : ∀ i, 4512 ≤ i → i < 4528 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4512_4520 checked4520_4528

set_option maxHeartbeats 2000000 in
private theorem checked4528_4536 : ∀ i, 4528 ≤ i → i < 4536 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4536_4544 : ∀ i, 4536 ≤ i → i < 4544 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4536) (count := 8) rfl

private theorem checked4528_4544 : ∀ i, 4528 ≤ i → i < 4544 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4528_4536 checked4536_4544

private theorem checked4512_4544 : ∀ i, 4512 ≤ i → i < 4544 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4512_4528 checked4528_4544

private theorem checked4480_4544 : ∀ i, 4480 ≤ i → i < 4544 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4480_4512 checked4512_4544

set_option maxHeartbeats 2000000 in
private theorem checked4544_4552 : ∀ i, 4544 ≤ i → i < 4552 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4552_4560 : ∀ i, 4552 ≤ i → i < 4560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4552) (count := 8) rfl

private theorem checked4544_4560 : ∀ i, 4544 ≤ i → i < 4560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4544_4552 checked4552_4560

set_option maxHeartbeats 2000000 in
private theorem checked4560_4568 : ∀ i, 4560 ≤ i → i < 4568 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4568_4576 : ∀ i, 4568 ≤ i → i < 4576 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4568) (count := 8) rfl

private theorem checked4560_4576 : ∀ i, 4560 ≤ i → i < 4576 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4560_4568 checked4568_4576

private theorem checked4544_4576 : ∀ i, 4544 ≤ i → i < 4576 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4544_4560 checked4560_4576

set_option maxHeartbeats 2000000 in
private theorem checked4576_4584 : ∀ i, 4576 ≤ i → i < 4584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4584_4592 : ∀ i, 4584 ≤ i → i < 4592 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4584) (count := 8) rfl

private theorem checked4576_4592 : ∀ i, 4576 ≤ i → i < 4592 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4576_4584 checked4584_4592

set_option maxHeartbeats 2000000 in
private theorem checked4592_4600 : ∀ i, 4592 ≤ i → i < 4600 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4600_4608 : ∀ i, 4600 ≤ i → i < 4608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4600) (count := 8) rfl

private theorem checked4592_4608 : ∀ i, 4592 ≤ i → i < 4608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4592_4600 checked4600_4608

private theorem checked4576_4608 : ∀ i, 4576 ≤ i → i < 4608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4576_4592 checked4592_4608

private theorem checked4544_4608 : ∀ i, 4544 ≤ i → i < 4608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4544_4576 checked4576_4608

private theorem checked4480_4608 : ∀ i, 4480 ≤ i → i < 4608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4480_4544 checked4544_4608

private theorem checked4352_4608 : ∀ i, 4352 ≤ i → i < 4608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4352_4480 checked4480_4608

end Part04352

namespace Part04608

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked4608_4616 : ∀ i, 4608 ≤ i → i < 4616 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4616_4624 : ∀ i, 4616 ≤ i → i < 4624 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4616) (count := 8) rfl

private theorem checked4608_4624 : ∀ i, 4608 ≤ i → i < 4624 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4608_4616 checked4616_4624

set_option maxHeartbeats 2000000 in
private theorem checked4624_4632 : ∀ i, 4624 ≤ i → i < 4632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4632_4640 : ∀ i, 4632 ≤ i → i < 4640 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4632) (count := 8) rfl

private theorem checked4624_4640 : ∀ i, 4624 ≤ i → i < 4640 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4624_4632 checked4632_4640

private theorem checked4608_4640 : ∀ i, 4608 ≤ i → i < 4640 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4608_4624 checked4624_4640

set_option maxHeartbeats 2000000 in
private theorem checked4640_4648 : ∀ i, 4640 ≤ i → i < 4648 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4648_4656 : ∀ i, 4648 ≤ i → i < 4656 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4648) (count := 8) rfl

private theorem checked4640_4656 : ∀ i, 4640 ≤ i → i < 4656 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4640_4648 checked4648_4656

set_option maxHeartbeats 2000000 in
private theorem checked4656_4664 : ∀ i, 4656 ≤ i → i < 4664 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4664_4672 : ∀ i, 4664 ≤ i → i < 4672 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4664) (count := 8) rfl

private theorem checked4656_4672 : ∀ i, 4656 ≤ i → i < 4672 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4656_4664 checked4664_4672

private theorem checked4640_4672 : ∀ i, 4640 ≤ i → i < 4672 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4640_4656 checked4656_4672

private theorem checked4608_4672 : ∀ i, 4608 ≤ i → i < 4672 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4608_4640 checked4640_4672

set_option maxHeartbeats 2000000 in
private theorem checked4672_4680 : ∀ i, 4672 ≤ i → i < 4680 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4680_4688 : ∀ i, 4680 ≤ i → i < 4688 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4680) (count := 8) rfl

private theorem checked4672_4688 : ∀ i, 4672 ≤ i → i < 4688 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4672_4680 checked4680_4688

set_option maxHeartbeats 2000000 in
private theorem checked4688_4696 : ∀ i, 4688 ≤ i → i < 4696 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4696_4704 : ∀ i, 4696 ≤ i → i < 4704 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4696) (count := 8) rfl

private theorem checked4688_4704 : ∀ i, 4688 ≤ i → i < 4704 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4688_4696 checked4696_4704

private theorem checked4672_4704 : ∀ i, 4672 ≤ i → i < 4704 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4672_4688 checked4688_4704

set_option maxHeartbeats 2000000 in
private theorem checked4704_4712 : ∀ i, 4704 ≤ i → i < 4712 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4712_4720 : ∀ i, 4712 ≤ i → i < 4720 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4712) (count := 8) rfl

private theorem checked4704_4720 : ∀ i, 4704 ≤ i → i < 4720 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4704_4712 checked4712_4720

set_option maxHeartbeats 2000000 in
private theorem checked4720_4728 : ∀ i, 4720 ≤ i → i < 4728 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4728_4736 : ∀ i, 4728 ≤ i → i < 4736 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4728) (count := 8) rfl

private theorem checked4720_4736 : ∀ i, 4720 ≤ i → i < 4736 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4720_4728 checked4728_4736

private theorem checked4704_4736 : ∀ i, 4704 ≤ i → i < 4736 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4704_4720 checked4720_4736

private theorem checked4672_4736 : ∀ i, 4672 ≤ i → i < 4736 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4672_4704 checked4704_4736

private theorem checked4608_4736 : ∀ i, 4608 ≤ i → i < 4736 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4608_4672 checked4672_4736

set_option maxHeartbeats 2000000 in
private theorem checked4736_4744 : ∀ i, 4736 ≤ i → i < 4744 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4744_4752 : ∀ i, 4744 ≤ i → i < 4752 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4744) (count := 8) rfl

private theorem checked4736_4752 : ∀ i, 4736 ≤ i → i < 4752 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4736_4744 checked4744_4752

set_option maxHeartbeats 2000000 in
private theorem checked4752_4760 : ∀ i, 4752 ≤ i → i < 4760 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4760_4768 : ∀ i, 4760 ≤ i → i < 4768 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4760) (count := 8) rfl

private theorem checked4752_4768 : ∀ i, 4752 ≤ i → i < 4768 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4752_4760 checked4760_4768

private theorem checked4736_4768 : ∀ i, 4736 ≤ i → i < 4768 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4736_4752 checked4752_4768

set_option maxHeartbeats 2000000 in
private theorem checked4768_4776 : ∀ i, 4768 ≤ i → i < 4776 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4776_4784 : ∀ i, 4776 ≤ i → i < 4784 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4776) (count := 8) rfl

private theorem checked4768_4784 : ∀ i, 4768 ≤ i → i < 4784 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4768_4776 checked4776_4784

set_option maxHeartbeats 2000000 in
private theorem checked4784_4792 : ∀ i, 4784 ≤ i → i < 4792 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4792_4800 : ∀ i, 4792 ≤ i → i < 4800 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4792) (count := 8) rfl

private theorem checked4784_4800 : ∀ i, 4784 ≤ i → i < 4800 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4784_4792 checked4792_4800

private theorem checked4768_4800 : ∀ i, 4768 ≤ i → i < 4800 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4768_4784 checked4784_4800

private theorem checked4736_4800 : ∀ i, 4736 ≤ i → i < 4800 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4736_4768 checked4768_4800

set_option maxHeartbeats 2000000 in
private theorem checked4800_4808 : ∀ i, 4800 ≤ i → i < 4808 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4808_4816 : ∀ i, 4808 ≤ i → i < 4816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4808) (count := 8) rfl

private theorem checked4800_4816 : ∀ i, 4800 ≤ i → i < 4816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4800_4808 checked4808_4816

set_option maxHeartbeats 2000000 in
private theorem checked4816_4824 : ∀ i, 4816 ≤ i → i < 4824 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4824_4832 : ∀ i, 4824 ≤ i → i < 4832 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4824) (count := 8) rfl

private theorem checked4816_4832 : ∀ i, 4816 ≤ i → i < 4832 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4816_4824 checked4824_4832

private theorem checked4800_4832 : ∀ i, 4800 ≤ i → i < 4832 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4800_4816 checked4816_4832

set_option maxHeartbeats 2000000 in
private theorem checked4832_4840 : ∀ i, 4832 ≤ i → i < 4840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4840_4848 : ∀ i, 4840 ≤ i → i < 4848 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4840) (count := 8) rfl

private theorem checked4832_4848 : ∀ i, 4832 ≤ i → i < 4848 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4832_4840 checked4840_4848

set_option maxHeartbeats 2000000 in
private theorem checked4848_4856 : ∀ i, 4848 ≤ i → i < 4856 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4856_4864 : ∀ i, 4856 ≤ i → i < 4864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4856) (count := 8) rfl

private theorem checked4848_4864 : ∀ i, 4848 ≤ i → i < 4864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4848_4856 checked4856_4864

private theorem checked4832_4864 : ∀ i, 4832 ≤ i → i < 4864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4832_4848 checked4848_4864

private theorem checked4800_4864 : ∀ i, 4800 ≤ i → i < 4864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4800_4832 checked4832_4864

private theorem checked4736_4864 : ∀ i, 4736 ≤ i → i < 4864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4736_4800 checked4800_4864

private theorem checked4608_4864 : ∀ i, 4608 ≤ i → i < 4864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4608_4736 checked4736_4864

end Part04608

namespace Part04864

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked4864_4872 : ∀ i, 4864 ≤ i → i < 4872 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4872_4880 : ∀ i, 4872 ≤ i → i < 4880 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4872) (count := 8) rfl

private theorem checked4864_4880 : ∀ i, 4864 ≤ i → i < 4880 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4864_4872 checked4872_4880

set_option maxHeartbeats 2000000 in
private theorem checked4880_4888 : ∀ i, 4880 ≤ i → i < 4888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4888_4896 : ∀ i, 4888 ≤ i → i < 4896 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4888) (count := 8) rfl

private theorem checked4880_4896 : ∀ i, 4880 ≤ i → i < 4896 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4880_4888 checked4888_4896

private theorem checked4864_4896 : ∀ i, 4864 ≤ i → i < 4896 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4864_4880 checked4880_4896

set_option maxHeartbeats 2000000 in
private theorem checked4896_4904 : ∀ i, 4896 ≤ i → i < 4904 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4904_4912 : ∀ i, 4904 ≤ i → i < 4912 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4904) (count := 8) rfl

private theorem checked4896_4912 : ∀ i, 4896 ≤ i → i < 4912 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4896_4904 checked4904_4912

set_option maxHeartbeats 2000000 in
private theorem checked4912_4920 : ∀ i, 4912 ≤ i → i < 4920 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4920_4928 : ∀ i, 4920 ≤ i → i < 4928 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4920) (count := 8) rfl

private theorem checked4912_4928 : ∀ i, 4912 ≤ i → i < 4928 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4912_4920 checked4920_4928

private theorem checked4896_4928 : ∀ i, 4896 ≤ i → i < 4928 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4896_4912 checked4912_4928

private theorem checked4864_4928 : ∀ i, 4864 ≤ i → i < 4928 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4864_4896 checked4896_4928

set_option maxHeartbeats 2000000 in
private theorem checked4928_4936 : ∀ i, 4928 ≤ i → i < 4936 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4936_4944 : ∀ i, 4936 ≤ i → i < 4944 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4936) (count := 8) rfl

private theorem checked4928_4944 : ∀ i, 4928 ≤ i → i < 4944 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4928_4936 checked4936_4944

set_option maxHeartbeats 2000000 in
private theorem checked4944_4952 : ∀ i, 4944 ≤ i → i < 4952 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4952_4960 : ∀ i, 4952 ≤ i → i < 4960 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4952) (count := 8) rfl

private theorem checked4944_4960 : ∀ i, 4944 ≤ i → i < 4960 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4944_4952 checked4952_4960

private theorem checked4928_4960 : ∀ i, 4928 ≤ i → i < 4960 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4928_4944 checked4944_4960

set_option maxHeartbeats 2000000 in
private theorem checked4960_4968 : ∀ i, 4960 ≤ i → i < 4968 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4968_4976 : ∀ i, 4968 ≤ i → i < 4976 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4968) (count := 8) rfl

private theorem checked4960_4976 : ∀ i, 4960 ≤ i → i < 4976 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4960_4968 checked4968_4976

set_option maxHeartbeats 2000000 in
private theorem checked4976_4984 : ∀ i, 4976 ≤ i → i < 4984 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4984_4992 : ∀ i, 4984 ≤ i → i < 4992 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4984) (count := 8) rfl

private theorem checked4976_4992 : ∀ i, 4976 ≤ i → i < 4992 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4976_4984 checked4984_4992

private theorem checked4960_4992 : ∀ i, 4960 ≤ i → i < 4992 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4960_4976 checked4976_4992

private theorem checked4928_4992 : ∀ i, 4928 ≤ i → i < 4992 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4928_4960 checked4960_4992

private theorem checked4864_4992 : ∀ i, 4864 ≤ i → i < 4992 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4864_4928 checked4928_4992

set_option maxHeartbeats 2000000 in
private theorem checked4992_5000 : ∀ i, 4992 ≤ i → i < 5000 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5000_5008 : ∀ i, 5000 ≤ i → i < 5008 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5000) (count := 8) rfl

private theorem checked4992_5008 : ∀ i, 4992 ≤ i → i < 5008 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4992_5000 checked5000_5008

set_option maxHeartbeats 2000000 in
private theorem checked5008_5016 : ∀ i, 5008 ≤ i → i < 5016 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5016_5024 : ∀ i, 5016 ≤ i → i < 5024 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5016) (count := 8) rfl

private theorem checked5008_5024 : ∀ i, 5008 ≤ i → i < 5024 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5008_5016 checked5016_5024

private theorem checked4992_5024 : ∀ i, 4992 ≤ i → i < 5024 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4992_5008 checked5008_5024

set_option maxHeartbeats 2000000 in
private theorem checked5024_5032 : ∀ i, 5024 ≤ i → i < 5032 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5032_5040 : ∀ i, 5032 ≤ i → i < 5040 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5032) (count := 8) rfl

private theorem checked5024_5040 : ∀ i, 5024 ≤ i → i < 5040 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5024_5032 checked5032_5040

set_option maxHeartbeats 2000000 in
private theorem checked5040_5048 : ∀ i, 5040 ≤ i → i < 5048 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5048_5056 : ∀ i, 5048 ≤ i → i < 5056 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5048) (count := 8) rfl

private theorem checked5040_5056 : ∀ i, 5040 ≤ i → i < 5056 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5040_5048 checked5048_5056

private theorem checked5024_5056 : ∀ i, 5024 ≤ i → i < 5056 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5024_5040 checked5040_5056

private theorem checked4992_5056 : ∀ i, 4992 ≤ i → i < 5056 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4992_5024 checked5024_5056

set_option maxHeartbeats 2000000 in
private theorem checked5056_5064 : ∀ i, 5056 ≤ i → i < 5064 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5064_5072 : ∀ i, 5064 ≤ i → i < 5072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5064) (count := 8) rfl

private theorem checked5056_5072 : ∀ i, 5056 ≤ i → i < 5072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5056_5064 checked5064_5072

set_option maxHeartbeats 2000000 in
private theorem checked5072_5080 : ∀ i, 5072 ≤ i → i < 5080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5080_5088 : ∀ i, 5080 ≤ i → i < 5088 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5080) (count := 8) rfl

private theorem checked5072_5088 : ∀ i, 5072 ≤ i → i < 5088 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5072_5080 checked5080_5088

private theorem checked5056_5088 : ∀ i, 5056 ≤ i → i < 5088 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5056_5072 checked5072_5088

set_option maxHeartbeats 2000000 in
private theorem checked5088_5096 : ∀ i, 5088 ≤ i → i < 5096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5096_5104 : ∀ i, 5096 ≤ i → i < 5104 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5096) (count := 8) rfl

private theorem checked5088_5104 : ∀ i, 5088 ≤ i → i < 5104 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5088_5096 checked5096_5104

set_option maxHeartbeats 2000000 in
private theorem checked5104_5112 : ∀ i, 5104 ≤ i → i < 5112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5112_5120 : ∀ i, 5112 ≤ i → i < 5120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5112) (count := 8) rfl

private theorem checked5104_5120 : ∀ i, 5104 ≤ i → i < 5120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5104_5112 checked5112_5120

private theorem checked5088_5120 : ∀ i, 5088 ≤ i → i < 5120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5088_5104 checked5104_5120

private theorem checked5056_5120 : ∀ i, 5056 ≤ i → i < 5120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5056_5088 checked5088_5120

private theorem checked4992_5120 : ∀ i, 4992 ≤ i → i < 5120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4992_5056 checked5056_5120

private theorem checked4864_5120 : ∀ i, 4864 ≤ i → i < 5120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4864_4992 checked4992_5120

end Part04864

namespace Part05120

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5120_5128 : ∀ i, 5120 ≤ i → i < 5128 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5128_5136 : ∀ i, 5128 ≤ i → i < 5136 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5128) (count := 8) rfl

private theorem checked5120_5136 : ∀ i, 5120 ≤ i → i < 5136 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5120_5128 checked5128_5136

set_option maxHeartbeats 2000000 in
private theorem checked5136_5144 : ∀ i, 5136 ≤ i → i < 5144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5144_5152 : ∀ i, 5144 ≤ i → i < 5152 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5144) (count := 8) rfl

private theorem checked5136_5152 : ∀ i, 5136 ≤ i → i < 5152 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5136_5144 checked5144_5152

private theorem checked5120_5152 : ∀ i, 5120 ≤ i → i < 5152 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5120_5136 checked5136_5152

set_option maxHeartbeats 2000000 in
private theorem checked5152_5160 : ∀ i, 5152 ≤ i → i < 5160 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5160_5168 : ∀ i, 5160 ≤ i → i < 5168 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5160) (count := 8) rfl

private theorem checked5152_5168 : ∀ i, 5152 ≤ i → i < 5168 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5152_5160 checked5160_5168

set_option maxHeartbeats 2000000 in
private theorem checked5168_5176 : ∀ i, 5168 ≤ i → i < 5176 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5176_5184 : ∀ i, 5176 ≤ i → i < 5184 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5176) (count := 8) rfl

private theorem checked5168_5184 : ∀ i, 5168 ≤ i → i < 5184 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5168_5176 checked5176_5184

private theorem checked5152_5184 : ∀ i, 5152 ≤ i → i < 5184 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5152_5168 checked5168_5184

private theorem checked5120_5184 : ∀ i, 5120 ≤ i → i < 5184 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5120_5152 checked5152_5184

set_option maxHeartbeats 2000000 in
private theorem checked5184_5192 : ∀ i, 5184 ≤ i → i < 5192 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5192_5200 : ∀ i, 5192 ≤ i → i < 5200 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5192) (count := 8) rfl

private theorem checked5184_5200 : ∀ i, 5184 ≤ i → i < 5200 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5184_5192 checked5192_5200

set_option maxHeartbeats 2000000 in
private theorem checked5200_5208 : ∀ i, 5200 ≤ i → i < 5208 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5208_5216 : ∀ i, 5208 ≤ i → i < 5216 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5208) (count := 8) rfl

private theorem checked5200_5216 : ∀ i, 5200 ≤ i → i < 5216 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5200_5208 checked5208_5216

private theorem checked5184_5216 : ∀ i, 5184 ≤ i → i < 5216 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5184_5200 checked5200_5216

set_option maxHeartbeats 2000000 in
private theorem checked5216_5224 : ∀ i, 5216 ≤ i → i < 5224 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5224_5232 : ∀ i, 5224 ≤ i → i < 5232 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5224) (count := 8) rfl

private theorem checked5216_5232 : ∀ i, 5216 ≤ i → i < 5232 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5216_5224 checked5224_5232

set_option maxHeartbeats 2000000 in
private theorem checked5232_5240 : ∀ i, 5232 ≤ i → i < 5240 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5240_5248 : ∀ i, 5240 ≤ i → i < 5248 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5240) (count := 8) rfl

private theorem checked5232_5248 : ∀ i, 5232 ≤ i → i < 5248 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5232_5240 checked5240_5248

private theorem checked5216_5248 : ∀ i, 5216 ≤ i → i < 5248 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5216_5232 checked5232_5248

private theorem checked5184_5248 : ∀ i, 5184 ≤ i → i < 5248 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5184_5216 checked5216_5248

private theorem checked5120_5248 : ∀ i, 5120 ≤ i → i < 5248 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5120_5184 checked5184_5248

set_option maxHeartbeats 2000000 in
private theorem checked5248_5256 : ∀ i, 5248 ≤ i → i < 5256 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5256_5264 : ∀ i, 5256 ≤ i → i < 5264 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5256) (count := 8) rfl

private theorem checked5248_5264 : ∀ i, 5248 ≤ i → i < 5264 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5248_5256 checked5256_5264

set_option maxHeartbeats 2000000 in
private theorem checked5264_5272 : ∀ i, 5264 ≤ i → i < 5272 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5272_5280 : ∀ i, 5272 ≤ i → i < 5280 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5272) (count := 8) rfl

private theorem checked5264_5280 : ∀ i, 5264 ≤ i → i < 5280 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5264_5272 checked5272_5280

private theorem checked5248_5280 : ∀ i, 5248 ≤ i → i < 5280 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5248_5264 checked5264_5280

set_option maxHeartbeats 2000000 in
private theorem checked5280_5288 : ∀ i, 5280 ≤ i → i < 5288 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5288_5296 : ∀ i, 5288 ≤ i → i < 5296 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5288) (count := 8) rfl

private theorem checked5280_5296 : ∀ i, 5280 ≤ i → i < 5296 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5280_5288 checked5288_5296

set_option maxHeartbeats 2000000 in
private theorem checked5296_5304 : ∀ i, 5296 ≤ i → i < 5304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5304_5312 : ∀ i, 5304 ≤ i → i < 5312 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5304) (count := 8) rfl

private theorem checked5296_5312 : ∀ i, 5296 ≤ i → i < 5312 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5296_5304 checked5304_5312

private theorem checked5280_5312 : ∀ i, 5280 ≤ i → i < 5312 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5280_5296 checked5296_5312

private theorem checked5248_5312 : ∀ i, 5248 ≤ i → i < 5312 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5248_5280 checked5280_5312

set_option maxHeartbeats 2000000 in
private theorem checked5312_5320 : ∀ i, 5312 ≤ i → i < 5320 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5320_5328 : ∀ i, 5320 ≤ i → i < 5328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5320) (count := 8) rfl

private theorem checked5312_5328 : ∀ i, 5312 ≤ i → i < 5328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5312_5320 checked5320_5328

set_option maxHeartbeats 2000000 in
private theorem checked5328_5336 : ∀ i, 5328 ≤ i → i < 5336 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5336_5344 : ∀ i, 5336 ≤ i → i < 5344 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5336) (count := 8) rfl

private theorem checked5328_5344 : ∀ i, 5328 ≤ i → i < 5344 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5328_5336 checked5336_5344

private theorem checked5312_5344 : ∀ i, 5312 ≤ i → i < 5344 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5312_5328 checked5328_5344

set_option maxHeartbeats 2000000 in
private theorem checked5344_5352 : ∀ i, 5344 ≤ i → i < 5352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5352_5360 : ∀ i, 5352 ≤ i → i < 5360 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5352) (count := 8) rfl

private theorem checked5344_5360 : ∀ i, 5344 ≤ i → i < 5360 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5344_5352 checked5352_5360

set_option maxHeartbeats 2000000 in
private theorem checked5360_5368 : ∀ i, 5360 ≤ i → i < 5368 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5368_5376 : ∀ i, 5368 ≤ i → i < 5376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5368) (count := 8) rfl

private theorem checked5360_5376 : ∀ i, 5360 ≤ i → i < 5376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5360_5368 checked5368_5376

private theorem checked5344_5376 : ∀ i, 5344 ≤ i → i < 5376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5344_5360 checked5360_5376

private theorem checked5312_5376 : ∀ i, 5312 ≤ i → i < 5376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5312_5344 checked5344_5376

private theorem checked5248_5376 : ∀ i, 5248 ≤ i → i < 5376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5248_5312 checked5312_5376

private theorem checked5120_5376 : ∀ i, 5120 ≤ i → i < 5376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5120_5248 checked5248_5376

end Part05120

namespace Part05376

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5376_5384 : ∀ i, 5376 ≤ i → i < 5384 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5384_5392 : ∀ i, 5384 ≤ i → i < 5392 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5384) (count := 8) rfl

private theorem checked5376_5392 : ∀ i, 5376 ≤ i → i < 5392 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5376_5384 checked5384_5392

set_option maxHeartbeats 2000000 in
private theorem checked5392_5400 : ∀ i, 5392 ≤ i → i < 5400 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5400_5408 : ∀ i, 5400 ≤ i → i < 5408 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5400) (count := 8) rfl

private theorem checked5392_5408 : ∀ i, 5392 ≤ i → i < 5408 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5392_5400 checked5400_5408

private theorem checked5376_5408 : ∀ i, 5376 ≤ i → i < 5408 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5376_5392 checked5392_5408

set_option maxHeartbeats 2000000 in
private theorem checked5408_5416 : ∀ i, 5408 ≤ i → i < 5416 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5416_5424 : ∀ i, 5416 ≤ i → i < 5424 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5416) (count := 8) rfl

private theorem checked5408_5424 : ∀ i, 5408 ≤ i → i < 5424 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5408_5416 checked5416_5424

set_option maxHeartbeats 2000000 in
private theorem checked5424_5432 : ∀ i, 5424 ≤ i → i < 5432 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5432_5440 : ∀ i, 5432 ≤ i → i < 5440 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5432) (count := 8) rfl

private theorem checked5424_5440 : ∀ i, 5424 ≤ i → i < 5440 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5424_5432 checked5432_5440

private theorem checked5408_5440 : ∀ i, 5408 ≤ i → i < 5440 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5408_5424 checked5424_5440

private theorem checked5376_5440 : ∀ i, 5376 ≤ i → i < 5440 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5376_5408 checked5408_5440

set_option maxHeartbeats 2000000 in
private theorem checked5440_5448 : ∀ i, 5440 ≤ i → i < 5448 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5448_5456 : ∀ i, 5448 ≤ i → i < 5456 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5448) (count := 8) rfl

private theorem checked5440_5456 : ∀ i, 5440 ≤ i → i < 5456 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5440_5448 checked5448_5456

set_option maxHeartbeats 2000000 in
private theorem checked5456_5464 : ∀ i, 5456 ≤ i → i < 5464 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5464_5472 : ∀ i, 5464 ≤ i → i < 5472 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5464) (count := 8) rfl

private theorem checked5456_5472 : ∀ i, 5456 ≤ i → i < 5472 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5456_5464 checked5464_5472

private theorem checked5440_5472 : ∀ i, 5440 ≤ i → i < 5472 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5440_5456 checked5456_5472

set_option maxHeartbeats 2000000 in
private theorem checked5472_5480 : ∀ i, 5472 ≤ i → i < 5480 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5480_5488 : ∀ i, 5480 ≤ i → i < 5488 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5480) (count := 8) rfl

private theorem checked5472_5488 : ∀ i, 5472 ≤ i → i < 5488 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5472_5480 checked5480_5488

set_option maxHeartbeats 2000000 in
private theorem checked5488_5496 : ∀ i, 5488 ≤ i → i < 5496 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5496_5504 : ∀ i, 5496 ≤ i → i < 5504 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5496) (count := 8) rfl

private theorem checked5488_5504 : ∀ i, 5488 ≤ i → i < 5504 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5488_5496 checked5496_5504

private theorem checked5472_5504 : ∀ i, 5472 ≤ i → i < 5504 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5472_5488 checked5488_5504

private theorem checked5440_5504 : ∀ i, 5440 ≤ i → i < 5504 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5440_5472 checked5472_5504

private theorem checked5376_5504 : ∀ i, 5376 ≤ i → i < 5504 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5376_5440 checked5440_5504

set_option maxHeartbeats 2000000 in
private theorem checked5504_5512 : ∀ i, 5504 ≤ i → i < 5512 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5512_5520 : ∀ i, 5512 ≤ i → i < 5520 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5512) (count := 8) rfl

private theorem checked5504_5520 : ∀ i, 5504 ≤ i → i < 5520 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5504_5512 checked5512_5520

set_option maxHeartbeats 2000000 in
private theorem checked5520_5528 : ∀ i, 5520 ≤ i → i < 5528 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5528_5536 : ∀ i, 5528 ≤ i → i < 5536 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5528) (count := 8) rfl

private theorem checked5520_5536 : ∀ i, 5520 ≤ i → i < 5536 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5520_5528 checked5528_5536

private theorem checked5504_5536 : ∀ i, 5504 ≤ i → i < 5536 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5504_5520 checked5520_5536

set_option maxHeartbeats 2000000 in
private theorem checked5536_5544 : ∀ i, 5536 ≤ i → i < 5544 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5544_5552 : ∀ i, 5544 ≤ i → i < 5552 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5544) (count := 8) rfl

private theorem checked5536_5552 : ∀ i, 5536 ≤ i → i < 5552 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5536_5544 checked5544_5552

set_option maxHeartbeats 2000000 in
private theorem checked5552_5560 : ∀ i, 5552 ≤ i → i < 5560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5560_5568 : ∀ i, 5560 ≤ i → i < 5568 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5560) (count := 8) rfl

private theorem checked5552_5568 : ∀ i, 5552 ≤ i → i < 5568 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5552_5560 checked5560_5568

private theorem checked5536_5568 : ∀ i, 5536 ≤ i → i < 5568 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5536_5552 checked5552_5568

private theorem checked5504_5568 : ∀ i, 5504 ≤ i → i < 5568 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5504_5536 checked5536_5568

set_option maxHeartbeats 2000000 in
private theorem checked5568_5576 : ∀ i, 5568 ≤ i → i < 5576 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5576_5584 : ∀ i, 5576 ≤ i → i < 5584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5576) (count := 8) rfl

private theorem checked5568_5584 : ∀ i, 5568 ≤ i → i < 5584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5568_5576 checked5576_5584

set_option maxHeartbeats 2000000 in
private theorem checked5584_5592 : ∀ i, 5584 ≤ i → i < 5592 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5592_5600 : ∀ i, 5592 ≤ i → i < 5600 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5592) (count := 8) rfl

private theorem checked5584_5600 : ∀ i, 5584 ≤ i → i < 5600 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5584_5592 checked5592_5600

private theorem checked5568_5600 : ∀ i, 5568 ≤ i → i < 5600 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5568_5584 checked5584_5600

set_option maxHeartbeats 2000000 in
private theorem checked5600_5608 : ∀ i, 5600 ≤ i → i < 5608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5608_5616 : ∀ i, 5608 ≤ i → i < 5616 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5608) (count := 8) rfl

private theorem checked5600_5616 : ∀ i, 5600 ≤ i → i < 5616 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5600_5608 checked5608_5616

set_option maxHeartbeats 2000000 in
private theorem checked5616_5624 : ∀ i, 5616 ≤ i → i < 5624 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5624_5632 : ∀ i, 5624 ≤ i → i < 5632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5624) (count := 8) rfl

private theorem checked5616_5632 : ∀ i, 5616 ≤ i → i < 5632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5616_5624 checked5624_5632

private theorem checked5600_5632 : ∀ i, 5600 ≤ i → i < 5632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5600_5616 checked5616_5632

private theorem checked5568_5632 : ∀ i, 5568 ≤ i → i < 5632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5568_5600 checked5600_5632

private theorem checked5504_5632 : ∀ i, 5504 ≤ i → i < 5632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5504_5568 checked5568_5632

private theorem checked5376_5632 : ∀ i, 5376 ≤ i → i < 5632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5376_5504 checked5504_5632

end Part05376

namespace Part05632

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5632_5640 : ∀ i, 5632 ≤ i → i < 5640 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5640_5648 : ∀ i, 5640 ≤ i → i < 5648 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5640) (count := 8) rfl

private theorem checked5632_5648 : ∀ i, 5632 ≤ i → i < 5648 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5632_5640 checked5640_5648

set_option maxHeartbeats 2000000 in
private theorem checked5648_5656 : ∀ i, 5648 ≤ i → i < 5656 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5656_5664 : ∀ i, 5656 ≤ i → i < 5664 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5656) (count := 8) rfl

private theorem checked5648_5664 : ∀ i, 5648 ≤ i → i < 5664 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5648_5656 checked5656_5664

private theorem checked5632_5664 : ∀ i, 5632 ≤ i → i < 5664 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5632_5648 checked5648_5664

set_option maxHeartbeats 2000000 in
private theorem checked5664_5672 : ∀ i, 5664 ≤ i → i < 5672 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5672_5680 : ∀ i, 5672 ≤ i → i < 5680 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5672) (count := 8) rfl

private theorem checked5664_5680 : ∀ i, 5664 ≤ i → i < 5680 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5664_5672 checked5672_5680

set_option maxHeartbeats 2000000 in
private theorem checked5680_5688 : ∀ i, 5680 ≤ i → i < 5688 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5688_5696 : ∀ i, 5688 ≤ i → i < 5696 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5688) (count := 8) rfl

private theorem checked5680_5696 : ∀ i, 5680 ≤ i → i < 5696 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5680_5688 checked5688_5696

private theorem checked5664_5696 : ∀ i, 5664 ≤ i → i < 5696 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5664_5680 checked5680_5696

private theorem checked5632_5696 : ∀ i, 5632 ≤ i → i < 5696 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5632_5664 checked5664_5696

set_option maxHeartbeats 2000000 in
private theorem checked5696_5704 : ∀ i, 5696 ≤ i → i < 5704 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5704_5712 : ∀ i, 5704 ≤ i → i < 5712 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5704) (count := 8) rfl

private theorem checked5696_5712 : ∀ i, 5696 ≤ i → i < 5712 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5696_5704 checked5704_5712

set_option maxHeartbeats 2000000 in
private theorem checked5712_5720 : ∀ i, 5712 ≤ i → i < 5720 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5720_5728 : ∀ i, 5720 ≤ i → i < 5728 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5720) (count := 8) rfl

private theorem checked5712_5728 : ∀ i, 5712 ≤ i → i < 5728 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5712_5720 checked5720_5728

private theorem checked5696_5728 : ∀ i, 5696 ≤ i → i < 5728 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5696_5712 checked5712_5728

set_option maxHeartbeats 2000000 in
private theorem checked5728_5736 : ∀ i, 5728 ≤ i → i < 5736 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5736_5744 : ∀ i, 5736 ≤ i → i < 5744 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5736) (count := 8) rfl

private theorem checked5728_5744 : ∀ i, 5728 ≤ i → i < 5744 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5728_5736 checked5736_5744

set_option maxHeartbeats 2000000 in
private theorem checked5744_5752 : ∀ i, 5744 ≤ i → i < 5752 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5752_5760 : ∀ i, 5752 ≤ i → i < 5760 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5752) (count := 8) rfl

private theorem checked5744_5760 : ∀ i, 5744 ≤ i → i < 5760 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5744_5752 checked5752_5760

private theorem checked5728_5760 : ∀ i, 5728 ≤ i → i < 5760 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5728_5744 checked5744_5760

private theorem checked5696_5760 : ∀ i, 5696 ≤ i → i < 5760 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5696_5728 checked5728_5760

private theorem checked5632_5760 : ∀ i, 5632 ≤ i → i < 5760 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5632_5696 checked5696_5760

set_option maxHeartbeats 2000000 in
private theorem checked5760_5768 : ∀ i, 5760 ≤ i → i < 5768 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5768_5776 : ∀ i, 5768 ≤ i → i < 5776 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5768) (count := 8) rfl

private theorem checked5760_5776 : ∀ i, 5760 ≤ i → i < 5776 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5760_5768 checked5768_5776

set_option maxHeartbeats 2000000 in
private theorem checked5776_5784 : ∀ i, 5776 ≤ i → i < 5784 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5784_5792 : ∀ i, 5784 ≤ i → i < 5792 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5784) (count := 8) rfl

private theorem checked5776_5792 : ∀ i, 5776 ≤ i → i < 5792 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5776_5784 checked5784_5792

private theorem checked5760_5792 : ∀ i, 5760 ≤ i → i < 5792 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5760_5776 checked5776_5792

set_option maxHeartbeats 2000000 in
private theorem checked5792_5800 : ∀ i, 5792 ≤ i → i < 5800 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5800_5808 : ∀ i, 5800 ≤ i → i < 5808 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5800) (count := 8) rfl

private theorem checked5792_5808 : ∀ i, 5792 ≤ i → i < 5808 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5792_5800 checked5800_5808

set_option maxHeartbeats 2000000 in
private theorem checked5808_5816 : ∀ i, 5808 ≤ i → i < 5816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5816_5824 : ∀ i, 5816 ≤ i → i < 5824 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5816) (count := 8) rfl

private theorem checked5808_5824 : ∀ i, 5808 ≤ i → i < 5824 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5808_5816 checked5816_5824

private theorem checked5792_5824 : ∀ i, 5792 ≤ i → i < 5824 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5792_5808 checked5808_5824

private theorem checked5760_5824 : ∀ i, 5760 ≤ i → i < 5824 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5760_5792 checked5792_5824

set_option maxHeartbeats 2000000 in
private theorem checked5824_5832 : ∀ i, 5824 ≤ i → i < 5832 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5832_5840 : ∀ i, 5832 ≤ i → i < 5840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5832) (count := 8) rfl

private theorem checked5824_5840 : ∀ i, 5824 ≤ i → i < 5840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5824_5832 checked5832_5840

set_option maxHeartbeats 2000000 in
private theorem checked5840_5848 : ∀ i, 5840 ≤ i → i < 5848 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5848_5856 : ∀ i, 5848 ≤ i → i < 5856 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5848) (count := 8) rfl

private theorem checked5840_5856 : ∀ i, 5840 ≤ i → i < 5856 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5840_5848 checked5848_5856

private theorem checked5824_5856 : ∀ i, 5824 ≤ i → i < 5856 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5824_5840 checked5840_5856

set_option maxHeartbeats 2000000 in
private theorem checked5856_5864 : ∀ i, 5856 ≤ i → i < 5864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5864_5872 : ∀ i, 5864 ≤ i → i < 5872 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5864) (count := 8) rfl

private theorem checked5856_5872 : ∀ i, 5856 ≤ i → i < 5872 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5856_5864 checked5864_5872

set_option maxHeartbeats 2000000 in
private theorem checked5872_5880 : ∀ i, 5872 ≤ i → i < 5880 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5880_5888 : ∀ i, 5880 ≤ i → i < 5888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5880) (count := 8) rfl

private theorem checked5872_5888 : ∀ i, 5872 ≤ i → i < 5888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5872_5880 checked5880_5888

private theorem checked5856_5888 : ∀ i, 5856 ≤ i → i < 5888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5856_5872 checked5872_5888

private theorem checked5824_5888 : ∀ i, 5824 ≤ i → i < 5888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5824_5856 checked5856_5888

private theorem checked5760_5888 : ∀ i, 5760 ≤ i → i < 5888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5760_5824 checked5824_5888

private theorem checked5632_5888 : ∀ i, 5632 ≤ i → i < 5888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5632_5760 checked5760_5888

end Part05632

namespace Part05888

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5888_5896 : ∀ i, 5888 ≤ i → i < 5896 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5896_5904 : ∀ i, 5896 ≤ i → i < 5904 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5896) (count := 8) rfl

private theorem checked5888_5904 : ∀ i, 5888 ≤ i → i < 5904 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5888_5896 checked5896_5904

set_option maxHeartbeats 2000000 in
private theorem checked5904_5912 : ∀ i, 5904 ≤ i → i < 5912 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5912_5920 : ∀ i, 5912 ≤ i → i < 5920 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5912) (count := 8) rfl

private theorem checked5904_5920 : ∀ i, 5904 ≤ i → i < 5920 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5904_5912 checked5912_5920

private theorem checked5888_5920 : ∀ i, 5888 ≤ i → i < 5920 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5888_5904 checked5904_5920

set_option maxHeartbeats 2000000 in
private theorem checked5920_5928 : ∀ i, 5920 ≤ i → i < 5928 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5928_5936 : ∀ i, 5928 ≤ i → i < 5936 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5928) (count := 8) rfl

private theorem checked5920_5936 : ∀ i, 5920 ≤ i → i < 5936 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5920_5928 checked5928_5936

set_option maxHeartbeats 2000000 in
private theorem checked5936_5944 : ∀ i, 5936 ≤ i → i < 5944 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5944_5952 : ∀ i, 5944 ≤ i → i < 5952 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5944) (count := 8) rfl

private theorem checked5936_5952 : ∀ i, 5936 ≤ i → i < 5952 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5936_5944 checked5944_5952

private theorem checked5920_5952 : ∀ i, 5920 ≤ i → i < 5952 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5920_5936 checked5936_5952

private theorem checked5888_5952 : ∀ i, 5888 ≤ i → i < 5952 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5888_5920 checked5920_5952

set_option maxHeartbeats 2000000 in
private theorem checked5952_5960 : ∀ i, 5952 ≤ i → i < 5960 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5960_5968 : ∀ i, 5960 ≤ i → i < 5968 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5960) (count := 8) rfl

private theorem checked5952_5968 : ∀ i, 5952 ≤ i → i < 5968 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5952_5960 checked5960_5968

set_option maxHeartbeats 2000000 in
private theorem checked5968_5976 : ∀ i, 5968 ≤ i → i < 5976 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5976_5984 : ∀ i, 5976 ≤ i → i < 5984 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5976) (count := 8) rfl

private theorem checked5968_5984 : ∀ i, 5968 ≤ i → i < 5984 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5968_5976 checked5976_5984

private theorem checked5952_5984 : ∀ i, 5952 ≤ i → i < 5984 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5952_5968 checked5968_5984

set_option maxHeartbeats 2000000 in
private theorem checked5984_5992 : ∀ i, 5984 ≤ i → i < 5992 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5992_6000 : ∀ i, 5992 ≤ i → i < 6000 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 5992) (count := 8) rfl

private theorem checked5984_6000 : ∀ i, 5984 ≤ i → i < 6000 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5984_5992 checked5992_6000

set_option maxHeartbeats 2000000 in
private theorem checked6000_6008 : ∀ i, 6000 ≤ i → i < 6008 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6008_6016 : ∀ i, 6008 ≤ i → i < 6016 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6008) (count := 8) rfl

private theorem checked6000_6016 : ∀ i, 6000 ≤ i → i < 6016 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6000_6008 checked6008_6016

private theorem checked5984_6016 : ∀ i, 5984 ≤ i → i < 6016 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5984_6000 checked6000_6016

private theorem checked5952_6016 : ∀ i, 5952 ≤ i → i < 6016 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5952_5984 checked5984_6016

private theorem checked5888_6016 : ∀ i, 5888 ≤ i → i < 6016 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5888_5952 checked5952_6016

set_option maxHeartbeats 2000000 in
private theorem checked6016_6024 : ∀ i, 6016 ≤ i → i < 6024 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6024_6032 : ∀ i, 6024 ≤ i → i < 6032 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6024) (count := 8) rfl

private theorem checked6016_6032 : ∀ i, 6016 ≤ i → i < 6032 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6016_6024 checked6024_6032

set_option maxHeartbeats 2000000 in
private theorem checked6032_6040 : ∀ i, 6032 ≤ i → i < 6040 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6040_6048 : ∀ i, 6040 ≤ i → i < 6048 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6040) (count := 8) rfl

private theorem checked6032_6048 : ∀ i, 6032 ≤ i → i < 6048 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6032_6040 checked6040_6048

private theorem checked6016_6048 : ∀ i, 6016 ≤ i → i < 6048 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6016_6032 checked6032_6048

set_option maxHeartbeats 2000000 in
private theorem checked6048_6056 : ∀ i, 6048 ≤ i → i < 6056 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6056_6064 : ∀ i, 6056 ≤ i → i < 6064 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6056) (count := 8) rfl

private theorem checked6048_6064 : ∀ i, 6048 ≤ i → i < 6064 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6048_6056 checked6056_6064

set_option maxHeartbeats 2000000 in
private theorem checked6064_6072 : ∀ i, 6064 ≤ i → i < 6072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6072_6080 : ∀ i, 6072 ≤ i → i < 6080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6072) (count := 8) rfl

private theorem checked6064_6080 : ∀ i, 6064 ≤ i → i < 6080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6064_6072 checked6072_6080

private theorem checked6048_6080 : ∀ i, 6048 ≤ i → i < 6080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6048_6064 checked6064_6080

private theorem checked6016_6080 : ∀ i, 6016 ≤ i → i < 6080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6016_6048 checked6048_6080

set_option maxHeartbeats 2000000 in
private theorem checked6080_6088 : ∀ i, 6080 ≤ i → i < 6088 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6088_6096 : ∀ i, 6088 ≤ i → i < 6096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6088) (count := 8) rfl

private theorem checked6080_6096 : ∀ i, 6080 ≤ i → i < 6096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6080_6088 checked6088_6096

set_option maxHeartbeats 2000000 in
private theorem checked6096_6104 : ∀ i, 6096 ≤ i → i < 6104 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6104_6112 : ∀ i, 6104 ≤ i → i < 6112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6104) (count := 8) rfl

private theorem checked6096_6112 : ∀ i, 6096 ≤ i → i < 6112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6096_6104 checked6104_6112

private theorem checked6080_6112 : ∀ i, 6080 ≤ i → i < 6112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6080_6096 checked6096_6112

set_option maxHeartbeats 2000000 in
private theorem checked6112_6120 : ∀ i, 6112 ≤ i → i < 6120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6120_6128 : ∀ i, 6120 ≤ i → i < 6128 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6120) (count := 8) rfl

private theorem checked6112_6128 : ∀ i, 6112 ≤ i → i < 6128 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6112_6120 checked6120_6128

set_option maxHeartbeats 2000000 in
private theorem checked6128_6136 : ∀ i, 6128 ≤ i → i < 6136 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6136_6144 : ∀ i, 6136 ≤ i → i < 6144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 6136) (count := 8) rfl

private theorem checked6128_6144 : ∀ i, 6128 ≤ i → i < 6144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6128_6136 checked6136_6144

private theorem checked6112_6144 : ∀ i, 6112 ≤ i → i < 6144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6112_6128 checked6128_6144

private theorem checked6080_6144 : ∀ i, 6080 ≤ i → i < 6144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6080_6112 checked6112_6144

private theorem checked6016_6144 : ∀ i, 6016 ≤ i → i < 6144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked6016_6080 checked6080_6144

private theorem checked5888_6144 : ∀ i, 5888 ≤ i → i < 6144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked5888_6016 checked6016_6144

end Part05888

theorem checked (i : Nat) (lo : 4096 ≤ i) (hi : i < 6144) :
    checkPatternAt edges 11 (table.read 11 i) = true :=
  (replay_split (replay_split (replay_split Part04096.checked4096_4352
  Part04352.checked4352_4608)
  (replay_split Part04608.checked4608_4864
  Part04864.checked4864_5120))
  (replay_split (replay_split Part05120.checked5120_5376
  Part05376.checked5376_5632)
  (replay_split Part05632.checked5632_5888
  Part05888.checked5888_6144))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns11From04096
