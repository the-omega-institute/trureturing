/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order10From04096
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 4096 through 5119. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From04096

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part04096

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked4096_4104 : ∀ i, 4096 ≤ i → i < 4104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4104_4112 : ∀ i, 4104 ≤ i → i < 4112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4104) (count := 8) (by decide +kernel)

private theorem checked4096_4112 : ∀ i, 4096 ≤ i → i < 4112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4096_4104 checked4104_4112

set_option maxHeartbeats 2000000 in
private theorem checked4112_4120 : ∀ i, 4112 ≤ i → i < 4120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4120_4128 : ∀ i, 4120 ≤ i → i < 4128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4120) (count := 8) (by decide +kernel)

private theorem checked4112_4128 : ∀ i, 4112 ≤ i → i < 4128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4112_4120 checked4120_4128

private theorem checked4096_4128 : ∀ i, 4096 ≤ i → i < 4128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4096_4112 checked4112_4128

set_option maxHeartbeats 2000000 in
private theorem checked4128_4136 : ∀ i, 4128 ≤ i → i < 4136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4136_4144 : ∀ i, 4136 ≤ i → i < 4144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4136) (count := 8) (by decide +kernel)

private theorem checked4128_4144 : ∀ i, 4128 ≤ i → i < 4144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4128_4136 checked4136_4144

set_option maxHeartbeats 2000000 in
private theorem checked4144_4152 : ∀ i, 4144 ≤ i → i < 4152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4152_4160 : ∀ i, 4152 ≤ i → i < 4160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4152) (count := 8) (by decide +kernel)

private theorem checked4144_4160 : ∀ i, 4144 ≤ i → i < 4160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4144_4152 checked4152_4160

private theorem checked4128_4160 : ∀ i, 4128 ≤ i → i < 4160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4128_4144 checked4144_4160

private theorem checked4096_4160 : ∀ i, 4096 ≤ i → i < 4160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4096_4128 checked4128_4160

set_option maxHeartbeats 2000000 in
private theorem checked4160_4168 : ∀ i, 4160 ≤ i → i < 4168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4168_4176 : ∀ i, 4168 ≤ i → i < 4176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4168) (count := 8) (by decide +kernel)

private theorem checked4160_4176 : ∀ i, 4160 ≤ i → i < 4176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4160_4168 checked4168_4176

set_option maxHeartbeats 2000000 in
private theorem checked4176_4184 : ∀ i, 4176 ≤ i → i < 4184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4184_4192 : ∀ i, 4184 ≤ i → i < 4192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4184) (count := 8) (by decide +kernel)

private theorem checked4176_4192 : ∀ i, 4176 ≤ i → i < 4192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4176_4184 checked4184_4192

private theorem checked4160_4192 : ∀ i, 4160 ≤ i → i < 4192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4160_4176 checked4176_4192

set_option maxHeartbeats 2000000 in
private theorem checked4192_4200 : ∀ i, 4192 ≤ i → i < 4200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4192) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4200_4208 : ∀ i, 4200 ≤ i → i < 4208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4200) (count := 8) (by decide +kernel)

private theorem checked4192_4208 : ∀ i, 4192 ≤ i → i < 4208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4192_4200 checked4200_4208

set_option maxHeartbeats 2000000 in
private theorem checked4208_4216 : ∀ i, 4208 ≤ i → i < 4216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4208) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4216_4224 : ∀ i, 4216 ≤ i → i < 4224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4216) (count := 8) (by decide +kernel)

private theorem checked4208_4224 : ∀ i, 4208 ≤ i → i < 4224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4208_4216 checked4216_4224

private theorem checked4192_4224 : ∀ i, 4192 ≤ i → i < 4224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4192_4208 checked4208_4224

private theorem checked4160_4224 : ∀ i, 4160 ≤ i → i < 4224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4160_4192 checked4192_4224

private theorem checked4096_4224 : ∀ i, 4096 ≤ i → i < 4224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4096_4160 checked4160_4224

set_option maxHeartbeats 2000000 in
private theorem checked4224_4232 : ∀ i, 4224 ≤ i → i < 4232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4224) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4232_4240 : ∀ i, 4232 ≤ i → i < 4240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4232) (count := 8) (by decide +kernel)

private theorem checked4224_4240 : ∀ i, 4224 ≤ i → i < 4240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4224_4232 checked4232_4240

set_option maxHeartbeats 2000000 in
private theorem checked4240_4248 : ∀ i, 4240 ≤ i → i < 4248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4240) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4248_4256 : ∀ i, 4248 ≤ i → i < 4256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4248) (count := 8) (by decide +kernel)

private theorem checked4240_4256 : ∀ i, 4240 ≤ i → i < 4256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4240_4248 checked4248_4256

private theorem checked4224_4256 : ∀ i, 4224 ≤ i → i < 4256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4224_4240 checked4240_4256

set_option maxHeartbeats 2000000 in
private theorem checked4256_4264 : ∀ i, 4256 ≤ i → i < 4264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4256) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4264_4272 : ∀ i, 4264 ≤ i → i < 4272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4264) (count := 8) (by decide +kernel)

private theorem checked4256_4272 : ∀ i, 4256 ≤ i → i < 4272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4256_4264 checked4264_4272

set_option maxHeartbeats 2000000 in
private theorem checked4272_4280 : ∀ i, 4272 ≤ i → i < 4280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4272) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4280_4288 : ∀ i, 4280 ≤ i → i < 4288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4280) (count := 8) (by decide +kernel)

private theorem checked4272_4288 : ∀ i, 4272 ≤ i → i < 4288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4272_4280 checked4280_4288

private theorem checked4256_4288 : ∀ i, 4256 ≤ i → i < 4288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4256_4272 checked4272_4288

private theorem checked4224_4288 : ∀ i, 4224 ≤ i → i < 4288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4224_4256 checked4256_4288

set_option maxHeartbeats 2000000 in
private theorem checked4288_4296 : ∀ i, 4288 ≤ i → i < 4296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4288) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4296_4304 : ∀ i, 4296 ≤ i → i < 4304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4296) (count := 8) (by decide +kernel)

private theorem checked4288_4304 : ∀ i, 4288 ≤ i → i < 4304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4288_4296 checked4296_4304

set_option maxHeartbeats 2000000 in
private theorem checked4304_4312 : ∀ i, 4304 ≤ i → i < 4312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4304) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4312_4320 : ∀ i, 4312 ≤ i → i < 4320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4312) (count := 8) (by decide +kernel)

private theorem checked4304_4320 : ∀ i, 4304 ≤ i → i < 4320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4304_4312 checked4312_4320

private theorem checked4288_4320 : ∀ i, 4288 ≤ i → i < 4320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4288_4304 checked4304_4320

set_option maxHeartbeats 2000000 in
private theorem checked4320_4328 : ∀ i, 4320 ≤ i → i < 4328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4320) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4328_4336 : ∀ i, 4328 ≤ i → i < 4336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4328) (count := 8) (by decide +kernel)

private theorem checked4320_4336 : ∀ i, 4320 ≤ i → i < 4336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4320_4328 checked4328_4336

set_option maxHeartbeats 2000000 in
private theorem checked4336_4344 : ∀ i, 4336 ≤ i → i < 4344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4336) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4344_4352 : ∀ i, 4344 ≤ i → i < 4352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4344) (count := 8) (by decide +kernel)

private theorem checked4336_4352 : ∀ i, 4336 ≤ i → i < 4352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4336_4344 checked4344_4352

private theorem checked4320_4352 : ∀ i, 4320 ≤ i → i < 4352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4320_4336 checked4336_4352

private theorem checked4288_4352 : ∀ i, 4288 ≤ i → i < 4352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4288_4320 checked4320_4352

private theorem checked4224_4352 : ∀ i, 4224 ≤ i → i < 4352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4224_4288 checked4288_4352

private theorem checked4096_4352 : ∀ i, 4096 ≤ i → i < 4352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4096_4224 checked4224_4352

end Part04096

namespace Part04352

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked4352_4360 : ∀ i, 4352 ≤ i → i < 4360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4352) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4360_4368 : ∀ i, 4360 ≤ i → i < 4368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4360) (count := 8) (by decide +kernel)

private theorem checked4352_4368 : ∀ i, 4352 ≤ i → i < 4368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4352_4360 checked4360_4368

set_option maxHeartbeats 2000000 in
private theorem checked4368_4376 : ∀ i, 4368 ≤ i → i < 4376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4368) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4376_4384 : ∀ i, 4376 ≤ i → i < 4384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4376) (count := 8) (by decide +kernel)

private theorem checked4368_4384 : ∀ i, 4368 ≤ i → i < 4384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4368_4376 checked4376_4384

private theorem checked4352_4384 : ∀ i, 4352 ≤ i → i < 4384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4352_4368 checked4368_4384

set_option maxHeartbeats 2000000 in
private theorem checked4384_4392 : ∀ i, 4384 ≤ i → i < 4392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4384) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4392_4400 : ∀ i, 4392 ≤ i → i < 4400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4392) (count := 8) (by decide +kernel)

private theorem checked4384_4400 : ∀ i, 4384 ≤ i → i < 4400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4384_4392 checked4392_4400

set_option maxHeartbeats 2000000 in
private theorem checked4400_4408 : ∀ i, 4400 ≤ i → i < 4408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4400) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4408_4416 : ∀ i, 4408 ≤ i → i < 4416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4408) (count := 8) (by decide +kernel)

private theorem checked4400_4416 : ∀ i, 4400 ≤ i → i < 4416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4400_4408 checked4408_4416

private theorem checked4384_4416 : ∀ i, 4384 ≤ i → i < 4416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4384_4400 checked4400_4416

private theorem checked4352_4416 : ∀ i, 4352 ≤ i → i < 4416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4352_4384 checked4384_4416

set_option maxHeartbeats 2000000 in
private theorem checked4416_4424 : ∀ i, 4416 ≤ i → i < 4424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4416) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4424_4432 : ∀ i, 4424 ≤ i → i < 4432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4424) (count := 8) (by decide +kernel)

private theorem checked4416_4432 : ∀ i, 4416 ≤ i → i < 4432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4416_4424 checked4424_4432

set_option maxHeartbeats 2000000 in
private theorem checked4432_4440 : ∀ i, 4432 ≤ i → i < 4440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4432) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4440_4448 : ∀ i, 4440 ≤ i → i < 4448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4440) (count := 8) (by decide +kernel)

private theorem checked4432_4448 : ∀ i, 4432 ≤ i → i < 4448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4432_4440 checked4440_4448

private theorem checked4416_4448 : ∀ i, 4416 ≤ i → i < 4448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4416_4432 checked4432_4448

set_option maxHeartbeats 2000000 in
private theorem checked4448_4456 : ∀ i, 4448 ≤ i → i < 4456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4448) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4456_4464 : ∀ i, 4456 ≤ i → i < 4464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4456) (count := 8) (by decide +kernel)

private theorem checked4448_4464 : ∀ i, 4448 ≤ i → i < 4464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4448_4456 checked4456_4464

set_option maxHeartbeats 2000000 in
private theorem checked4464_4472 : ∀ i, 4464 ≤ i → i < 4472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4464) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4472_4480 : ∀ i, 4472 ≤ i → i < 4480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4472) (count := 8) (by decide +kernel)

private theorem checked4464_4480 : ∀ i, 4464 ≤ i → i < 4480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4464_4472 checked4472_4480

private theorem checked4448_4480 : ∀ i, 4448 ≤ i → i < 4480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4448_4464 checked4464_4480

private theorem checked4416_4480 : ∀ i, 4416 ≤ i → i < 4480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4416_4448 checked4448_4480

private theorem checked4352_4480 : ∀ i, 4352 ≤ i → i < 4480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4352_4416 checked4416_4480

set_option maxHeartbeats 2000000 in
private theorem checked4480_4488 : ∀ i, 4480 ≤ i → i < 4488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4480) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4488_4496 : ∀ i, 4488 ≤ i → i < 4496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4488) (count := 8) (by decide +kernel)

private theorem checked4480_4496 : ∀ i, 4480 ≤ i → i < 4496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4480_4488 checked4488_4496

set_option maxHeartbeats 2000000 in
private theorem checked4496_4504 : ∀ i, 4496 ≤ i → i < 4504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4496) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4504_4512 : ∀ i, 4504 ≤ i → i < 4512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4504) (count := 8) (by decide +kernel)

private theorem checked4496_4512 : ∀ i, 4496 ≤ i → i < 4512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4496_4504 checked4504_4512

private theorem checked4480_4512 : ∀ i, 4480 ≤ i → i < 4512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4480_4496 checked4496_4512

set_option maxHeartbeats 2000000 in
private theorem checked4512_4520 : ∀ i, 4512 ≤ i → i < 4520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4512) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4520_4528 : ∀ i, 4520 ≤ i → i < 4528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4520) (count := 8) (by decide +kernel)

private theorem checked4512_4528 : ∀ i, 4512 ≤ i → i < 4528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4512_4520 checked4520_4528

set_option maxHeartbeats 2000000 in
private theorem checked4528_4536 : ∀ i, 4528 ≤ i → i < 4536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4528) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4536_4544 : ∀ i, 4536 ≤ i → i < 4544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4536) (count := 8) (by decide +kernel)

private theorem checked4528_4544 : ∀ i, 4528 ≤ i → i < 4544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4528_4536 checked4536_4544

private theorem checked4512_4544 : ∀ i, 4512 ≤ i → i < 4544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4512_4528 checked4528_4544

private theorem checked4480_4544 : ∀ i, 4480 ≤ i → i < 4544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4480_4512 checked4512_4544

set_option maxHeartbeats 2000000 in
private theorem checked4544_4552 : ∀ i, 4544 ≤ i → i < 4552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4544) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4552_4560 : ∀ i, 4552 ≤ i → i < 4560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4552) (count := 8) (by decide +kernel)

private theorem checked4544_4560 : ∀ i, 4544 ≤ i → i < 4560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4544_4552 checked4552_4560

set_option maxHeartbeats 2000000 in
private theorem checked4560_4568 : ∀ i, 4560 ≤ i → i < 4568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4560) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4568_4576 : ∀ i, 4568 ≤ i → i < 4576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4568) (count := 8) (by decide +kernel)

private theorem checked4560_4576 : ∀ i, 4560 ≤ i → i < 4576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4560_4568 checked4568_4576

private theorem checked4544_4576 : ∀ i, 4544 ≤ i → i < 4576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4544_4560 checked4560_4576

set_option maxHeartbeats 2000000 in
private theorem checked4576_4584 : ∀ i, 4576 ≤ i → i < 4584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4576) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4584_4592 : ∀ i, 4584 ≤ i → i < 4592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4584) (count := 8) (by decide +kernel)

private theorem checked4576_4592 : ∀ i, 4576 ≤ i → i < 4592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4576_4584 checked4584_4592

set_option maxHeartbeats 2000000 in
private theorem checked4592_4600 : ∀ i, 4592 ≤ i → i < 4600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4592) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4600_4608 : ∀ i, 4600 ≤ i → i < 4608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4600) (count := 8) (by decide +kernel)

private theorem checked4592_4608 : ∀ i, 4592 ≤ i → i < 4608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4592_4600 checked4600_4608

private theorem checked4576_4608 : ∀ i, 4576 ≤ i → i < 4608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4576_4592 checked4592_4608

private theorem checked4544_4608 : ∀ i, 4544 ≤ i → i < 4608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4544_4576 checked4576_4608

private theorem checked4480_4608 : ∀ i, 4480 ≤ i → i < 4608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4480_4544 checked4544_4608

private theorem checked4352_4608 : ∀ i, 4352 ≤ i → i < 4608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4352_4480 checked4480_4608

end Part04352

namespace Part04608

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked4608_4616 : ∀ i, 4608 ≤ i → i < 4616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4608) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4616_4624 : ∀ i, 4616 ≤ i → i < 4624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4616) (count := 8) (by decide +kernel)

private theorem checked4608_4624 : ∀ i, 4608 ≤ i → i < 4624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4608_4616 checked4616_4624

set_option maxHeartbeats 2000000 in
private theorem checked4624_4632 : ∀ i, 4624 ≤ i → i < 4632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4624) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4632_4640 : ∀ i, 4632 ≤ i → i < 4640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4632) (count := 8) (by decide +kernel)

private theorem checked4624_4640 : ∀ i, 4624 ≤ i → i < 4640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4624_4632 checked4632_4640

private theorem checked4608_4640 : ∀ i, 4608 ≤ i → i < 4640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4608_4624 checked4624_4640

set_option maxHeartbeats 2000000 in
private theorem checked4640_4648 : ∀ i, 4640 ≤ i → i < 4648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4640) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4648_4656 : ∀ i, 4648 ≤ i → i < 4656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4648) (count := 8) (by decide +kernel)

private theorem checked4640_4656 : ∀ i, 4640 ≤ i → i < 4656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4640_4648 checked4648_4656

set_option maxHeartbeats 2000000 in
private theorem checked4656_4664 : ∀ i, 4656 ≤ i → i < 4664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4656) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4664_4672 : ∀ i, 4664 ≤ i → i < 4672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4664) (count := 8) (by decide +kernel)

private theorem checked4656_4672 : ∀ i, 4656 ≤ i → i < 4672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4656_4664 checked4664_4672

private theorem checked4640_4672 : ∀ i, 4640 ≤ i → i < 4672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4640_4656 checked4656_4672

private theorem checked4608_4672 : ∀ i, 4608 ≤ i → i < 4672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4608_4640 checked4640_4672

set_option maxHeartbeats 2000000 in
private theorem checked4672_4680 : ∀ i, 4672 ≤ i → i < 4680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4672) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4680_4688 : ∀ i, 4680 ≤ i → i < 4688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4680) (count := 8) (by decide +kernel)

private theorem checked4672_4688 : ∀ i, 4672 ≤ i → i < 4688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4672_4680 checked4680_4688

set_option maxHeartbeats 2000000 in
private theorem checked4688_4696 : ∀ i, 4688 ≤ i → i < 4696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4688) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4696_4704 : ∀ i, 4696 ≤ i → i < 4704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4696) (count := 8) (by decide +kernel)

private theorem checked4688_4704 : ∀ i, 4688 ≤ i → i < 4704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4688_4696 checked4696_4704

private theorem checked4672_4704 : ∀ i, 4672 ≤ i → i < 4704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4672_4688 checked4688_4704

set_option maxHeartbeats 2000000 in
private theorem checked4704_4712 : ∀ i, 4704 ≤ i → i < 4712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4704) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4712_4720 : ∀ i, 4712 ≤ i → i < 4720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4712) (count := 8) (by decide +kernel)

private theorem checked4704_4720 : ∀ i, 4704 ≤ i → i < 4720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4704_4712 checked4712_4720

set_option maxHeartbeats 2000000 in
private theorem checked4720_4728 : ∀ i, 4720 ≤ i → i < 4728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4720) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4728_4736 : ∀ i, 4728 ≤ i → i < 4736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4728) (count := 8) (by decide +kernel)

private theorem checked4720_4736 : ∀ i, 4720 ≤ i → i < 4736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4720_4728 checked4728_4736

private theorem checked4704_4736 : ∀ i, 4704 ≤ i → i < 4736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4704_4720 checked4720_4736

private theorem checked4672_4736 : ∀ i, 4672 ≤ i → i < 4736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4672_4704 checked4704_4736

private theorem checked4608_4736 : ∀ i, 4608 ≤ i → i < 4736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4608_4672 checked4672_4736

set_option maxHeartbeats 2000000 in
private theorem checked4736_4744 : ∀ i, 4736 ≤ i → i < 4744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4736) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4744_4752 : ∀ i, 4744 ≤ i → i < 4752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4744) (count := 8) (by decide +kernel)

private theorem checked4736_4752 : ∀ i, 4736 ≤ i → i < 4752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4736_4744 checked4744_4752

set_option maxHeartbeats 2000000 in
private theorem checked4752_4760 : ∀ i, 4752 ≤ i → i < 4760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4752) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4760_4768 : ∀ i, 4760 ≤ i → i < 4768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4760) (count := 8) (by decide +kernel)

private theorem checked4752_4768 : ∀ i, 4752 ≤ i → i < 4768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4752_4760 checked4760_4768

private theorem checked4736_4768 : ∀ i, 4736 ≤ i → i < 4768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4736_4752 checked4752_4768

set_option maxHeartbeats 2000000 in
private theorem checked4768_4776 : ∀ i, 4768 ≤ i → i < 4776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4768) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4776_4784 : ∀ i, 4776 ≤ i → i < 4784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4776) (count := 8) (by decide +kernel)

private theorem checked4768_4784 : ∀ i, 4768 ≤ i → i < 4784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4768_4776 checked4776_4784

set_option maxHeartbeats 2000000 in
private theorem checked4784_4792 : ∀ i, 4784 ≤ i → i < 4792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4784) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4792_4800 : ∀ i, 4792 ≤ i → i < 4800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4792) (count := 8) (by decide +kernel)

private theorem checked4784_4800 : ∀ i, 4784 ≤ i → i < 4800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4784_4792 checked4792_4800

private theorem checked4768_4800 : ∀ i, 4768 ≤ i → i < 4800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4768_4784 checked4784_4800

private theorem checked4736_4800 : ∀ i, 4736 ≤ i → i < 4800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4736_4768 checked4768_4800

set_option maxHeartbeats 2000000 in
private theorem checked4800_4808 : ∀ i, 4800 ≤ i → i < 4808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4800) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4808_4816 : ∀ i, 4808 ≤ i → i < 4816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4808) (count := 8) (by decide +kernel)

private theorem checked4800_4816 : ∀ i, 4800 ≤ i → i < 4816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4800_4808 checked4808_4816

set_option maxHeartbeats 2000000 in
private theorem checked4816_4824 : ∀ i, 4816 ≤ i → i < 4824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4816) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4824_4832 : ∀ i, 4824 ≤ i → i < 4832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4824) (count := 8) (by decide +kernel)

private theorem checked4816_4832 : ∀ i, 4816 ≤ i → i < 4832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4816_4824 checked4824_4832

private theorem checked4800_4832 : ∀ i, 4800 ≤ i → i < 4832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4800_4816 checked4816_4832

set_option maxHeartbeats 2000000 in
private theorem checked4832_4840 : ∀ i, 4832 ≤ i → i < 4840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4832) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4840_4848 : ∀ i, 4840 ≤ i → i < 4848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4840) (count := 8) (by decide +kernel)

private theorem checked4832_4848 : ∀ i, 4832 ≤ i → i < 4848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4832_4840 checked4840_4848

set_option maxHeartbeats 2000000 in
private theorem checked4848_4856 : ∀ i, 4848 ≤ i → i < 4856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4848) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4856_4864 : ∀ i, 4856 ≤ i → i < 4864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4856) (count := 8) (by decide +kernel)

private theorem checked4848_4864 : ∀ i, 4848 ≤ i → i < 4864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4848_4856 checked4856_4864

private theorem checked4832_4864 : ∀ i, 4832 ≤ i → i < 4864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4832_4848 checked4848_4864

private theorem checked4800_4864 : ∀ i, 4800 ≤ i → i < 4864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4800_4832 checked4832_4864

private theorem checked4736_4864 : ∀ i, 4736 ≤ i → i < 4864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4736_4800 checked4800_4864

private theorem checked4608_4864 : ∀ i, 4608 ≤ i → i < 4864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4608_4736 checked4736_4864

end Part04608

namespace Part04864

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked4864_4872 : ∀ i, 4864 ≤ i → i < 4872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4864) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4872_4880 : ∀ i, 4872 ≤ i → i < 4880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4872) (count := 8) (by decide +kernel)

private theorem checked4864_4880 : ∀ i, 4864 ≤ i → i < 4880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4864_4872 checked4872_4880

set_option maxHeartbeats 2000000 in
private theorem checked4880_4888 : ∀ i, 4880 ≤ i → i < 4888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4880) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4888_4896 : ∀ i, 4888 ≤ i → i < 4896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4888) (count := 8) (by decide +kernel)

private theorem checked4880_4896 : ∀ i, 4880 ≤ i → i < 4896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4880_4888 checked4888_4896

private theorem checked4864_4896 : ∀ i, 4864 ≤ i → i < 4896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4864_4880 checked4880_4896

set_option maxHeartbeats 2000000 in
private theorem checked4896_4904 : ∀ i, 4896 ≤ i → i < 4904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4896) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4904_4912 : ∀ i, 4904 ≤ i → i < 4912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4904) (count := 8) (by decide +kernel)

private theorem checked4896_4912 : ∀ i, 4896 ≤ i → i < 4912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4896_4904 checked4904_4912

set_option maxHeartbeats 2000000 in
private theorem checked4912_4920 : ∀ i, 4912 ≤ i → i < 4920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4912) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4920_4928 : ∀ i, 4920 ≤ i → i < 4928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4920) (count := 8) (by decide +kernel)

private theorem checked4912_4928 : ∀ i, 4912 ≤ i → i < 4928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4912_4920 checked4920_4928

private theorem checked4896_4928 : ∀ i, 4896 ≤ i → i < 4928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4896_4912 checked4912_4928

private theorem checked4864_4928 : ∀ i, 4864 ≤ i → i < 4928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4864_4896 checked4896_4928

set_option maxHeartbeats 2000000 in
private theorem checked4928_4936 : ∀ i, 4928 ≤ i → i < 4936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4928) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4936_4944 : ∀ i, 4936 ≤ i → i < 4944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4936) (count := 8) (by decide +kernel)

private theorem checked4928_4944 : ∀ i, 4928 ≤ i → i < 4944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4928_4936 checked4936_4944

set_option maxHeartbeats 2000000 in
private theorem checked4944_4952 : ∀ i, 4944 ≤ i → i < 4952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4944) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4952_4960 : ∀ i, 4952 ≤ i → i < 4960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4952) (count := 8) (by decide +kernel)

private theorem checked4944_4960 : ∀ i, 4944 ≤ i → i < 4960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4944_4952 checked4952_4960

private theorem checked4928_4960 : ∀ i, 4928 ≤ i → i < 4960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4928_4944 checked4944_4960

set_option maxHeartbeats 2000000 in
private theorem checked4960_4968 : ∀ i, 4960 ≤ i → i < 4968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4960) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4968_4976 : ∀ i, 4968 ≤ i → i < 4976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4968) (count := 8) (by decide +kernel)

private theorem checked4960_4976 : ∀ i, 4960 ≤ i → i < 4976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4960_4968 checked4968_4976

set_option maxHeartbeats 2000000 in
private theorem checked4976_4984 : ∀ i, 4976 ≤ i → i < 4984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4976) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4984_4992 : ∀ i, 4984 ≤ i → i < 4992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4984) (count := 8) (by decide +kernel)

private theorem checked4976_4992 : ∀ i, 4976 ≤ i → i < 4992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4976_4984 checked4984_4992

private theorem checked4960_4992 : ∀ i, 4960 ≤ i → i < 4992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4960_4976 checked4976_4992

private theorem checked4928_4992 : ∀ i, 4928 ≤ i → i < 4992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4928_4960 checked4960_4992

private theorem checked4864_4992 : ∀ i, 4864 ≤ i → i < 4992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4864_4928 checked4928_4992

set_option maxHeartbeats 2000000 in
private theorem checked4992_5000 : ∀ i, 4992 ≤ i → i < 5000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4992) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5000_5008 : ∀ i, 5000 ≤ i → i < 5008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5000) (count := 8) (by decide +kernel)

private theorem checked4992_5008 : ∀ i, 4992 ≤ i → i < 5008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4992_5000 checked5000_5008

set_option maxHeartbeats 2000000 in
private theorem checked5008_5016 : ∀ i, 5008 ≤ i → i < 5016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5008) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5016_5024 : ∀ i, 5016 ≤ i → i < 5024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5016) (count := 8) (by decide +kernel)

private theorem checked5008_5024 : ∀ i, 5008 ≤ i → i < 5024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5008_5016 checked5016_5024

private theorem checked4992_5024 : ∀ i, 4992 ≤ i → i < 5024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4992_5008 checked5008_5024

set_option maxHeartbeats 2000000 in
private theorem checked5024_5032 : ∀ i, 5024 ≤ i → i < 5032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5024) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5032_5040 : ∀ i, 5032 ≤ i → i < 5040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5032) (count := 8) (by decide +kernel)

private theorem checked5024_5040 : ∀ i, 5024 ≤ i → i < 5040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5024_5032 checked5032_5040

set_option maxHeartbeats 2000000 in
private theorem checked5040_5048 : ∀ i, 5040 ≤ i → i < 5048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5040) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5048_5056 : ∀ i, 5048 ≤ i → i < 5056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5048) (count := 8) (by decide +kernel)

private theorem checked5040_5056 : ∀ i, 5040 ≤ i → i < 5056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5040_5048 checked5048_5056

private theorem checked5024_5056 : ∀ i, 5024 ≤ i → i < 5056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5024_5040 checked5040_5056

private theorem checked4992_5056 : ∀ i, 4992 ≤ i → i < 5056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4992_5024 checked5024_5056

set_option maxHeartbeats 2000000 in
private theorem checked5056_5064 : ∀ i, 5056 ≤ i → i < 5064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5056) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5064_5072 : ∀ i, 5064 ≤ i → i < 5072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5064) (count := 8) (by decide +kernel)

private theorem checked5056_5072 : ∀ i, 5056 ≤ i → i < 5072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5056_5064 checked5064_5072

set_option maxHeartbeats 2000000 in
private theorem checked5072_5080 : ∀ i, 5072 ≤ i → i < 5080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5072) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5080_5088 : ∀ i, 5080 ≤ i → i < 5088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5080) (count := 8) (by decide +kernel)

private theorem checked5072_5088 : ∀ i, 5072 ≤ i → i < 5088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5072_5080 checked5080_5088

private theorem checked5056_5088 : ∀ i, 5056 ≤ i → i < 5088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5056_5072 checked5072_5088

set_option maxHeartbeats 2000000 in
private theorem checked5088_5096 : ∀ i, 5088 ≤ i → i < 5096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5088) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5096_5104 : ∀ i, 5096 ≤ i → i < 5104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5096) (count := 8) (by decide +kernel)

private theorem checked5088_5104 : ∀ i, 5088 ≤ i → i < 5104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5088_5096 checked5096_5104

set_option maxHeartbeats 2000000 in
private theorem checked5104_5112 : ∀ i, 5104 ≤ i → i < 5112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5104) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5112_5120 : ∀ i, 5112 ≤ i → i < 5120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5112) (count := 8) (by decide +kernel)

private theorem checked5104_5120 : ∀ i, 5104 ≤ i → i < 5120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5104_5112 checked5112_5120

private theorem checked5088_5120 : ∀ i, 5088 ≤ i → i < 5120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5088_5104 checked5104_5120

private theorem checked5056_5120 : ∀ i, 5056 ≤ i → i < 5120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5056_5088 checked5088_5120

private theorem checked4992_5120 : ∀ i, 4992 ≤ i → i < 5120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4992_5056 checked5056_5120

private theorem checked4864_5120 : ∀ i, 4864 ≤ i → i < 5120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4864_4992 checked4992_5120

end Part04864

theorem checked (i : Nat) (lo : 4096 ≤ i) (hi : i < 5120) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split Part04096.checked4096_4352
  Part04352.checked4352_4608)
  (replay_split Part04608.checked4608_4864
  Part04864.checked4864_5120)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From04096
