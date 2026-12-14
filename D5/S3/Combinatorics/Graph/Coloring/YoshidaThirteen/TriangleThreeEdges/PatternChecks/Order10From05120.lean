/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order10From05120
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 5120 through 6143. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From05120

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part05120

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5120_5128 : ∀ i, 5120 ≤ i → i < 5128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5120) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5128_5136 : ∀ i, 5128 ≤ i → i < 5136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5128) (count := 8) (by decide +kernel)

private theorem checked5120_5136 : ∀ i, 5120 ≤ i → i < 5136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5120_5128 checked5128_5136

set_option maxHeartbeats 2000000 in
private theorem checked5136_5144 : ∀ i, 5136 ≤ i → i < 5144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5136) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5144_5152 : ∀ i, 5144 ≤ i → i < 5152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5144) (count := 8) (by decide +kernel)

private theorem checked5136_5152 : ∀ i, 5136 ≤ i → i < 5152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5136_5144 checked5144_5152

private theorem checked5120_5152 : ∀ i, 5120 ≤ i → i < 5152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5120_5136 checked5136_5152

set_option maxHeartbeats 2000000 in
private theorem checked5152_5160 : ∀ i, 5152 ≤ i → i < 5160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5152) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5160_5168 : ∀ i, 5160 ≤ i → i < 5168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5160) (count := 8) (by decide +kernel)

private theorem checked5152_5168 : ∀ i, 5152 ≤ i → i < 5168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5152_5160 checked5160_5168

set_option maxHeartbeats 2000000 in
private theorem checked5168_5176 : ∀ i, 5168 ≤ i → i < 5176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5168) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5176_5184 : ∀ i, 5176 ≤ i → i < 5184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5176) (count := 8) (by decide +kernel)

private theorem checked5168_5184 : ∀ i, 5168 ≤ i → i < 5184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5168_5176 checked5176_5184

private theorem checked5152_5184 : ∀ i, 5152 ≤ i → i < 5184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5152_5168 checked5168_5184

private theorem checked5120_5184 : ∀ i, 5120 ≤ i → i < 5184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5120_5152 checked5152_5184

set_option maxHeartbeats 2000000 in
private theorem checked5184_5192 : ∀ i, 5184 ≤ i → i < 5192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5184) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5192_5200 : ∀ i, 5192 ≤ i → i < 5200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5192) (count := 8) (by decide +kernel)

private theorem checked5184_5200 : ∀ i, 5184 ≤ i → i < 5200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5184_5192 checked5192_5200

set_option maxHeartbeats 2000000 in
private theorem checked5200_5208 : ∀ i, 5200 ≤ i → i < 5208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5200) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5208_5216 : ∀ i, 5208 ≤ i → i < 5216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5208) (count := 8) (by decide +kernel)

private theorem checked5200_5216 : ∀ i, 5200 ≤ i → i < 5216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5200_5208 checked5208_5216

private theorem checked5184_5216 : ∀ i, 5184 ≤ i → i < 5216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5184_5200 checked5200_5216

set_option maxHeartbeats 2000000 in
private theorem checked5216_5224 : ∀ i, 5216 ≤ i → i < 5224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5224_5232 : ∀ i, 5224 ≤ i → i < 5232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5224) (count := 8) (by decide +kernel)

private theorem checked5216_5232 : ∀ i, 5216 ≤ i → i < 5232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5216_5224 checked5224_5232

set_option maxHeartbeats 2000000 in
private theorem checked5232_5240 : ∀ i, 5232 ≤ i → i < 5240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5240_5248 : ∀ i, 5240 ≤ i → i < 5248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5240) (count := 8) (by decide +kernel)

private theorem checked5232_5248 : ∀ i, 5232 ≤ i → i < 5248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5232_5240 checked5240_5248

private theorem checked5216_5248 : ∀ i, 5216 ≤ i → i < 5248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5216_5232 checked5232_5248

private theorem checked5184_5248 : ∀ i, 5184 ≤ i → i < 5248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5184_5216 checked5216_5248

private theorem checked5120_5248 : ∀ i, 5120 ≤ i → i < 5248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5120_5184 checked5184_5248

set_option maxHeartbeats 2000000 in
private theorem checked5248_5256 : ∀ i, 5248 ≤ i → i < 5256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5256_5264 : ∀ i, 5256 ≤ i → i < 5264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5256) (count := 8) (by decide +kernel)

private theorem checked5248_5264 : ∀ i, 5248 ≤ i → i < 5264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5248_5256 checked5256_5264

set_option maxHeartbeats 2000000 in
private theorem checked5264_5272 : ∀ i, 5264 ≤ i → i < 5272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5272_5280 : ∀ i, 5272 ≤ i → i < 5280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5272) (count := 8) (by decide +kernel)

private theorem checked5264_5280 : ∀ i, 5264 ≤ i → i < 5280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5264_5272 checked5272_5280

private theorem checked5248_5280 : ∀ i, 5248 ≤ i → i < 5280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5248_5264 checked5264_5280

set_option maxHeartbeats 2000000 in
private theorem checked5280_5288 : ∀ i, 5280 ≤ i → i < 5288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5288_5296 : ∀ i, 5288 ≤ i → i < 5296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5288) (count := 8) (by decide +kernel)

private theorem checked5280_5296 : ∀ i, 5280 ≤ i → i < 5296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5280_5288 checked5288_5296

set_option maxHeartbeats 2000000 in
private theorem checked5296_5304 : ∀ i, 5296 ≤ i → i < 5304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5304_5312 : ∀ i, 5304 ≤ i → i < 5312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5304) (count := 8) (by decide +kernel)

private theorem checked5296_5312 : ∀ i, 5296 ≤ i → i < 5312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5296_5304 checked5304_5312

private theorem checked5280_5312 : ∀ i, 5280 ≤ i → i < 5312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5280_5296 checked5296_5312

private theorem checked5248_5312 : ∀ i, 5248 ≤ i → i < 5312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5248_5280 checked5280_5312

set_option maxHeartbeats 2000000 in
private theorem checked5312_5320 : ∀ i, 5312 ≤ i → i < 5320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5320_5328 : ∀ i, 5320 ≤ i → i < 5328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5320) (count := 8) (by decide +kernel)

private theorem checked5312_5328 : ∀ i, 5312 ≤ i → i < 5328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5312_5320 checked5320_5328

set_option maxHeartbeats 2000000 in
private theorem checked5328_5336 : ∀ i, 5328 ≤ i → i < 5336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5336_5344 : ∀ i, 5336 ≤ i → i < 5344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5336) (count := 8) (by decide +kernel)

private theorem checked5328_5344 : ∀ i, 5328 ≤ i → i < 5344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5328_5336 checked5336_5344

private theorem checked5312_5344 : ∀ i, 5312 ≤ i → i < 5344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5312_5328 checked5328_5344

set_option maxHeartbeats 2000000 in
private theorem checked5344_5352 : ∀ i, 5344 ≤ i → i < 5352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5352_5360 : ∀ i, 5352 ≤ i → i < 5360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5352) (count := 8) (by decide +kernel)

private theorem checked5344_5360 : ∀ i, 5344 ≤ i → i < 5360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5344_5352 checked5352_5360

set_option maxHeartbeats 2000000 in
private theorem checked5360_5368 : ∀ i, 5360 ≤ i → i < 5368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5368_5376 : ∀ i, 5368 ≤ i → i < 5376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5368) (count := 8) (by decide +kernel)

private theorem checked5360_5376 : ∀ i, 5360 ≤ i → i < 5376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5360_5368 checked5368_5376

private theorem checked5344_5376 : ∀ i, 5344 ≤ i → i < 5376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5344_5360 checked5360_5376

private theorem checked5312_5376 : ∀ i, 5312 ≤ i → i < 5376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5312_5344 checked5344_5376

private theorem checked5248_5376 : ∀ i, 5248 ≤ i → i < 5376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5248_5312 checked5312_5376

private theorem checked5120_5376 : ∀ i, 5120 ≤ i → i < 5376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5120_5248 checked5248_5376

end Part05120

namespace Part05376

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5376_5384 : ∀ i, 5376 ≤ i → i < 5384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5384_5392 : ∀ i, 5384 ≤ i → i < 5392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5384) (count := 8) (by decide +kernel)

private theorem checked5376_5392 : ∀ i, 5376 ≤ i → i < 5392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5376_5384 checked5384_5392

set_option maxHeartbeats 2000000 in
private theorem checked5392_5400 : ∀ i, 5392 ≤ i → i < 5400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5400_5408 : ∀ i, 5400 ≤ i → i < 5408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5400) (count := 8) (by decide +kernel)

private theorem checked5392_5408 : ∀ i, 5392 ≤ i → i < 5408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5392_5400 checked5400_5408

private theorem checked5376_5408 : ∀ i, 5376 ≤ i → i < 5408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5376_5392 checked5392_5408

set_option maxHeartbeats 2000000 in
private theorem checked5408_5416 : ∀ i, 5408 ≤ i → i < 5416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5416_5424 : ∀ i, 5416 ≤ i → i < 5424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5416) (count := 8) (by decide +kernel)

private theorem checked5408_5424 : ∀ i, 5408 ≤ i → i < 5424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5408_5416 checked5416_5424

set_option maxHeartbeats 2000000 in
private theorem checked5424_5432 : ∀ i, 5424 ≤ i → i < 5432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5432_5440 : ∀ i, 5432 ≤ i → i < 5440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5432) (count := 8) (by decide +kernel)

private theorem checked5424_5440 : ∀ i, 5424 ≤ i → i < 5440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5424_5432 checked5432_5440

private theorem checked5408_5440 : ∀ i, 5408 ≤ i → i < 5440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5408_5424 checked5424_5440

private theorem checked5376_5440 : ∀ i, 5376 ≤ i → i < 5440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5376_5408 checked5408_5440

set_option maxHeartbeats 2000000 in
private theorem checked5440_5448 : ∀ i, 5440 ≤ i → i < 5448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5448_5456 : ∀ i, 5448 ≤ i → i < 5456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5448) (count := 8) (by decide +kernel)

private theorem checked5440_5456 : ∀ i, 5440 ≤ i → i < 5456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5440_5448 checked5448_5456

set_option maxHeartbeats 2000000 in
private theorem checked5456_5464 : ∀ i, 5456 ≤ i → i < 5464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5464_5472 : ∀ i, 5464 ≤ i → i < 5472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5464) (count := 8) (by decide +kernel)

private theorem checked5456_5472 : ∀ i, 5456 ≤ i → i < 5472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5456_5464 checked5464_5472

private theorem checked5440_5472 : ∀ i, 5440 ≤ i → i < 5472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5440_5456 checked5456_5472

set_option maxHeartbeats 2000000 in
private theorem checked5472_5480 : ∀ i, 5472 ≤ i → i < 5480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5480_5488 : ∀ i, 5480 ≤ i → i < 5488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5480) (count := 8) (by decide +kernel)

private theorem checked5472_5488 : ∀ i, 5472 ≤ i → i < 5488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5472_5480 checked5480_5488

set_option maxHeartbeats 2000000 in
private theorem checked5488_5496 : ∀ i, 5488 ≤ i → i < 5496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5496_5504 : ∀ i, 5496 ≤ i → i < 5504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5496) (count := 8) (by decide +kernel)

private theorem checked5488_5504 : ∀ i, 5488 ≤ i → i < 5504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5488_5496 checked5496_5504

private theorem checked5472_5504 : ∀ i, 5472 ≤ i → i < 5504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5472_5488 checked5488_5504

private theorem checked5440_5504 : ∀ i, 5440 ≤ i → i < 5504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5440_5472 checked5472_5504

private theorem checked5376_5504 : ∀ i, 5376 ≤ i → i < 5504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5376_5440 checked5440_5504

set_option maxHeartbeats 2000000 in
private theorem checked5504_5512 : ∀ i, 5504 ≤ i → i < 5512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5512_5520 : ∀ i, 5512 ≤ i → i < 5520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5512) (count := 8) (by decide +kernel)

private theorem checked5504_5520 : ∀ i, 5504 ≤ i → i < 5520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5504_5512 checked5512_5520

set_option maxHeartbeats 2000000 in
private theorem checked5520_5528 : ∀ i, 5520 ≤ i → i < 5528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5528_5536 : ∀ i, 5528 ≤ i → i < 5536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5528) (count := 8) (by decide +kernel)

private theorem checked5520_5536 : ∀ i, 5520 ≤ i → i < 5536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5520_5528 checked5528_5536

private theorem checked5504_5536 : ∀ i, 5504 ≤ i → i < 5536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5504_5520 checked5520_5536

set_option maxHeartbeats 2000000 in
private theorem checked5536_5544 : ∀ i, 5536 ≤ i → i < 5544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5544_5552 : ∀ i, 5544 ≤ i → i < 5552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5544) (count := 8) (by decide +kernel)

private theorem checked5536_5552 : ∀ i, 5536 ≤ i → i < 5552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5536_5544 checked5544_5552

set_option maxHeartbeats 2000000 in
private theorem checked5552_5560 : ∀ i, 5552 ≤ i → i < 5560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5560_5568 : ∀ i, 5560 ≤ i → i < 5568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5560) (count := 8) (by decide +kernel)

private theorem checked5552_5568 : ∀ i, 5552 ≤ i → i < 5568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5552_5560 checked5560_5568

private theorem checked5536_5568 : ∀ i, 5536 ≤ i → i < 5568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5536_5552 checked5552_5568

private theorem checked5504_5568 : ∀ i, 5504 ≤ i → i < 5568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5504_5536 checked5536_5568

set_option maxHeartbeats 2000000 in
private theorem checked5568_5576 : ∀ i, 5568 ≤ i → i < 5576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5576_5584 : ∀ i, 5576 ≤ i → i < 5584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5576) (count := 8) (by decide +kernel)

private theorem checked5568_5584 : ∀ i, 5568 ≤ i → i < 5584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5568_5576 checked5576_5584

set_option maxHeartbeats 2000000 in
private theorem checked5584_5592 : ∀ i, 5584 ≤ i → i < 5592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5592_5600 : ∀ i, 5592 ≤ i → i < 5600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5592) (count := 8) (by decide +kernel)

private theorem checked5584_5600 : ∀ i, 5584 ≤ i → i < 5600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5584_5592 checked5592_5600

private theorem checked5568_5600 : ∀ i, 5568 ≤ i → i < 5600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5568_5584 checked5584_5600

set_option maxHeartbeats 2000000 in
private theorem checked5600_5608 : ∀ i, 5600 ≤ i → i < 5608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5608_5616 : ∀ i, 5608 ≤ i → i < 5616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5608) (count := 8) (by decide +kernel)

private theorem checked5600_5616 : ∀ i, 5600 ≤ i → i < 5616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5600_5608 checked5608_5616

set_option maxHeartbeats 2000000 in
private theorem checked5616_5624 : ∀ i, 5616 ≤ i → i < 5624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5624_5632 : ∀ i, 5624 ≤ i → i < 5632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5624) (count := 8) (by decide +kernel)

private theorem checked5616_5632 : ∀ i, 5616 ≤ i → i < 5632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5616_5624 checked5624_5632

private theorem checked5600_5632 : ∀ i, 5600 ≤ i → i < 5632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5600_5616 checked5616_5632

private theorem checked5568_5632 : ∀ i, 5568 ≤ i → i < 5632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5568_5600 checked5600_5632

private theorem checked5504_5632 : ∀ i, 5504 ≤ i → i < 5632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5504_5568 checked5568_5632

private theorem checked5376_5632 : ∀ i, 5376 ≤ i → i < 5632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5376_5504 checked5504_5632

end Part05376

namespace Part05632

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5632_5640 : ∀ i, 5632 ≤ i → i < 5640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5640_5648 : ∀ i, 5640 ≤ i → i < 5648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5640) (count := 8) (by decide +kernel)

private theorem checked5632_5648 : ∀ i, 5632 ≤ i → i < 5648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5632_5640 checked5640_5648

set_option maxHeartbeats 2000000 in
private theorem checked5648_5656 : ∀ i, 5648 ≤ i → i < 5656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5656_5664 : ∀ i, 5656 ≤ i → i < 5664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5656) (count := 8) (by decide +kernel)

private theorem checked5648_5664 : ∀ i, 5648 ≤ i → i < 5664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5648_5656 checked5656_5664

private theorem checked5632_5664 : ∀ i, 5632 ≤ i → i < 5664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5632_5648 checked5648_5664

set_option maxHeartbeats 2000000 in
private theorem checked5664_5672 : ∀ i, 5664 ≤ i → i < 5672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5672_5680 : ∀ i, 5672 ≤ i → i < 5680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5672) (count := 8) (by decide +kernel)

private theorem checked5664_5680 : ∀ i, 5664 ≤ i → i < 5680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5664_5672 checked5672_5680

set_option maxHeartbeats 2000000 in
private theorem checked5680_5688 : ∀ i, 5680 ≤ i → i < 5688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5688_5696 : ∀ i, 5688 ≤ i → i < 5696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5688) (count := 8) (by decide +kernel)

private theorem checked5680_5696 : ∀ i, 5680 ≤ i → i < 5696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5680_5688 checked5688_5696

private theorem checked5664_5696 : ∀ i, 5664 ≤ i → i < 5696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5664_5680 checked5680_5696

private theorem checked5632_5696 : ∀ i, 5632 ≤ i → i < 5696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5632_5664 checked5664_5696

set_option maxHeartbeats 2000000 in
private theorem checked5696_5704 : ∀ i, 5696 ≤ i → i < 5704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5704_5712 : ∀ i, 5704 ≤ i → i < 5712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5704) (count := 8) (by decide +kernel)

private theorem checked5696_5712 : ∀ i, 5696 ≤ i → i < 5712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5696_5704 checked5704_5712

set_option maxHeartbeats 2000000 in
private theorem checked5712_5720 : ∀ i, 5712 ≤ i → i < 5720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5720_5728 : ∀ i, 5720 ≤ i → i < 5728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5720) (count := 8) (by decide +kernel)

private theorem checked5712_5728 : ∀ i, 5712 ≤ i → i < 5728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5712_5720 checked5720_5728

private theorem checked5696_5728 : ∀ i, 5696 ≤ i → i < 5728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5696_5712 checked5712_5728

set_option maxHeartbeats 2000000 in
private theorem checked5728_5736 : ∀ i, 5728 ≤ i → i < 5736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5736_5744 : ∀ i, 5736 ≤ i → i < 5744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5736) (count := 8) (by decide +kernel)

private theorem checked5728_5744 : ∀ i, 5728 ≤ i → i < 5744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5728_5736 checked5736_5744

set_option maxHeartbeats 2000000 in
private theorem checked5744_5752 : ∀ i, 5744 ≤ i → i < 5752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5752_5760 : ∀ i, 5752 ≤ i → i < 5760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5752) (count := 8) (by decide +kernel)

private theorem checked5744_5760 : ∀ i, 5744 ≤ i → i < 5760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5744_5752 checked5752_5760

private theorem checked5728_5760 : ∀ i, 5728 ≤ i → i < 5760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5728_5744 checked5744_5760

private theorem checked5696_5760 : ∀ i, 5696 ≤ i → i < 5760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5696_5728 checked5728_5760

private theorem checked5632_5760 : ∀ i, 5632 ≤ i → i < 5760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5632_5696 checked5696_5760

set_option maxHeartbeats 2000000 in
private theorem checked5760_5768 : ∀ i, 5760 ≤ i → i < 5768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5768_5776 : ∀ i, 5768 ≤ i → i < 5776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5768) (count := 8) (by decide +kernel)

private theorem checked5760_5776 : ∀ i, 5760 ≤ i → i < 5776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5760_5768 checked5768_5776

set_option maxHeartbeats 2000000 in
private theorem checked5776_5784 : ∀ i, 5776 ≤ i → i < 5784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5784_5792 : ∀ i, 5784 ≤ i → i < 5792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5784) (count := 8) (by decide +kernel)

private theorem checked5776_5792 : ∀ i, 5776 ≤ i → i < 5792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5776_5784 checked5784_5792

private theorem checked5760_5792 : ∀ i, 5760 ≤ i → i < 5792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5760_5776 checked5776_5792

set_option maxHeartbeats 2000000 in
private theorem checked5792_5800 : ∀ i, 5792 ≤ i → i < 5800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5800_5808 : ∀ i, 5800 ≤ i → i < 5808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5800) (count := 8) (by decide +kernel)

private theorem checked5792_5808 : ∀ i, 5792 ≤ i → i < 5808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5792_5800 checked5800_5808

set_option maxHeartbeats 2000000 in
private theorem checked5808_5816 : ∀ i, 5808 ≤ i → i < 5816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5816_5824 : ∀ i, 5816 ≤ i → i < 5824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5816) (count := 8) (by decide +kernel)

private theorem checked5808_5824 : ∀ i, 5808 ≤ i → i < 5824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5808_5816 checked5816_5824

private theorem checked5792_5824 : ∀ i, 5792 ≤ i → i < 5824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5792_5808 checked5808_5824

private theorem checked5760_5824 : ∀ i, 5760 ≤ i → i < 5824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5760_5792 checked5792_5824

set_option maxHeartbeats 2000000 in
private theorem checked5824_5832 : ∀ i, 5824 ≤ i → i < 5832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5832_5840 : ∀ i, 5832 ≤ i → i < 5840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5832) (count := 8) (by decide +kernel)

private theorem checked5824_5840 : ∀ i, 5824 ≤ i → i < 5840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5824_5832 checked5832_5840

set_option maxHeartbeats 2000000 in
private theorem checked5840_5848 : ∀ i, 5840 ≤ i → i < 5848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5848_5856 : ∀ i, 5848 ≤ i → i < 5856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5848) (count := 8) (by decide +kernel)

private theorem checked5840_5856 : ∀ i, 5840 ≤ i → i < 5856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5840_5848 checked5848_5856

private theorem checked5824_5856 : ∀ i, 5824 ≤ i → i < 5856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5824_5840 checked5840_5856

set_option maxHeartbeats 2000000 in
private theorem checked5856_5864 : ∀ i, 5856 ≤ i → i < 5864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5864_5872 : ∀ i, 5864 ≤ i → i < 5872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5864) (count := 8) (by decide +kernel)

private theorem checked5856_5872 : ∀ i, 5856 ≤ i → i < 5872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5856_5864 checked5864_5872

set_option maxHeartbeats 2000000 in
private theorem checked5872_5880 : ∀ i, 5872 ≤ i → i < 5880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5880_5888 : ∀ i, 5880 ≤ i → i < 5888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5880) (count := 8) (by decide +kernel)

private theorem checked5872_5888 : ∀ i, 5872 ≤ i → i < 5888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5872_5880 checked5880_5888

private theorem checked5856_5888 : ∀ i, 5856 ≤ i → i < 5888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5856_5872 checked5872_5888

private theorem checked5824_5888 : ∀ i, 5824 ≤ i → i < 5888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5824_5856 checked5856_5888

private theorem checked5760_5888 : ∀ i, 5760 ≤ i → i < 5888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5760_5824 checked5824_5888

private theorem checked5632_5888 : ∀ i, 5632 ≤ i → i < 5888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5632_5760 checked5760_5888

end Part05632

namespace Part05888

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5888_5896 : ∀ i, 5888 ≤ i → i < 5896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5896_5904 : ∀ i, 5896 ≤ i → i < 5904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5896) (count := 8) (by decide +kernel)

private theorem checked5888_5904 : ∀ i, 5888 ≤ i → i < 5904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5888_5896 checked5896_5904

set_option maxHeartbeats 2000000 in
private theorem checked5904_5912 : ∀ i, 5904 ≤ i → i < 5912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5912_5920 : ∀ i, 5912 ≤ i → i < 5920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5912) (count := 8) (by decide +kernel)

private theorem checked5904_5920 : ∀ i, 5904 ≤ i → i < 5920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5904_5912 checked5912_5920

private theorem checked5888_5920 : ∀ i, 5888 ≤ i → i < 5920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5888_5904 checked5904_5920

set_option maxHeartbeats 2000000 in
private theorem checked5920_5928 : ∀ i, 5920 ≤ i → i < 5928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5928_5936 : ∀ i, 5928 ≤ i → i < 5936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5928) (count := 8) (by decide +kernel)

private theorem checked5920_5936 : ∀ i, 5920 ≤ i → i < 5936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5920_5928 checked5928_5936

set_option maxHeartbeats 2000000 in
private theorem checked5936_5944 : ∀ i, 5936 ≤ i → i < 5944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5944_5952 : ∀ i, 5944 ≤ i → i < 5952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5944) (count := 8) (by decide +kernel)

private theorem checked5936_5952 : ∀ i, 5936 ≤ i → i < 5952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5936_5944 checked5944_5952

private theorem checked5920_5952 : ∀ i, 5920 ≤ i → i < 5952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5920_5936 checked5936_5952

private theorem checked5888_5952 : ∀ i, 5888 ≤ i → i < 5952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5888_5920 checked5920_5952

set_option maxHeartbeats 2000000 in
private theorem checked5952_5960 : ∀ i, 5952 ≤ i → i < 5960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5960_5968 : ∀ i, 5960 ≤ i → i < 5968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5960) (count := 8) (by decide +kernel)

private theorem checked5952_5968 : ∀ i, 5952 ≤ i → i < 5968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5952_5960 checked5960_5968

set_option maxHeartbeats 2000000 in
private theorem checked5968_5976 : ∀ i, 5968 ≤ i → i < 5976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5976_5984 : ∀ i, 5976 ≤ i → i < 5984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5976) (count := 8) (by decide +kernel)

private theorem checked5968_5984 : ∀ i, 5968 ≤ i → i < 5984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5968_5976 checked5976_5984

private theorem checked5952_5984 : ∀ i, 5952 ≤ i → i < 5984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5952_5968 checked5968_5984

set_option maxHeartbeats 2000000 in
private theorem checked5984_5992 : ∀ i, 5984 ≤ i → i < 5992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked5992_6000 : ∀ i, 5992 ≤ i → i < 6000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 5992) (count := 8) (by decide +kernel)

private theorem checked5984_6000 : ∀ i, 5984 ≤ i → i < 6000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5984_5992 checked5992_6000

set_option maxHeartbeats 2000000 in
private theorem checked6000_6008 : ∀ i, 6000 ≤ i → i < 6008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked6008_6016 : ∀ i, 6008 ≤ i → i < 6016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6008) (count := 8) (by decide +kernel)

private theorem checked6000_6016 : ∀ i, 6000 ≤ i → i < 6016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6000_6008 checked6008_6016

private theorem checked5984_6016 : ∀ i, 5984 ≤ i → i < 6016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5984_6000 checked6000_6016

private theorem checked5952_6016 : ∀ i, 5952 ≤ i → i < 6016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5952_5984 checked5984_6016

private theorem checked5888_6016 : ∀ i, 5888 ≤ i → i < 6016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5888_5952 checked5952_6016

set_option maxHeartbeats 2000000 in
private theorem checked6016_6024 : ∀ i, 6016 ≤ i → i < 6024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked6024_6032 : ∀ i, 6024 ≤ i → i < 6032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6024) (count := 8) (by decide +kernel)

private theorem checked6016_6032 : ∀ i, 6016 ≤ i → i < 6032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6016_6024 checked6024_6032

set_option maxHeartbeats 2000000 in
private theorem checked6032_6040 : ∀ i, 6032 ≤ i → i < 6040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked6040_6048 : ∀ i, 6040 ≤ i → i < 6048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6040) (count := 8) (by decide +kernel)

private theorem checked6032_6048 : ∀ i, 6032 ≤ i → i < 6048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6032_6040 checked6040_6048

private theorem checked6016_6048 : ∀ i, 6016 ≤ i → i < 6048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6016_6032 checked6032_6048

set_option maxHeartbeats 2000000 in
private theorem checked6048_6056 : ∀ i, 6048 ≤ i → i < 6056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked6056_6064 : ∀ i, 6056 ≤ i → i < 6064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6056) (count := 8) (by decide +kernel)

private theorem checked6048_6064 : ∀ i, 6048 ≤ i → i < 6064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6048_6056 checked6056_6064

set_option maxHeartbeats 2000000 in
private theorem checked6064_6072 : ∀ i, 6064 ≤ i → i < 6072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked6072_6080 : ∀ i, 6072 ≤ i → i < 6080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6072) (count := 8) (by decide +kernel)

private theorem checked6064_6080 : ∀ i, 6064 ≤ i → i < 6080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6064_6072 checked6072_6080

private theorem checked6048_6080 : ∀ i, 6048 ≤ i → i < 6080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6048_6064 checked6064_6080

private theorem checked6016_6080 : ∀ i, 6016 ≤ i → i < 6080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6016_6048 checked6048_6080

set_option maxHeartbeats 2000000 in
private theorem checked6080_6088 : ∀ i, 6080 ≤ i → i < 6088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked6088_6096 : ∀ i, 6088 ≤ i → i < 6096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6088) (count := 8) (by decide +kernel)

private theorem checked6080_6096 : ∀ i, 6080 ≤ i → i < 6096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6080_6088 checked6088_6096

set_option maxHeartbeats 2000000 in
private theorem checked6096_6104 : ∀ i, 6096 ≤ i → i < 6104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked6104_6112 : ∀ i, 6104 ≤ i → i < 6112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6104) (count := 8) (by decide +kernel)

private theorem checked6096_6112 : ∀ i, 6096 ≤ i → i < 6112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6096_6104 checked6104_6112

private theorem checked6080_6112 : ∀ i, 6080 ≤ i → i < 6112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6080_6096 checked6096_6112

set_option maxHeartbeats 2000000 in
private theorem checked6112_6120 : ∀ i, 6112 ≤ i → i < 6120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked6120_6128 : ∀ i, 6120 ≤ i → i < 6128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6120) (count := 8) (by decide +kernel)

private theorem checked6112_6128 : ∀ i, 6112 ≤ i → i < 6128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6112_6120 checked6120_6128

set_option maxHeartbeats 2000000 in
private theorem checked6128_6136 : ∀ i, 6128 ≤ i → i < 6136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked6136_6144 : ∀ i, 6136 ≤ i → i < 6144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6136) (count := 8) (by decide +kernel)

private theorem checked6128_6144 : ∀ i, 6128 ≤ i → i < 6144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6128_6136 checked6136_6144

private theorem checked6112_6144 : ∀ i, 6112 ≤ i → i < 6144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6112_6128 checked6128_6144

private theorem checked6080_6144 : ∀ i, 6080 ≤ i → i < 6144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6080_6112 checked6112_6144

private theorem checked6016_6144 : ∀ i, 6016 ≤ i → i < 6144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6016_6080 checked6080_6144

private theorem checked5888_6144 : ∀ i, 5888 ≤ i → i < 6144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked5888_6016 checked6016_6144

end Part05888

theorem checked (i : Nat) (lo : 5120 ≤ i) (hi : i < 6144) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split Part05120.checked5120_5376
  Part05376.checked5376_5632)
  (replay_split Part05632.checked5632_5888
  Part05888.checked5888_6144)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From05120
