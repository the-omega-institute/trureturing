/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns10From08192
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 8192 through 10239. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From08192

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part08192

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked8192_8200 : ∀ i, 8192 ≤ i → i < 8200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8200_8208 : ∀ i, 8200 ≤ i → i < 8208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8200) (count := 8) rfl

private theorem checked8192_8208 : ∀ i, 8192 ≤ i → i < 8208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8192_8200 checked8200_8208

set_option maxHeartbeats 2000000 in
private theorem checked8208_8216 : ∀ i, 8208 ≤ i → i < 8216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8216_8224 : ∀ i, 8216 ≤ i → i < 8224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8216) (count := 8) rfl

private theorem checked8208_8224 : ∀ i, 8208 ≤ i → i < 8224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8208_8216 checked8216_8224

private theorem checked8192_8224 : ∀ i, 8192 ≤ i → i < 8224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8192_8208 checked8208_8224

set_option maxHeartbeats 2000000 in
private theorem checked8224_8232 : ∀ i, 8224 ≤ i → i < 8232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8232_8240 : ∀ i, 8232 ≤ i → i < 8240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8232) (count := 8) rfl

private theorem checked8224_8240 : ∀ i, 8224 ≤ i → i < 8240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8224_8232 checked8232_8240

set_option maxHeartbeats 2000000 in
private theorem checked8240_8248 : ∀ i, 8240 ≤ i → i < 8248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8248_8256 : ∀ i, 8248 ≤ i → i < 8256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8248) (count := 8) rfl

private theorem checked8240_8256 : ∀ i, 8240 ≤ i → i < 8256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8240_8248 checked8248_8256

private theorem checked8224_8256 : ∀ i, 8224 ≤ i → i < 8256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8224_8240 checked8240_8256

private theorem checked8192_8256 : ∀ i, 8192 ≤ i → i < 8256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8192_8224 checked8224_8256

set_option maxHeartbeats 2000000 in
private theorem checked8256_8264 : ∀ i, 8256 ≤ i → i < 8264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8264_8272 : ∀ i, 8264 ≤ i → i < 8272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8264) (count := 8) rfl

private theorem checked8256_8272 : ∀ i, 8256 ≤ i → i < 8272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8256_8264 checked8264_8272

set_option maxHeartbeats 2000000 in
private theorem checked8272_8280 : ∀ i, 8272 ≤ i → i < 8280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8280_8288 : ∀ i, 8280 ≤ i → i < 8288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8280) (count := 8) rfl

private theorem checked8272_8288 : ∀ i, 8272 ≤ i → i < 8288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8272_8280 checked8280_8288

private theorem checked8256_8288 : ∀ i, 8256 ≤ i → i < 8288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8256_8272 checked8272_8288

set_option maxHeartbeats 2000000 in
private theorem checked8288_8296 : ∀ i, 8288 ≤ i → i < 8296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8296_8304 : ∀ i, 8296 ≤ i → i < 8304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8296) (count := 8) rfl

private theorem checked8288_8304 : ∀ i, 8288 ≤ i → i < 8304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8288_8296 checked8296_8304

set_option maxHeartbeats 2000000 in
private theorem checked8304_8312 : ∀ i, 8304 ≤ i → i < 8312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8312_8320 : ∀ i, 8312 ≤ i → i < 8320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8312) (count := 8) rfl

private theorem checked8304_8320 : ∀ i, 8304 ≤ i → i < 8320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8304_8312 checked8312_8320

private theorem checked8288_8320 : ∀ i, 8288 ≤ i → i < 8320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8288_8304 checked8304_8320

private theorem checked8256_8320 : ∀ i, 8256 ≤ i → i < 8320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8256_8288 checked8288_8320

private theorem checked8192_8320 : ∀ i, 8192 ≤ i → i < 8320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8192_8256 checked8256_8320

set_option maxHeartbeats 2000000 in
private theorem checked8320_8328 : ∀ i, 8320 ≤ i → i < 8328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8328_8336 : ∀ i, 8328 ≤ i → i < 8336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8328) (count := 8) rfl

private theorem checked8320_8336 : ∀ i, 8320 ≤ i → i < 8336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8320_8328 checked8328_8336

set_option maxHeartbeats 2000000 in
private theorem checked8336_8344 : ∀ i, 8336 ≤ i → i < 8344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8344_8352 : ∀ i, 8344 ≤ i → i < 8352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8344) (count := 8) rfl

private theorem checked8336_8352 : ∀ i, 8336 ≤ i → i < 8352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8336_8344 checked8344_8352

private theorem checked8320_8352 : ∀ i, 8320 ≤ i → i < 8352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8320_8336 checked8336_8352

set_option maxHeartbeats 2000000 in
private theorem checked8352_8360 : ∀ i, 8352 ≤ i → i < 8360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8360_8368 : ∀ i, 8360 ≤ i → i < 8368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8360) (count := 8) rfl

private theorem checked8352_8368 : ∀ i, 8352 ≤ i → i < 8368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8352_8360 checked8360_8368

set_option maxHeartbeats 2000000 in
private theorem checked8368_8376 : ∀ i, 8368 ≤ i → i < 8376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8376_8384 : ∀ i, 8376 ≤ i → i < 8384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8376) (count := 8) rfl

private theorem checked8368_8384 : ∀ i, 8368 ≤ i → i < 8384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8368_8376 checked8376_8384

private theorem checked8352_8384 : ∀ i, 8352 ≤ i → i < 8384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8352_8368 checked8368_8384

private theorem checked8320_8384 : ∀ i, 8320 ≤ i → i < 8384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8320_8352 checked8352_8384

set_option maxHeartbeats 2000000 in
private theorem checked8384_8392 : ∀ i, 8384 ≤ i → i < 8392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8392_8400 : ∀ i, 8392 ≤ i → i < 8400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8392) (count := 8) rfl

private theorem checked8384_8400 : ∀ i, 8384 ≤ i → i < 8400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8384_8392 checked8392_8400

set_option maxHeartbeats 2000000 in
private theorem checked8400_8408 : ∀ i, 8400 ≤ i → i < 8408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8408_8416 : ∀ i, 8408 ≤ i → i < 8416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8408) (count := 8) rfl

private theorem checked8400_8416 : ∀ i, 8400 ≤ i → i < 8416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8400_8408 checked8408_8416

private theorem checked8384_8416 : ∀ i, 8384 ≤ i → i < 8416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8384_8400 checked8400_8416

set_option maxHeartbeats 2000000 in
private theorem checked8416_8424 : ∀ i, 8416 ≤ i → i < 8424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8424_8432 : ∀ i, 8424 ≤ i → i < 8432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8424) (count := 8) rfl

private theorem checked8416_8432 : ∀ i, 8416 ≤ i → i < 8432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8416_8424 checked8424_8432

set_option maxHeartbeats 2000000 in
private theorem checked8432_8440 : ∀ i, 8432 ≤ i → i < 8440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8440_8448 : ∀ i, 8440 ≤ i → i < 8448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8440) (count := 8) rfl

private theorem checked8432_8448 : ∀ i, 8432 ≤ i → i < 8448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8432_8440 checked8440_8448

private theorem checked8416_8448 : ∀ i, 8416 ≤ i → i < 8448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8416_8432 checked8432_8448

private theorem checked8384_8448 : ∀ i, 8384 ≤ i → i < 8448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8384_8416 checked8416_8448

private theorem checked8320_8448 : ∀ i, 8320 ≤ i → i < 8448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8320_8384 checked8384_8448

private theorem checked8192_8448 : ∀ i, 8192 ≤ i → i < 8448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8192_8320 checked8320_8448

end Part08192

namespace Part08448

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked8448_8456 : ∀ i, 8448 ≤ i → i < 8456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8456_8464 : ∀ i, 8456 ≤ i → i < 8464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8456) (count := 8) rfl

private theorem checked8448_8464 : ∀ i, 8448 ≤ i → i < 8464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8448_8456 checked8456_8464

set_option maxHeartbeats 2000000 in
private theorem checked8464_8472 : ∀ i, 8464 ≤ i → i < 8472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8472_8480 : ∀ i, 8472 ≤ i → i < 8480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8472) (count := 8) rfl

private theorem checked8464_8480 : ∀ i, 8464 ≤ i → i < 8480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8464_8472 checked8472_8480

private theorem checked8448_8480 : ∀ i, 8448 ≤ i → i < 8480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8448_8464 checked8464_8480

set_option maxHeartbeats 2000000 in
private theorem checked8480_8488 : ∀ i, 8480 ≤ i → i < 8488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8488_8496 : ∀ i, 8488 ≤ i → i < 8496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8488) (count := 8) rfl

private theorem checked8480_8496 : ∀ i, 8480 ≤ i → i < 8496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8480_8488 checked8488_8496

set_option maxHeartbeats 2000000 in
private theorem checked8496_8504 : ∀ i, 8496 ≤ i → i < 8504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8504_8512 : ∀ i, 8504 ≤ i → i < 8512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8504) (count := 8) rfl

private theorem checked8496_8512 : ∀ i, 8496 ≤ i → i < 8512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8496_8504 checked8504_8512

private theorem checked8480_8512 : ∀ i, 8480 ≤ i → i < 8512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8480_8496 checked8496_8512

private theorem checked8448_8512 : ∀ i, 8448 ≤ i → i < 8512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8448_8480 checked8480_8512

set_option maxHeartbeats 2000000 in
private theorem checked8512_8520 : ∀ i, 8512 ≤ i → i < 8520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8520_8528 : ∀ i, 8520 ≤ i → i < 8528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8520) (count := 8) rfl

private theorem checked8512_8528 : ∀ i, 8512 ≤ i → i < 8528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8512_8520 checked8520_8528

set_option maxHeartbeats 2000000 in
private theorem checked8528_8536 : ∀ i, 8528 ≤ i → i < 8536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8536_8544 : ∀ i, 8536 ≤ i → i < 8544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8536) (count := 8) rfl

private theorem checked8528_8544 : ∀ i, 8528 ≤ i → i < 8544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8528_8536 checked8536_8544

private theorem checked8512_8544 : ∀ i, 8512 ≤ i → i < 8544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8512_8528 checked8528_8544

set_option maxHeartbeats 2000000 in
private theorem checked8544_8552 : ∀ i, 8544 ≤ i → i < 8552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8552_8560 : ∀ i, 8552 ≤ i → i < 8560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8552) (count := 8) rfl

private theorem checked8544_8560 : ∀ i, 8544 ≤ i → i < 8560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8544_8552 checked8552_8560

set_option maxHeartbeats 2000000 in
private theorem checked8560_8568 : ∀ i, 8560 ≤ i → i < 8568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8568_8576 : ∀ i, 8568 ≤ i → i < 8576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8568) (count := 8) rfl

private theorem checked8560_8576 : ∀ i, 8560 ≤ i → i < 8576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8560_8568 checked8568_8576

private theorem checked8544_8576 : ∀ i, 8544 ≤ i → i < 8576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8544_8560 checked8560_8576

private theorem checked8512_8576 : ∀ i, 8512 ≤ i → i < 8576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8512_8544 checked8544_8576

private theorem checked8448_8576 : ∀ i, 8448 ≤ i → i < 8576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8448_8512 checked8512_8576

set_option maxHeartbeats 2000000 in
private theorem checked8576_8584 : ∀ i, 8576 ≤ i → i < 8584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8584_8592 : ∀ i, 8584 ≤ i → i < 8592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8584) (count := 8) rfl

private theorem checked8576_8592 : ∀ i, 8576 ≤ i → i < 8592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8576_8584 checked8584_8592

set_option maxHeartbeats 2000000 in
private theorem checked8592_8600 : ∀ i, 8592 ≤ i → i < 8600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8600_8608 : ∀ i, 8600 ≤ i → i < 8608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8600) (count := 8) rfl

private theorem checked8592_8608 : ∀ i, 8592 ≤ i → i < 8608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8592_8600 checked8600_8608

private theorem checked8576_8608 : ∀ i, 8576 ≤ i → i < 8608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8576_8592 checked8592_8608

set_option maxHeartbeats 2000000 in
private theorem checked8608_8616 : ∀ i, 8608 ≤ i → i < 8616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8616_8624 : ∀ i, 8616 ≤ i → i < 8624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8616) (count := 8) rfl

private theorem checked8608_8624 : ∀ i, 8608 ≤ i → i < 8624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8608_8616 checked8616_8624

set_option maxHeartbeats 2000000 in
private theorem checked8624_8632 : ∀ i, 8624 ≤ i → i < 8632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8632_8640 : ∀ i, 8632 ≤ i → i < 8640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8632) (count := 8) rfl

private theorem checked8624_8640 : ∀ i, 8624 ≤ i → i < 8640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8624_8632 checked8632_8640

private theorem checked8608_8640 : ∀ i, 8608 ≤ i → i < 8640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8608_8624 checked8624_8640

private theorem checked8576_8640 : ∀ i, 8576 ≤ i → i < 8640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8576_8608 checked8608_8640

set_option maxHeartbeats 2000000 in
private theorem checked8640_8648 : ∀ i, 8640 ≤ i → i < 8648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8648_8656 : ∀ i, 8648 ≤ i → i < 8656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8648) (count := 8) rfl

private theorem checked8640_8656 : ∀ i, 8640 ≤ i → i < 8656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8640_8648 checked8648_8656

set_option maxHeartbeats 2000000 in
private theorem checked8656_8664 : ∀ i, 8656 ≤ i → i < 8664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8664_8672 : ∀ i, 8664 ≤ i → i < 8672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8664) (count := 8) rfl

private theorem checked8656_8672 : ∀ i, 8656 ≤ i → i < 8672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8656_8664 checked8664_8672

private theorem checked8640_8672 : ∀ i, 8640 ≤ i → i < 8672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8640_8656 checked8656_8672

set_option maxHeartbeats 2000000 in
private theorem checked8672_8680 : ∀ i, 8672 ≤ i → i < 8680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8680_8688 : ∀ i, 8680 ≤ i → i < 8688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8680) (count := 8) rfl

private theorem checked8672_8688 : ∀ i, 8672 ≤ i → i < 8688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8672_8680 checked8680_8688

set_option maxHeartbeats 2000000 in
private theorem checked8688_8696 : ∀ i, 8688 ≤ i → i < 8696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8696_8704 : ∀ i, 8696 ≤ i → i < 8704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8696) (count := 8) rfl

private theorem checked8688_8704 : ∀ i, 8688 ≤ i → i < 8704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8688_8696 checked8696_8704

private theorem checked8672_8704 : ∀ i, 8672 ≤ i → i < 8704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8672_8688 checked8688_8704

private theorem checked8640_8704 : ∀ i, 8640 ≤ i → i < 8704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8640_8672 checked8672_8704

private theorem checked8576_8704 : ∀ i, 8576 ≤ i → i < 8704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8576_8640 checked8640_8704

private theorem checked8448_8704 : ∀ i, 8448 ≤ i → i < 8704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8448_8576 checked8576_8704

end Part08448

namespace Part08704

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked8704_8712 : ∀ i, 8704 ≤ i → i < 8712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8712_8720 : ∀ i, 8712 ≤ i → i < 8720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8712) (count := 8) rfl

private theorem checked8704_8720 : ∀ i, 8704 ≤ i → i < 8720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8704_8712 checked8712_8720

set_option maxHeartbeats 2000000 in
private theorem checked8720_8728 : ∀ i, 8720 ≤ i → i < 8728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8728_8736 : ∀ i, 8728 ≤ i → i < 8736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8728) (count := 8) rfl

private theorem checked8720_8736 : ∀ i, 8720 ≤ i → i < 8736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8720_8728 checked8728_8736

private theorem checked8704_8736 : ∀ i, 8704 ≤ i → i < 8736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8704_8720 checked8720_8736

set_option maxHeartbeats 2000000 in
private theorem checked8736_8744 : ∀ i, 8736 ≤ i → i < 8744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8744_8752 : ∀ i, 8744 ≤ i → i < 8752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8744) (count := 8) rfl

private theorem checked8736_8752 : ∀ i, 8736 ≤ i → i < 8752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8736_8744 checked8744_8752

set_option maxHeartbeats 2000000 in
private theorem checked8752_8760 : ∀ i, 8752 ≤ i → i < 8760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8760_8768 : ∀ i, 8760 ≤ i → i < 8768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8760) (count := 8) rfl

private theorem checked8752_8768 : ∀ i, 8752 ≤ i → i < 8768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8752_8760 checked8760_8768

private theorem checked8736_8768 : ∀ i, 8736 ≤ i → i < 8768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8736_8752 checked8752_8768

private theorem checked8704_8768 : ∀ i, 8704 ≤ i → i < 8768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8704_8736 checked8736_8768

set_option maxHeartbeats 2000000 in
private theorem checked8768_8776 : ∀ i, 8768 ≤ i → i < 8776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8776_8784 : ∀ i, 8776 ≤ i → i < 8784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8776) (count := 8) rfl

private theorem checked8768_8784 : ∀ i, 8768 ≤ i → i < 8784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8768_8776 checked8776_8784

set_option maxHeartbeats 2000000 in
private theorem checked8784_8792 : ∀ i, 8784 ≤ i → i < 8792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8792_8800 : ∀ i, 8792 ≤ i → i < 8800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8792) (count := 8) rfl

private theorem checked8784_8800 : ∀ i, 8784 ≤ i → i < 8800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8784_8792 checked8792_8800

private theorem checked8768_8800 : ∀ i, 8768 ≤ i → i < 8800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8768_8784 checked8784_8800

set_option maxHeartbeats 2000000 in
private theorem checked8800_8808 : ∀ i, 8800 ≤ i → i < 8808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8808_8816 : ∀ i, 8808 ≤ i → i < 8816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8808) (count := 8) rfl

private theorem checked8800_8816 : ∀ i, 8800 ≤ i → i < 8816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8800_8808 checked8808_8816

set_option maxHeartbeats 2000000 in
private theorem checked8816_8824 : ∀ i, 8816 ≤ i → i < 8824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8824_8832 : ∀ i, 8824 ≤ i → i < 8832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8824) (count := 8) rfl

private theorem checked8816_8832 : ∀ i, 8816 ≤ i → i < 8832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8816_8824 checked8824_8832

private theorem checked8800_8832 : ∀ i, 8800 ≤ i → i < 8832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8800_8816 checked8816_8832

private theorem checked8768_8832 : ∀ i, 8768 ≤ i → i < 8832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8768_8800 checked8800_8832

private theorem checked8704_8832 : ∀ i, 8704 ≤ i → i < 8832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8704_8768 checked8768_8832

set_option maxHeartbeats 2000000 in
private theorem checked8832_8840 : ∀ i, 8832 ≤ i → i < 8840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8840_8848 : ∀ i, 8840 ≤ i → i < 8848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8840) (count := 8) rfl

private theorem checked8832_8848 : ∀ i, 8832 ≤ i → i < 8848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8832_8840 checked8840_8848

set_option maxHeartbeats 2000000 in
private theorem checked8848_8856 : ∀ i, 8848 ≤ i → i < 8856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8856_8864 : ∀ i, 8856 ≤ i → i < 8864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8856) (count := 8) rfl

private theorem checked8848_8864 : ∀ i, 8848 ≤ i → i < 8864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8848_8856 checked8856_8864

private theorem checked8832_8864 : ∀ i, 8832 ≤ i → i < 8864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8832_8848 checked8848_8864

set_option maxHeartbeats 2000000 in
private theorem checked8864_8872 : ∀ i, 8864 ≤ i → i < 8872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8872_8880 : ∀ i, 8872 ≤ i → i < 8880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8872) (count := 8) rfl

private theorem checked8864_8880 : ∀ i, 8864 ≤ i → i < 8880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8864_8872 checked8872_8880

set_option maxHeartbeats 2000000 in
private theorem checked8880_8888 : ∀ i, 8880 ≤ i → i < 8888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8888_8896 : ∀ i, 8888 ≤ i → i < 8896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8888) (count := 8) rfl

private theorem checked8880_8896 : ∀ i, 8880 ≤ i → i < 8896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8880_8888 checked8888_8896

private theorem checked8864_8896 : ∀ i, 8864 ≤ i → i < 8896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8864_8880 checked8880_8896

private theorem checked8832_8896 : ∀ i, 8832 ≤ i → i < 8896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8832_8864 checked8864_8896

set_option maxHeartbeats 2000000 in
private theorem checked8896_8904 : ∀ i, 8896 ≤ i → i < 8904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8904_8912 : ∀ i, 8904 ≤ i → i < 8912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8904) (count := 8) rfl

private theorem checked8896_8912 : ∀ i, 8896 ≤ i → i < 8912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8896_8904 checked8904_8912

set_option maxHeartbeats 2000000 in
private theorem checked8912_8920 : ∀ i, 8912 ≤ i → i < 8920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8920_8928 : ∀ i, 8920 ≤ i → i < 8928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8920) (count := 8) rfl

private theorem checked8912_8928 : ∀ i, 8912 ≤ i → i < 8928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8912_8920 checked8920_8928

private theorem checked8896_8928 : ∀ i, 8896 ≤ i → i < 8928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8896_8912 checked8912_8928

set_option maxHeartbeats 2000000 in
private theorem checked8928_8936 : ∀ i, 8928 ≤ i → i < 8936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8936_8944 : ∀ i, 8936 ≤ i → i < 8944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8936) (count := 8) rfl

private theorem checked8928_8944 : ∀ i, 8928 ≤ i → i < 8944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8928_8936 checked8936_8944

set_option maxHeartbeats 2000000 in
private theorem checked8944_8952 : ∀ i, 8944 ≤ i → i < 8952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8952_8960 : ∀ i, 8952 ≤ i → i < 8960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8952) (count := 8) rfl

private theorem checked8944_8960 : ∀ i, 8944 ≤ i → i < 8960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8944_8952 checked8952_8960

private theorem checked8928_8960 : ∀ i, 8928 ≤ i → i < 8960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8928_8944 checked8944_8960

private theorem checked8896_8960 : ∀ i, 8896 ≤ i → i < 8960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8896_8928 checked8928_8960

private theorem checked8832_8960 : ∀ i, 8832 ≤ i → i < 8960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8832_8896 checked8896_8960

private theorem checked8704_8960 : ∀ i, 8704 ≤ i → i < 8960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8704_8832 checked8832_8960

end Part08704

namespace Part08960

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked8960_8968 : ∀ i, 8960 ≤ i → i < 8968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8968_8976 : ∀ i, 8968 ≤ i → i < 8976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8968) (count := 8) rfl

private theorem checked8960_8976 : ∀ i, 8960 ≤ i → i < 8976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8960_8968 checked8968_8976

set_option maxHeartbeats 2000000 in
private theorem checked8976_8984 : ∀ i, 8976 ≤ i → i < 8984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8984_8992 : ∀ i, 8984 ≤ i → i < 8992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8984) (count := 8) rfl

private theorem checked8976_8992 : ∀ i, 8976 ≤ i → i < 8992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8976_8984 checked8984_8992

private theorem checked8960_8992 : ∀ i, 8960 ≤ i → i < 8992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8960_8976 checked8976_8992

set_option maxHeartbeats 2000000 in
private theorem checked8992_9000 : ∀ i, 8992 ≤ i → i < 9000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9000_9008 : ∀ i, 9000 ≤ i → i < 9008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9000) (count := 8) rfl

private theorem checked8992_9008 : ∀ i, 8992 ≤ i → i < 9008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8992_9000 checked9000_9008

set_option maxHeartbeats 2000000 in
private theorem checked9008_9016 : ∀ i, 9008 ≤ i → i < 9016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9016_9024 : ∀ i, 9016 ≤ i → i < 9024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9016) (count := 8) rfl

private theorem checked9008_9024 : ∀ i, 9008 ≤ i → i < 9024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9008_9016 checked9016_9024

private theorem checked8992_9024 : ∀ i, 8992 ≤ i → i < 9024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8992_9008 checked9008_9024

private theorem checked8960_9024 : ∀ i, 8960 ≤ i → i < 9024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8960_8992 checked8992_9024

set_option maxHeartbeats 2000000 in
private theorem checked9024_9032 : ∀ i, 9024 ≤ i → i < 9032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9032_9040 : ∀ i, 9032 ≤ i → i < 9040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9032) (count := 8) rfl

private theorem checked9024_9040 : ∀ i, 9024 ≤ i → i < 9040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9024_9032 checked9032_9040

set_option maxHeartbeats 2000000 in
private theorem checked9040_9048 : ∀ i, 9040 ≤ i → i < 9048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9048_9056 : ∀ i, 9048 ≤ i → i < 9056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9048) (count := 8) rfl

private theorem checked9040_9056 : ∀ i, 9040 ≤ i → i < 9056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9040_9048 checked9048_9056

private theorem checked9024_9056 : ∀ i, 9024 ≤ i → i < 9056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9024_9040 checked9040_9056

set_option maxHeartbeats 2000000 in
private theorem checked9056_9064 : ∀ i, 9056 ≤ i → i < 9064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9064_9072 : ∀ i, 9064 ≤ i → i < 9072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9064) (count := 8) rfl

private theorem checked9056_9072 : ∀ i, 9056 ≤ i → i < 9072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9056_9064 checked9064_9072

set_option maxHeartbeats 2000000 in
private theorem checked9072_9080 : ∀ i, 9072 ≤ i → i < 9080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9080_9088 : ∀ i, 9080 ≤ i → i < 9088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9080) (count := 8) rfl

private theorem checked9072_9088 : ∀ i, 9072 ≤ i → i < 9088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9072_9080 checked9080_9088

private theorem checked9056_9088 : ∀ i, 9056 ≤ i → i < 9088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9056_9072 checked9072_9088

private theorem checked9024_9088 : ∀ i, 9024 ≤ i → i < 9088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9024_9056 checked9056_9088

private theorem checked8960_9088 : ∀ i, 8960 ≤ i → i < 9088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8960_9024 checked9024_9088

set_option maxHeartbeats 2000000 in
private theorem checked9088_9096 : ∀ i, 9088 ≤ i → i < 9096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9096_9104 : ∀ i, 9096 ≤ i → i < 9104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9096) (count := 8) rfl

private theorem checked9088_9104 : ∀ i, 9088 ≤ i → i < 9104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9088_9096 checked9096_9104

set_option maxHeartbeats 2000000 in
private theorem checked9104_9112 : ∀ i, 9104 ≤ i → i < 9112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9112_9120 : ∀ i, 9112 ≤ i → i < 9120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9112) (count := 8) rfl

private theorem checked9104_9120 : ∀ i, 9104 ≤ i → i < 9120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9104_9112 checked9112_9120

private theorem checked9088_9120 : ∀ i, 9088 ≤ i → i < 9120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9088_9104 checked9104_9120

set_option maxHeartbeats 2000000 in
private theorem checked9120_9128 : ∀ i, 9120 ≤ i → i < 9128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9128_9136 : ∀ i, 9128 ≤ i → i < 9136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9128) (count := 8) rfl

private theorem checked9120_9136 : ∀ i, 9120 ≤ i → i < 9136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9120_9128 checked9128_9136

set_option maxHeartbeats 2000000 in
private theorem checked9136_9144 : ∀ i, 9136 ≤ i → i < 9144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9144_9152 : ∀ i, 9144 ≤ i → i < 9152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9144) (count := 8) rfl

private theorem checked9136_9152 : ∀ i, 9136 ≤ i → i < 9152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9136_9144 checked9144_9152

private theorem checked9120_9152 : ∀ i, 9120 ≤ i → i < 9152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9120_9136 checked9136_9152

private theorem checked9088_9152 : ∀ i, 9088 ≤ i → i < 9152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9088_9120 checked9120_9152

set_option maxHeartbeats 2000000 in
private theorem checked9152_9160 : ∀ i, 9152 ≤ i → i < 9160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9160_9168 : ∀ i, 9160 ≤ i → i < 9168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9160) (count := 8) rfl

private theorem checked9152_9168 : ∀ i, 9152 ≤ i → i < 9168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9152_9160 checked9160_9168

set_option maxHeartbeats 2000000 in
private theorem checked9168_9176 : ∀ i, 9168 ≤ i → i < 9176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9176_9184 : ∀ i, 9176 ≤ i → i < 9184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9176) (count := 8) rfl

private theorem checked9168_9184 : ∀ i, 9168 ≤ i → i < 9184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9168_9176 checked9176_9184

private theorem checked9152_9184 : ∀ i, 9152 ≤ i → i < 9184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9152_9168 checked9168_9184

set_option maxHeartbeats 2000000 in
private theorem checked9184_9192 : ∀ i, 9184 ≤ i → i < 9192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9192_9200 : ∀ i, 9192 ≤ i → i < 9200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9192) (count := 8) rfl

private theorem checked9184_9200 : ∀ i, 9184 ≤ i → i < 9200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9184_9192 checked9192_9200

set_option maxHeartbeats 2000000 in
private theorem checked9200_9208 : ∀ i, 9200 ≤ i → i < 9208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9208_9216 : ∀ i, 9208 ≤ i → i < 9216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9208) (count := 8) rfl

private theorem checked9200_9216 : ∀ i, 9200 ≤ i → i < 9216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9200_9208 checked9208_9216

private theorem checked9184_9216 : ∀ i, 9184 ≤ i → i < 9216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9184_9200 checked9200_9216

private theorem checked9152_9216 : ∀ i, 9152 ≤ i → i < 9216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9152_9184 checked9184_9216

private theorem checked9088_9216 : ∀ i, 9088 ≤ i → i < 9216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9088_9152 checked9152_9216

private theorem checked8960_9216 : ∀ i, 8960 ≤ i → i < 9216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8960_9088 checked9088_9216

end Part08960

namespace Part09216

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9216_9224 : ∀ i, 9216 ≤ i → i < 9224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9224_9232 : ∀ i, 9224 ≤ i → i < 9232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9224) (count := 8) rfl

private theorem checked9216_9232 : ∀ i, 9216 ≤ i → i < 9232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9216_9224 checked9224_9232

set_option maxHeartbeats 2000000 in
private theorem checked9232_9240 : ∀ i, 9232 ≤ i → i < 9240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9240_9248 : ∀ i, 9240 ≤ i → i < 9248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9240) (count := 8) rfl

private theorem checked9232_9248 : ∀ i, 9232 ≤ i → i < 9248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9232_9240 checked9240_9248

private theorem checked9216_9248 : ∀ i, 9216 ≤ i → i < 9248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9216_9232 checked9232_9248

set_option maxHeartbeats 2000000 in
private theorem checked9248_9256 : ∀ i, 9248 ≤ i → i < 9256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9256_9264 : ∀ i, 9256 ≤ i → i < 9264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9256) (count := 8) rfl

private theorem checked9248_9264 : ∀ i, 9248 ≤ i → i < 9264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9248_9256 checked9256_9264

set_option maxHeartbeats 2000000 in
private theorem checked9264_9272 : ∀ i, 9264 ≤ i → i < 9272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9272_9280 : ∀ i, 9272 ≤ i → i < 9280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9272) (count := 8) rfl

private theorem checked9264_9280 : ∀ i, 9264 ≤ i → i < 9280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9264_9272 checked9272_9280

private theorem checked9248_9280 : ∀ i, 9248 ≤ i → i < 9280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9248_9264 checked9264_9280

private theorem checked9216_9280 : ∀ i, 9216 ≤ i → i < 9280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9216_9248 checked9248_9280

set_option maxHeartbeats 2000000 in
private theorem checked9280_9288 : ∀ i, 9280 ≤ i → i < 9288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9288_9296 : ∀ i, 9288 ≤ i → i < 9296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9288) (count := 8) rfl

private theorem checked9280_9296 : ∀ i, 9280 ≤ i → i < 9296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9280_9288 checked9288_9296

set_option maxHeartbeats 2000000 in
private theorem checked9296_9304 : ∀ i, 9296 ≤ i → i < 9304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9304_9312 : ∀ i, 9304 ≤ i → i < 9312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9304) (count := 8) rfl

private theorem checked9296_9312 : ∀ i, 9296 ≤ i → i < 9312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9296_9304 checked9304_9312

private theorem checked9280_9312 : ∀ i, 9280 ≤ i → i < 9312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9280_9296 checked9296_9312

set_option maxHeartbeats 2000000 in
private theorem checked9312_9320 : ∀ i, 9312 ≤ i → i < 9320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9320_9328 : ∀ i, 9320 ≤ i → i < 9328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9320) (count := 8) rfl

private theorem checked9312_9328 : ∀ i, 9312 ≤ i → i < 9328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9312_9320 checked9320_9328

set_option maxHeartbeats 2000000 in
private theorem checked9328_9336 : ∀ i, 9328 ≤ i → i < 9336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9336_9344 : ∀ i, 9336 ≤ i → i < 9344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9336) (count := 8) rfl

private theorem checked9328_9344 : ∀ i, 9328 ≤ i → i < 9344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9328_9336 checked9336_9344

private theorem checked9312_9344 : ∀ i, 9312 ≤ i → i < 9344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9312_9328 checked9328_9344

private theorem checked9280_9344 : ∀ i, 9280 ≤ i → i < 9344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9280_9312 checked9312_9344

private theorem checked9216_9344 : ∀ i, 9216 ≤ i → i < 9344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9216_9280 checked9280_9344

set_option maxHeartbeats 2000000 in
private theorem checked9344_9352 : ∀ i, 9344 ≤ i → i < 9352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9352_9360 : ∀ i, 9352 ≤ i → i < 9360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9352) (count := 8) rfl

private theorem checked9344_9360 : ∀ i, 9344 ≤ i → i < 9360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9344_9352 checked9352_9360

set_option maxHeartbeats 2000000 in
private theorem checked9360_9368 : ∀ i, 9360 ≤ i → i < 9368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9368_9376 : ∀ i, 9368 ≤ i → i < 9376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9368) (count := 8) rfl

private theorem checked9360_9376 : ∀ i, 9360 ≤ i → i < 9376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9360_9368 checked9368_9376

private theorem checked9344_9376 : ∀ i, 9344 ≤ i → i < 9376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9344_9360 checked9360_9376

set_option maxHeartbeats 2000000 in
private theorem checked9376_9384 : ∀ i, 9376 ≤ i → i < 9384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9384_9392 : ∀ i, 9384 ≤ i → i < 9392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9384) (count := 8) rfl

private theorem checked9376_9392 : ∀ i, 9376 ≤ i → i < 9392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9376_9384 checked9384_9392

set_option maxHeartbeats 2000000 in
private theorem checked9392_9400 : ∀ i, 9392 ≤ i → i < 9400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9400_9408 : ∀ i, 9400 ≤ i → i < 9408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9400) (count := 8) rfl

private theorem checked9392_9408 : ∀ i, 9392 ≤ i → i < 9408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9392_9400 checked9400_9408

private theorem checked9376_9408 : ∀ i, 9376 ≤ i → i < 9408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9376_9392 checked9392_9408

private theorem checked9344_9408 : ∀ i, 9344 ≤ i → i < 9408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9344_9376 checked9376_9408

set_option maxHeartbeats 2000000 in
private theorem checked9408_9416 : ∀ i, 9408 ≤ i → i < 9416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9416_9424 : ∀ i, 9416 ≤ i → i < 9424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9416) (count := 8) rfl

private theorem checked9408_9424 : ∀ i, 9408 ≤ i → i < 9424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9408_9416 checked9416_9424

set_option maxHeartbeats 2000000 in
private theorem checked9424_9432 : ∀ i, 9424 ≤ i → i < 9432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9432_9440 : ∀ i, 9432 ≤ i → i < 9440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9432) (count := 8) rfl

private theorem checked9424_9440 : ∀ i, 9424 ≤ i → i < 9440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9424_9432 checked9432_9440

private theorem checked9408_9440 : ∀ i, 9408 ≤ i → i < 9440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9408_9424 checked9424_9440

set_option maxHeartbeats 2000000 in
private theorem checked9440_9448 : ∀ i, 9440 ≤ i → i < 9448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9448_9456 : ∀ i, 9448 ≤ i → i < 9456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9448) (count := 8) rfl

private theorem checked9440_9456 : ∀ i, 9440 ≤ i → i < 9456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9440_9448 checked9448_9456

set_option maxHeartbeats 2000000 in
private theorem checked9456_9464 : ∀ i, 9456 ≤ i → i < 9464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9464_9472 : ∀ i, 9464 ≤ i → i < 9472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9464) (count := 8) rfl

private theorem checked9456_9472 : ∀ i, 9456 ≤ i → i < 9472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9456_9464 checked9464_9472

private theorem checked9440_9472 : ∀ i, 9440 ≤ i → i < 9472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9440_9456 checked9456_9472

private theorem checked9408_9472 : ∀ i, 9408 ≤ i → i < 9472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9408_9440 checked9440_9472

private theorem checked9344_9472 : ∀ i, 9344 ≤ i → i < 9472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9344_9408 checked9408_9472

private theorem checked9216_9472 : ∀ i, 9216 ≤ i → i < 9472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9216_9344 checked9344_9472

end Part09216

namespace Part09472

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9472_9480 : ∀ i, 9472 ≤ i → i < 9480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9480_9488 : ∀ i, 9480 ≤ i → i < 9488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9480) (count := 8) rfl

private theorem checked9472_9488 : ∀ i, 9472 ≤ i → i < 9488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9472_9480 checked9480_9488

set_option maxHeartbeats 2000000 in
private theorem checked9488_9496 : ∀ i, 9488 ≤ i → i < 9496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9496_9504 : ∀ i, 9496 ≤ i → i < 9504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9496) (count := 8) rfl

private theorem checked9488_9504 : ∀ i, 9488 ≤ i → i < 9504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9488_9496 checked9496_9504

private theorem checked9472_9504 : ∀ i, 9472 ≤ i → i < 9504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9472_9488 checked9488_9504

set_option maxHeartbeats 2000000 in
private theorem checked9504_9512 : ∀ i, 9504 ≤ i → i < 9512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9512_9520 : ∀ i, 9512 ≤ i → i < 9520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9512) (count := 8) rfl

private theorem checked9504_9520 : ∀ i, 9504 ≤ i → i < 9520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9504_9512 checked9512_9520

set_option maxHeartbeats 2000000 in
private theorem checked9520_9528 : ∀ i, 9520 ≤ i → i < 9528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9528_9536 : ∀ i, 9528 ≤ i → i < 9536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9528) (count := 8) rfl

private theorem checked9520_9536 : ∀ i, 9520 ≤ i → i < 9536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9520_9528 checked9528_9536

private theorem checked9504_9536 : ∀ i, 9504 ≤ i → i < 9536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9504_9520 checked9520_9536

private theorem checked9472_9536 : ∀ i, 9472 ≤ i → i < 9536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9472_9504 checked9504_9536

set_option maxHeartbeats 2000000 in
private theorem checked9536_9544 : ∀ i, 9536 ≤ i → i < 9544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9544_9552 : ∀ i, 9544 ≤ i → i < 9552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9544) (count := 8) rfl

private theorem checked9536_9552 : ∀ i, 9536 ≤ i → i < 9552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9536_9544 checked9544_9552

set_option maxHeartbeats 2000000 in
private theorem checked9552_9560 : ∀ i, 9552 ≤ i → i < 9560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9560_9568 : ∀ i, 9560 ≤ i → i < 9568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9560) (count := 8) rfl

private theorem checked9552_9568 : ∀ i, 9552 ≤ i → i < 9568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9552_9560 checked9560_9568

private theorem checked9536_9568 : ∀ i, 9536 ≤ i → i < 9568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9536_9552 checked9552_9568

set_option maxHeartbeats 2000000 in
private theorem checked9568_9576 : ∀ i, 9568 ≤ i → i < 9576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9576_9584 : ∀ i, 9576 ≤ i → i < 9584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9576) (count := 8) rfl

private theorem checked9568_9584 : ∀ i, 9568 ≤ i → i < 9584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9568_9576 checked9576_9584

set_option maxHeartbeats 2000000 in
private theorem checked9584_9592 : ∀ i, 9584 ≤ i → i < 9592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9592_9600 : ∀ i, 9592 ≤ i → i < 9600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9592) (count := 8) rfl

private theorem checked9584_9600 : ∀ i, 9584 ≤ i → i < 9600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9584_9592 checked9592_9600

private theorem checked9568_9600 : ∀ i, 9568 ≤ i → i < 9600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9568_9584 checked9584_9600

private theorem checked9536_9600 : ∀ i, 9536 ≤ i → i < 9600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9536_9568 checked9568_9600

private theorem checked9472_9600 : ∀ i, 9472 ≤ i → i < 9600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9472_9536 checked9536_9600

set_option maxHeartbeats 2000000 in
private theorem checked9600_9608 : ∀ i, 9600 ≤ i → i < 9608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9608_9616 : ∀ i, 9608 ≤ i → i < 9616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9608) (count := 8) rfl

private theorem checked9600_9616 : ∀ i, 9600 ≤ i → i < 9616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9600_9608 checked9608_9616

set_option maxHeartbeats 2000000 in
private theorem checked9616_9624 : ∀ i, 9616 ≤ i → i < 9624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9624_9632 : ∀ i, 9624 ≤ i → i < 9632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9624) (count := 8) rfl

private theorem checked9616_9632 : ∀ i, 9616 ≤ i → i < 9632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9616_9624 checked9624_9632

private theorem checked9600_9632 : ∀ i, 9600 ≤ i → i < 9632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9600_9616 checked9616_9632

set_option maxHeartbeats 2000000 in
private theorem checked9632_9640 : ∀ i, 9632 ≤ i → i < 9640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9640_9648 : ∀ i, 9640 ≤ i → i < 9648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9640) (count := 8) rfl

private theorem checked9632_9648 : ∀ i, 9632 ≤ i → i < 9648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9632_9640 checked9640_9648

set_option maxHeartbeats 2000000 in
private theorem checked9648_9656 : ∀ i, 9648 ≤ i → i < 9656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9656_9664 : ∀ i, 9656 ≤ i → i < 9664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9656) (count := 8) rfl

private theorem checked9648_9664 : ∀ i, 9648 ≤ i → i < 9664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9648_9656 checked9656_9664

private theorem checked9632_9664 : ∀ i, 9632 ≤ i → i < 9664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9632_9648 checked9648_9664

private theorem checked9600_9664 : ∀ i, 9600 ≤ i → i < 9664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9600_9632 checked9632_9664

set_option maxHeartbeats 2000000 in
private theorem checked9664_9672 : ∀ i, 9664 ≤ i → i < 9672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9672_9680 : ∀ i, 9672 ≤ i → i < 9680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9672) (count := 8) rfl

private theorem checked9664_9680 : ∀ i, 9664 ≤ i → i < 9680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9664_9672 checked9672_9680

set_option maxHeartbeats 2000000 in
private theorem checked9680_9688 : ∀ i, 9680 ≤ i → i < 9688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9688_9696 : ∀ i, 9688 ≤ i → i < 9696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9688) (count := 8) rfl

private theorem checked9680_9696 : ∀ i, 9680 ≤ i → i < 9696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9680_9688 checked9688_9696

private theorem checked9664_9696 : ∀ i, 9664 ≤ i → i < 9696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9664_9680 checked9680_9696

set_option maxHeartbeats 2000000 in
private theorem checked9696_9704 : ∀ i, 9696 ≤ i → i < 9704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9704_9712 : ∀ i, 9704 ≤ i → i < 9712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9704) (count := 8) rfl

private theorem checked9696_9712 : ∀ i, 9696 ≤ i → i < 9712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9696_9704 checked9704_9712

set_option maxHeartbeats 2000000 in
private theorem checked9712_9720 : ∀ i, 9712 ≤ i → i < 9720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9720_9728 : ∀ i, 9720 ≤ i → i < 9728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9720) (count := 8) rfl

private theorem checked9712_9728 : ∀ i, 9712 ≤ i → i < 9728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9712_9720 checked9720_9728

private theorem checked9696_9728 : ∀ i, 9696 ≤ i → i < 9728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9696_9712 checked9712_9728

private theorem checked9664_9728 : ∀ i, 9664 ≤ i → i < 9728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9664_9696 checked9696_9728

private theorem checked9600_9728 : ∀ i, 9600 ≤ i → i < 9728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9600_9664 checked9664_9728

private theorem checked9472_9728 : ∀ i, 9472 ≤ i → i < 9728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9472_9600 checked9600_9728

end Part09472

namespace Part09728

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9728_9736 : ∀ i, 9728 ≤ i → i < 9736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9736_9744 : ∀ i, 9736 ≤ i → i < 9744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9736) (count := 8) rfl

private theorem checked9728_9744 : ∀ i, 9728 ≤ i → i < 9744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9728_9736 checked9736_9744

set_option maxHeartbeats 2000000 in
private theorem checked9744_9752 : ∀ i, 9744 ≤ i → i < 9752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9752_9760 : ∀ i, 9752 ≤ i → i < 9760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9752) (count := 8) rfl

private theorem checked9744_9760 : ∀ i, 9744 ≤ i → i < 9760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9744_9752 checked9752_9760

private theorem checked9728_9760 : ∀ i, 9728 ≤ i → i < 9760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9728_9744 checked9744_9760

set_option maxHeartbeats 2000000 in
private theorem checked9760_9768 : ∀ i, 9760 ≤ i → i < 9768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9768_9776 : ∀ i, 9768 ≤ i → i < 9776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9768) (count := 8) rfl

private theorem checked9760_9776 : ∀ i, 9760 ≤ i → i < 9776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9760_9768 checked9768_9776

set_option maxHeartbeats 2000000 in
private theorem checked9776_9784 : ∀ i, 9776 ≤ i → i < 9784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9784_9792 : ∀ i, 9784 ≤ i → i < 9792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9784) (count := 8) rfl

private theorem checked9776_9792 : ∀ i, 9776 ≤ i → i < 9792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9776_9784 checked9784_9792

private theorem checked9760_9792 : ∀ i, 9760 ≤ i → i < 9792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9760_9776 checked9776_9792

private theorem checked9728_9792 : ∀ i, 9728 ≤ i → i < 9792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9728_9760 checked9760_9792

set_option maxHeartbeats 2000000 in
private theorem checked9792_9800 : ∀ i, 9792 ≤ i → i < 9800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9800_9808 : ∀ i, 9800 ≤ i → i < 9808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9800) (count := 8) rfl

private theorem checked9792_9808 : ∀ i, 9792 ≤ i → i < 9808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9792_9800 checked9800_9808

set_option maxHeartbeats 2000000 in
private theorem checked9808_9816 : ∀ i, 9808 ≤ i → i < 9816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9816_9824 : ∀ i, 9816 ≤ i → i < 9824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9816) (count := 8) rfl

private theorem checked9808_9824 : ∀ i, 9808 ≤ i → i < 9824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9808_9816 checked9816_9824

private theorem checked9792_9824 : ∀ i, 9792 ≤ i → i < 9824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9792_9808 checked9808_9824

set_option maxHeartbeats 2000000 in
private theorem checked9824_9832 : ∀ i, 9824 ≤ i → i < 9832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9832_9840 : ∀ i, 9832 ≤ i → i < 9840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9832) (count := 8) rfl

private theorem checked9824_9840 : ∀ i, 9824 ≤ i → i < 9840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9824_9832 checked9832_9840

set_option maxHeartbeats 2000000 in
private theorem checked9840_9848 : ∀ i, 9840 ≤ i → i < 9848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9848_9856 : ∀ i, 9848 ≤ i → i < 9856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9848) (count := 8) rfl

private theorem checked9840_9856 : ∀ i, 9840 ≤ i → i < 9856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9840_9848 checked9848_9856

private theorem checked9824_9856 : ∀ i, 9824 ≤ i → i < 9856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9824_9840 checked9840_9856

private theorem checked9792_9856 : ∀ i, 9792 ≤ i → i < 9856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9792_9824 checked9824_9856

private theorem checked9728_9856 : ∀ i, 9728 ≤ i → i < 9856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9728_9792 checked9792_9856

set_option maxHeartbeats 2000000 in
private theorem checked9856_9864 : ∀ i, 9856 ≤ i → i < 9864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9864_9872 : ∀ i, 9864 ≤ i → i < 9872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9864) (count := 8) rfl

private theorem checked9856_9872 : ∀ i, 9856 ≤ i → i < 9872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9856_9864 checked9864_9872

set_option maxHeartbeats 2000000 in
private theorem checked9872_9880 : ∀ i, 9872 ≤ i → i < 9880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9880_9888 : ∀ i, 9880 ≤ i → i < 9888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9880) (count := 8) rfl

private theorem checked9872_9888 : ∀ i, 9872 ≤ i → i < 9888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9872_9880 checked9880_9888

private theorem checked9856_9888 : ∀ i, 9856 ≤ i → i < 9888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9856_9872 checked9872_9888

set_option maxHeartbeats 2000000 in
private theorem checked9888_9896 : ∀ i, 9888 ≤ i → i < 9896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9896_9904 : ∀ i, 9896 ≤ i → i < 9904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9896) (count := 8) rfl

private theorem checked9888_9904 : ∀ i, 9888 ≤ i → i < 9904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9888_9896 checked9896_9904

set_option maxHeartbeats 2000000 in
private theorem checked9904_9912 : ∀ i, 9904 ≤ i → i < 9912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9912_9920 : ∀ i, 9912 ≤ i → i < 9920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9912) (count := 8) rfl

private theorem checked9904_9920 : ∀ i, 9904 ≤ i → i < 9920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9904_9912 checked9912_9920

private theorem checked9888_9920 : ∀ i, 9888 ≤ i → i < 9920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9888_9904 checked9904_9920

private theorem checked9856_9920 : ∀ i, 9856 ≤ i → i < 9920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9856_9888 checked9888_9920

set_option maxHeartbeats 2000000 in
private theorem checked9920_9928 : ∀ i, 9920 ≤ i → i < 9928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9928_9936 : ∀ i, 9928 ≤ i → i < 9936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9928) (count := 8) rfl

private theorem checked9920_9936 : ∀ i, 9920 ≤ i → i < 9936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9920_9928 checked9928_9936

set_option maxHeartbeats 2000000 in
private theorem checked9936_9944 : ∀ i, 9936 ≤ i → i < 9944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9944_9952 : ∀ i, 9944 ≤ i → i < 9952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9944) (count := 8) rfl

private theorem checked9936_9952 : ∀ i, 9936 ≤ i → i < 9952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9936_9944 checked9944_9952

private theorem checked9920_9952 : ∀ i, 9920 ≤ i → i < 9952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9920_9936 checked9936_9952

set_option maxHeartbeats 2000000 in
private theorem checked9952_9960 : ∀ i, 9952 ≤ i → i < 9960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9960_9968 : ∀ i, 9960 ≤ i → i < 9968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9960) (count := 8) rfl

private theorem checked9952_9968 : ∀ i, 9952 ≤ i → i < 9968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9952_9960 checked9960_9968

set_option maxHeartbeats 2000000 in
private theorem checked9968_9976 : ∀ i, 9968 ≤ i → i < 9976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9976_9984 : ∀ i, 9976 ≤ i → i < 9984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9976) (count := 8) rfl

private theorem checked9968_9984 : ∀ i, 9968 ≤ i → i < 9984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9968_9976 checked9976_9984

private theorem checked9952_9984 : ∀ i, 9952 ≤ i → i < 9984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9952_9968 checked9968_9984

private theorem checked9920_9984 : ∀ i, 9920 ≤ i → i < 9984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9920_9952 checked9952_9984

private theorem checked9856_9984 : ∀ i, 9856 ≤ i → i < 9984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9856_9920 checked9920_9984

private theorem checked9728_9984 : ∀ i, 9728 ≤ i → i < 9984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9728_9856 checked9856_9984

end Part09728

namespace Part09984

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9984_9992 : ∀ i, 9984 ≤ i → i < 9992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9992_10000 : ∀ i, 9992 ≤ i → i < 10000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9992) (count := 8) rfl

private theorem checked9984_10000 : ∀ i, 9984 ≤ i → i < 10000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9984_9992 checked9992_10000

set_option maxHeartbeats 2000000 in
private theorem checked10000_10008 : ∀ i, 10000 ≤ i → i < 10008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10008_10016 : ∀ i, 10008 ≤ i → i < 10016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10008) (count := 8) rfl

private theorem checked10000_10016 : ∀ i, 10000 ≤ i → i < 10016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10000_10008 checked10008_10016

private theorem checked9984_10016 : ∀ i, 9984 ≤ i → i < 10016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9984_10000 checked10000_10016

set_option maxHeartbeats 2000000 in
private theorem checked10016_10024 : ∀ i, 10016 ≤ i → i < 10024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10024_10032 : ∀ i, 10024 ≤ i → i < 10032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10024) (count := 8) rfl

private theorem checked10016_10032 : ∀ i, 10016 ≤ i → i < 10032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10016_10024 checked10024_10032

set_option maxHeartbeats 2000000 in
private theorem checked10032_10040 : ∀ i, 10032 ≤ i → i < 10040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10040_10048 : ∀ i, 10040 ≤ i → i < 10048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10040) (count := 8) rfl

private theorem checked10032_10048 : ∀ i, 10032 ≤ i → i < 10048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10032_10040 checked10040_10048

private theorem checked10016_10048 : ∀ i, 10016 ≤ i → i < 10048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10016_10032 checked10032_10048

private theorem checked9984_10048 : ∀ i, 9984 ≤ i → i < 10048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9984_10016 checked10016_10048

set_option maxHeartbeats 2000000 in
private theorem checked10048_10056 : ∀ i, 10048 ≤ i → i < 10056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10056_10064 : ∀ i, 10056 ≤ i → i < 10064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10056) (count := 8) rfl

private theorem checked10048_10064 : ∀ i, 10048 ≤ i → i < 10064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10048_10056 checked10056_10064

set_option maxHeartbeats 2000000 in
private theorem checked10064_10072 : ∀ i, 10064 ≤ i → i < 10072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10072_10080 : ∀ i, 10072 ≤ i → i < 10080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10072) (count := 8) rfl

private theorem checked10064_10080 : ∀ i, 10064 ≤ i → i < 10080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10064_10072 checked10072_10080

private theorem checked10048_10080 : ∀ i, 10048 ≤ i → i < 10080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10048_10064 checked10064_10080

set_option maxHeartbeats 2000000 in
private theorem checked10080_10088 : ∀ i, 10080 ≤ i → i < 10088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10088_10096 : ∀ i, 10088 ≤ i → i < 10096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10088) (count := 8) rfl

private theorem checked10080_10096 : ∀ i, 10080 ≤ i → i < 10096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10080_10088 checked10088_10096

set_option maxHeartbeats 2000000 in
private theorem checked10096_10104 : ∀ i, 10096 ≤ i → i < 10104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10104_10112 : ∀ i, 10104 ≤ i → i < 10112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10104) (count := 8) rfl

private theorem checked10096_10112 : ∀ i, 10096 ≤ i → i < 10112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10096_10104 checked10104_10112

private theorem checked10080_10112 : ∀ i, 10080 ≤ i → i < 10112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10080_10096 checked10096_10112

private theorem checked10048_10112 : ∀ i, 10048 ≤ i → i < 10112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10048_10080 checked10080_10112

private theorem checked9984_10112 : ∀ i, 9984 ≤ i → i < 10112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9984_10048 checked10048_10112

set_option maxHeartbeats 2000000 in
private theorem checked10112_10120 : ∀ i, 10112 ≤ i → i < 10120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10120_10128 : ∀ i, 10120 ≤ i → i < 10128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10120) (count := 8) rfl

private theorem checked10112_10128 : ∀ i, 10112 ≤ i → i < 10128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10112_10120 checked10120_10128

set_option maxHeartbeats 2000000 in
private theorem checked10128_10136 : ∀ i, 10128 ≤ i → i < 10136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10136_10144 : ∀ i, 10136 ≤ i → i < 10144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10136) (count := 8) rfl

private theorem checked10128_10144 : ∀ i, 10128 ≤ i → i < 10144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10128_10136 checked10136_10144

private theorem checked10112_10144 : ∀ i, 10112 ≤ i → i < 10144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10112_10128 checked10128_10144

set_option maxHeartbeats 2000000 in
private theorem checked10144_10152 : ∀ i, 10144 ≤ i → i < 10152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10152_10160 : ∀ i, 10152 ≤ i → i < 10160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10152) (count := 8) rfl

private theorem checked10144_10160 : ∀ i, 10144 ≤ i → i < 10160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10144_10152 checked10152_10160

set_option maxHeartbeats 2000000 in
private theorem checked10160_10168 : ∀ i, 10160 ≤ i → i < 10168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10168_10176 : ∀ i, 10168 ≤ i → i < 10176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10168) (count := 8) rfl

private theorem checked10160_10176 : ∀ i, 10160 ≤ i → i < 10176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10160_10168 checked10168_10176

private theorem checked10144_10176 : ∀ i, 10144 ≤ i → i < 10176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10144_10160 checked10160_10176

private theorem checked10112_10176 : ∀ i, 10112 ≤ i → i < 10176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10112_10144 checked10144_10176

set_option maxHeartbeats 2000000 in
private theorem checked10176_10184 : ∀ i, 10176 ≤ i → i < 10184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10184_10192 : ∀ i, 10184 ≤ i → i < 10192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10184) (count := 8) rfl

private theorem checked10176_10192 : ∀ i, 10176 ≤ i → i < 10192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10176_10184 checked10184_10192

set_option maxHeartbeats 2000000 in
private theorem checked10192_10200 : ∀ i, 10192 ≤ i → i < 10200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10200_10208 : ∀ i, 10200 ≤ i → i < 10208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10200) (count := 8) rfl

private theorem checked10192_10208 : ∀ i, 10192 ≤ i → i < 10208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10192_10200 checked10200_10208

private theorem checked10176_10208 : ∀ i, 10176 ≤ i → i < 10208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10176_10192 checked10192_10208

set_option maxHeartbeats 2000000 in
private theorem checked10208_10216 : ∀ i, 10208 ≤ i → i < 10216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10216_10224 : ∀ i, 10216 ≤ i → i < 10224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10216) (count := 8) rfl

private theorem checked10208_10224 : ∀ i, 10208 ≤ i → i < 10224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10208_10216 checked10216_10224

set_option maxHeartbeats 2000000 in
private theorem checked10224_10232 : ∀ i, 10224 ≤ i → i < 10232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10232_10240 : ∀ i, 10232 ≤ i → i < 10240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10232) (count := 8) rfl

private theorem checked10224_10240 : ∀ i, 10224 ≤ i → i < 10240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10224_10232 checked10232_10240

private theorem checked10208_10240 : ∀ i, 10208 ≤ i → i < 10240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10208_10224 checked10224_10240

private theorem checked10176_10240 : ∀ i, 10176 ≤ i → i < 10240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10176_10208 checked10208_10240

private theorem checked10112_10240 : ∀ i, 10112 ≤ i → i < 10240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10112_10176 checked10176_10240

private theorem checked9984_10240 : ∀ i, 9984 ≤ i → i < 10240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9984_10112 checked10112_10240

end Part09984

theorem checked (i : Nat) (lo : 8192 ≤ i) (hi : i < 10240) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split (replay_split Part08192.checked8192_8448
  Part08448.checked8448_8704)
  (replay_split Part08704.checked8704_8960
  Part08960.checked8960_9216))
  (replay_split (replay_split Part09216.checked9216_9472
  Part09472.checked9472_9728)
  (replay_split Part09728.checked9728_9984
  Part09984.checked9984_10240))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From08192
