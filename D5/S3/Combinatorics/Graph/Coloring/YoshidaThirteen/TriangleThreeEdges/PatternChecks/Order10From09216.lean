/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order10From09216
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 9216 through 10239. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From09216

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part09216

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9216_9224 : ∀ i, 9216 ≤ i → i < 9224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9224_9232 : ∀ i, 9224 ≤ i → i < 9232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9224) (count := 8) (by decide +kernel)

private theorem checked9216_9232 : ∀ i, 9216 ≤ i → i < 9232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9216_9224 checked9224_9232

set_option maxHeartbeats 2000000 in
private theorem checked9232_9240 : ∀ i, 9232 ≤ i → i < 9240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9240_9248 : ∀ i, 9240 ≤ i → i < 9248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9240) (count := 8) (by decide +kernel)

private theorem checked9232_9248 : ∀ i, 9232 ≤ i → i < 9248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9232_9240 checked9240_9248

private theorem checked9216_9248 : ∀ i, 9216 ≤ i → i < 9248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9216_9232 checked9232_9248

set_option maxHeartbeats 2000000 in
private theorem checked9248_9256 : ∀ i, 9248 ≤ i → i < 9256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9256_9264 : ∀ i, 9256 ≤ i → i < 9264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9256) (count := 8) (by decide +kernel)

private theorem checked9248_9264 : ∀ i, 9248 ≤ i → i < 9264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9248_9256 checked9256_9264

set_option maxHeartbeats 2000000 in
private theorem checked9264_9272 : ∀ i, 9264 ≤ i → i < 9272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9272_9280 : ∀ i, 9272 ≤ i → i < 9280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9272) (count := 8) (by decide +kernel)

private theorem checked9264_9280 : ∀ i, 9264 ≤ i → i < 9280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9264_9272 checked9272_9280

private theorem checked9248_9280 : ∀ i, 9248 ≤ i → i < 9280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9248_9264 checked9264_9280

private theorem checked9216_9280 : ∀ i, 9216 ≤ i → i < 9280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9216_9248 checked9248_9280

set_option maxHeartbeats 2000000 in
private theorem checked9280_9288 : ∀ i, 9280 ≤ i → i < 9288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9288_9296 : ∀ i, 9288 ≤ i → i < 9296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9288) (count := 8) (by decide +kernel)

private theorem checked9280_9296 : ∀ i, 9280 ≤ i → i < 9296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9280_9288 checked9288_9296

set_option maxHeartbeats 2000000 in
private theorem checked9296_9304 : ∀ i, 9296 ≤ i → i < 9304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9304_9312 : ∀ i, 9304 ≤ i → i < 9312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9304) (count := 8) (by decide +kernel)

private theorem checked9296_9312 : ∀ i, 9296 ≤ i → i < 9312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9296_9304 checked9304_9312

private theorem checked9280_9312 : ∀ i, 9280 ≤ i → i < 9312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9280_9296 checked9296_9312

set_option maxHeartbeats 2000000 in
private theorem checked9312_9320 : ∀ i, 9312 ≤ i → i < 9320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9320_9328 : ∀ i, 9320 ≤ i → i < 9328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9320) (count := 8) (by decide +kernel)

private theorem checked9312_9328 : ∀ i, 9312 ≤ i → i < 9328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9312_9320 checked9320_9328

set_option maxHeartbeats 2000000 in
private theorem checked9328_9336 : ∀ i, 9328 ≤ i → i < 9336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9336_9344 : ∀ i, 9336 ≤ i → i < 9344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9336) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 9344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9352_9360 : ∀ i, 9352 ≤ i → i < 9360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9352) (count := 8) (by decide +kernel)

private theorem checked9344_9360 : ∀ i, 9344 ≤ i → i < 9360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9344_9352 checked9352_9360

set_option maxHeartbeats 2000000 in
private theorem checked9360_9368 : ∀ i, 9360 ≤ i → i < 9368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9368_9376 : ∀ i, 9368 ≤ i → i < 9376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9368) (count := 8) (by decide +kernel)

private theorem checked9360_9376 : ∀ i, 9360 ≤ i → i < 9376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9360_9368 checked9368_9376

private theorem checked9344_9376 : ∀ i, 9344 ≤ i → i < 9376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9344_9360 checked9360_9376

set_option maxHeartbeats 2000000 in
private theorem checked9376_9384 : ∀ i, 9376 ≤ i → i < 9384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9384_9392 : ∀ i, 9384 ≤ i → i < 9392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9384) (count := 8) (by decide +kernel)

private theorem checked9376_9392 : ∀ i, 9376 ≤ i → i < 9392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9376_9384 checked9384_9392

set_option maxHeartbeats 2000000 in
private theorem checked9392_9400 : ∀ i, 9392 ≤ i → i < 9400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9400_9408 : ∀ i, 9400 ≤ i → i < 9408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9400) (count := 8) (by decide +kernel)

private theorem checked9392_9408 : ∀ i, 9392 ≤ i → i < 9408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9392_9400 checked9400_9408

private theorem checked9376_9408 : ∀ i, 9376 ≤ i → i < 9408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9376_9392 checked9392_9408

private theorem checked9344_9408 : ∀ i, 9344 ≤ i → i < 9408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9344_9376 checked9376_9408

set_option maxHeartbeats 2000000 in
private theorem checked9408_9416 : ∀ i, 9408 ≤ i → i < 9416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9416_9424 : ∀ i, 9416 ≤ i → i < 9424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9416) (count := 8) (by decide +kernel)

private theorem checked9408_9424 : ∀ i, 9408 ≤ i → i < 9424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9408_9416 checked9416_9424

set_option maxHeartbeats 2000000 in
private theorem checked9424_9432 : ∀ i, 9424 ≤ i → i < 9432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9432_9440 : ∀ i, 9432 ≤ i → i < 9440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9432) (count := 8) (by decide +kernel)

private theorem checked9424_9440 : ∀ i, 9424 ≤ i → i < 9440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9424_9432 checked9432_9440

private theorem checked9408_9440 : ∀ i, 9408 ≤ i → i < 9440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9408_9424 checked9424_9440

set_option maxHeartbeats 2000000 in
private theorem checked9440_9448 : ∀ i, 9440 ≤ i → i < 9448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9448_9456 : ∀ i, 9448 ≤ i → i < 9456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9448) (count := 8) (by decide +kernel)

private theorem checked9440_9456 : ∀ i, 9440 ≤ i → i < 9456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9440_9448 checked9448_9456

set_option maxHeartbeats 2000000 in
private theorem checked9456_9464 : ∀ i, 9456 ≤ i → i < 9464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9464_9472 : ∀ i, 9464 ≤ i → i < 9472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9464) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9472_9480 : ∀ i, 9472 ≤ i → i < 9480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9480_9488 : ∀ i, 9480 ≤ i → i < 9488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9480) (count := 8) (by decide +kernel)

private theorem checked9472_9488 : ∀ i, 9472 ≤ i → i < 9488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9472_9480 checked9480_9488

set_option maxHeartbeats 2000000 in
private theorem checked9488_9496 : ∀ i, 9488 ≤ i → i < 9496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9496_9504 : ∀ i, 9496 ≤ i → i < 9504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9496) (count := 8) (by decide +kernel)

private theorem checked9488_9504 : ∀ i, 9488 ≤ i → i < 9504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9488_9496 checked9496_9504

private theorem checked9472_9504 : ∀ i, 9472 ≤ i → i < 9504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9472_9488 checked9488_9504

set_option maxHeartbeats 2000000 in
private theorem checked9504_9512 : ∀ i, 9504 ≤ i → i < 9512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9512_9520 : ∀ i, 9512 ≤ i → i < 9520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9512) (count := 8) (by decide +kernel)

private theorem checked9504_9520 : ∀ i, 9504 ≤ i → i < 9520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9504_9512 checked9512_9520

set_option maxHeartbeats 2000000 in
private theorem checked9520_9528 : ∀ i, 9520 ≤ i → i < 9528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9528_9536 : ∀ i, 9528 ≤ i → i < 9536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9528) (count := 8) (by decide +kernel)

private theorem checked9520_9536 : ∀ i, 9520 ≤ i → i < 9536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9520_9528 checked9528_9536

private theorem checked9504_9536 : ∀ i, 9504 ≤ i → i < 9536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9504_9520 checked9520_9536

private theorem checked9472_9536 : ∀ i, 9472 ≤ i → i < 9536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9472_9504 checked9504_9536

set_option maxHeartbeats 2000000 in
private theorem checked9536_9544 : ∀ i, 9536 ≤ i → i < 9544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9544_9552 : ∀ i, 9544 ≤ i → i < 9552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9544) (count := 8) (by decide +kernel)

private theorem checked9536_9552 : ∀ i, 9536 ≤ i → i < 9552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9536_9544 checked9544_9552

set_option maxHeartbeats 2000000 in
private theorem checked9552_9560 : ∀ i, 9552 ≤ i → i < 9560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9560_9568 : ∀ i, 9560 ≤ i → i < 9568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9560) (count := 8) (by decide +kernel)

private theorem checked9552_9568 : ∀ i, 9552 ≤ i → i < 9568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9552_9560 checked9560_9568

private theorem checked9536_9568 : ∀ i, 9536 ≤ i → i < 9568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9536_9552 checked9552_9568

set_option maxHeartbeats 2000000 in
private theorem checked9568_9576 : ∀ i, 9568 ≤ i → i < 9576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9576_9584 : ∀ i, 9576 ≤ i → i < 9584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9576) (count := 8) (by decide +kernel)

private theorem checked9568_9584 : ∀ i, 9568 ≤ i → i < 9584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9568_9576 checked9576_9584

set_option maxHeartbeats 2000000 in
private theorem checked9584_9592 : ∀ i, 9584 ≤ i → i < 9592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9592_9600 : ∀ i, 9592 ≤ i → i < 9600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9592) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 9600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9608_9616 : ∀ i, 9608 ≤ i → i < 9616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9608) (count := 8) (by decide +kernel)

private theorem checked9600_9616 : ∀ i, 9600 ≤ i → i < 9616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9600_9608 checked9608_9616

set_option maxHeartbeats 2000000 in
private theorem checked9616_9624 : ∀ i, 9616 ≤ i → i < 9624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9624_9632 : ∀ i, 9624 ≤ i → i < 9632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9624) (count := 8) (by decide +kernel)

private theorem checked9616_9632 : ∀ i, 9616 ≤ i → i < 9632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9616_9624 checked9624_9632

private theorem checked9600_9632 : ∀ i, 9600 ≤ i → i < 9632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9600_9616 checked9616_9632

set_option maxHeartbeats 2000000 in
private theorem checked9632_9640 : ∀ i, 9632 ≤ i → i < 9640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9640_9648 : ∀ i, 9640 ≤ i → i < 9648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9640) (count := 8) (by decide +kernel)

private theorem checked9632_9648 : ∀ i, 9632 ≤ i → i < 9648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9632_9640 checked9640_9648

set_option maxHeartbeats 2000000 in
private theorem checked9648_9656 : ∀ i, 9648 ≤ i → i < 9656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9656_9664 : ∀ i, 9656 ≤ i → i < 9664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9656) (count := 8) (by decide +kernel)

private theorem checked9648_9664 : ∀ i, 9648 ≤ i → i < 9664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9648_9656 checked9656_9664

private theorem checked9632_9664 : ∀ i, 9632 ≤ i → i < 9664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9632_9648 checked9648_9664

private theorem checked9600_9664 : ∀ i, 9600 ≤ i → i < 9664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9600_9632 checked9632_9664

set_option maxHeartbeats 2000000 in
private theorem checked9664_9672 : ∀ i, 9664 ≤ i → i < 9672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9672_9680 : ∀ i, 9672 ≤ i → i < 9680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9672) (count := 8) (by decide +kernel)

private theorem checked9664_9680 : ∀ i, 9664 ≤ i → i < 9680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9664_9672 checked9672_9680

set_option maxHeartbeats 2000000 in
private theorem checked9680_9688 : ∀ i, 9680 ≤ i → i < 9688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9688_9696 : ∀ i, 9688 ≤ i → i < 9696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9688) (count := 8) (by decide +kernel)

private theorem checked9680_9696 : ∀ i, 9680 ≤ i → i < 9696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9680_9688 checked9688_9696

private theorem checked9664_9696 : ∀ i, 9664 ≤ i → i < 9696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9664_9680 checked9680_9696

set_option maxHeartbeats 2000000 in
private theorem checked9696_9704 : ∀ i, 9696 ≤ i → i < 9704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9704_9712 : ∀ i, 9704 ≤ i → i < 9712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9704) (count := 8) (by decide +kernel)

private theorem checked9696_9712 : ∀ i, 9696 ≤ i → i < 9712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9696_9704 checked9704_9712

set_option maxHeartbeats 2000000 in
private theorem checked9712_9720 : ∀ i, 9712 ≤ i → i < 9720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9720_9728 : ∀ i, 9720 ≤ i → i < 9728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9720) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9728_9736 : ∀ i, 9728 ≤ i → i < 9736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9736_9744 : ∀ i, 9736 ≤ i → i < 9744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9736) (count := 8) (by decide +kernel)

private theorem checked9728_9744 : ∀ i, 9728 ≤ i → i < 9744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9728_9736 checked9736_9744

set_option maxHeartbeats 2000000 in
private theorem checked9744_9752 : ∀ i, 9744 ≤ i → i < 9752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9752_9760 : ∀ i, 9752 ≤ i → i < 9760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9752) (count := 8) (by decide +kernel)

private theorem checked9744_9760 : ∀ i, 9744 ≤ i → i < 9760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9744_9752 checked9752_9760

private theorem checked9728_9760 : ∀ i, 9728 ≤ i → i < 9760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9728_9744 checked9744_9760

set_option maxHeartbeats 2000000 in
private theorem checked9760_9768 : ∀ i, 9760 ≤ i → i < 9768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9768_9776 : ∀ i, 9768 ≤ i → i < 9776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9768) (count := 8) (by decide +kernel)

private theorem checked9760_9776 : ∀ i, 9760 ≤ i → i < 9776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9760_9768 checked9768_9776

set_option maxHeartbeats 2000000 in
private theorem checked9776_9784 : ∀ i, 9776 ≤ i → i < 9784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9784_9792 : ∀ i, 9784 ≤ i → i < 9792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9784) (count := 8) (by decide +kernel)

private theorem checked9776_9792 : ∀ i, 9776 ≤ i → i < 9792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9776_9784 checked9784_9792

private theorem checked9760_9792 : ∀ i, 9760 ≤ i → i < 9792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9760_9776 checked9776_9792

private theorem checked9728_9792 : ∀ i, 9728 ≤ i → i < 9792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9728_9760 checked9760_9792

set_option maxHeartbeats 2000000 in
private theorem checked9792_9800 : ∀ i, 9792 ≤ i → i < 9800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9800_9808 : ∀ i, 9800 ≤ i → i < 9808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9800) (count := 8) (by decide +kernel)

private theorem checked9792_9808 : ∀ i, 9792 ≤ i → i < 9808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9792_9800 checked9800_9808

set_option maxHeartbeats 2000000 in
private theorem checked9808_9816 : ∀ i, 9808 ≤ i → i < 9816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9816_9824 : ∀ i, 9816 ≤ i → i < 9824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9816) (count := 8) (by decide +kernel)

private theorem checked9808_9824 : ∀ i, 9808 ≤ i → i < 9824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9808_9816 checked9816_9824

private theorem checked9792_9824 : ∀ i, 9792 ≤ i → i < 9824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9792_9808 checked9808_9824

set_option maxHeartbeats 2000000 in
private theorem checked9824_9832 : ∀ i, 9824 ≤ i → i < 9832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9832_9840 : ∀ i, 9832 ≤ i → i < 9840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9832) (count := 8) (by decide +kernel)

private theorem checked9824_9840 : ∀ i, 9824 ≤ i → i < 9840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9824_9832 checked9832_9840

set_option maxHeartbeats 2000000 in
private theorem checked9840_9848 : ∀ i, 9840 ≤ i → i < 9848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9848_9856 : ∀ i, 9848 ≤ i → i < 9856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9848) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 9856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9864_9872 : ∀ i, 9864 ≤ i → i < 9872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9864) (count := 8) (by decide +kernel)

private theorem checked9856_9872 : ∀ i, 9856 ≤ i → i < 9872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9856_9864 checked9864_9872

set_option maxHeartbeats 2000000 in
private theorem checked9872_9880 : ∀ i, 9872 ≤ i → i < 9880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9880_9888 : ∀ i, 9880 ≤ i → i < 9888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9880) (count := 8) (by decide +kernel)

private theorem checked9872_9888 : ∀ i, 9872 ≤ i → i < 9888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9872_9880 checked9880_9888

private theorem checked9856_9888 : ∀ i, 9856 ≤ i → i < 9888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9856_9872 checked9872_9888

set_option maxHeartbeats 2000000 in
private theorem checked9888_9896 : ∀ i, 9888 ≤ i → i < 9896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9896_9904 : ∀ i, 9896 ≤ i → i < 9904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9896) (count := 8) (by decide +kernel)

private theorem checked9888_9904 : ∀ i, 9888 ≤ i → i < 9904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9888_9896 checked9896_9904

set_option maxHeartbeats 2000000 in
private theorem checked9904_9912 : ∀ i, 9904 ≤ i → i < 9912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9912_9920 : ∀ i, 9912 ≤ i → i < 9920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9912) (count := 8) (by decide +kernel)

private theorem checked9904_9920 : ∀ i, 9904 ≤ i → i < 9920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9904_9912 checked9912_9920

private theorem checked9888_9920 : ∀ i, 9888 ≤ i → i < 9920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9888_9904 checked9904_9920

private theorem checked9856_9920 : ∀ i, 9856 ≤ i → i < 9920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9856_9888 checked9888_9920

set_option maxHeartbeats 2000000 in
private theorem checked9920_9928 : ∀ i, 9920 ≤ i → i < 9928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9928_9936 : ∀ i, 9928 ≤ i → i < 9936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9928) (count := 8) (by decide +kernel)

private theorem checked9920_9936 : ∀ i, 9920 ≤ i → i < 9936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9920_9928 checked9928_9936

set_option maxHeartbeats 2000000 in
private theorem checked9936_9944 : ∀ i, 9936 ≤ i → i < 9944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9944_9952 : ∀ i, 9944 ≤ i → i < 9952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9944) (count := 8) (by decide +kernel)

private theorem checked9936_9952 : ∀ i, 9936 ≤ i → i < 9952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9936_9944 checked9944_9952

private theorem checked9920_9952 : ∀ i, 9920 ≤ i → i < 9952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9920_9936 checked9936_9952

set_option maxHeartbeats 2000000 in
private theorem checked9952_9960 : ∀ i, 9952 ≤ i → i < 9960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9960_9968 : ∀ i, 9960 ≤ i → i < 9968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9960) (count := 8) (by decide +kernel)

private theorem checked9952_9968 : ∀ i, 9952 ≤ i → i < 9968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9952_9960 checked9960_9968

set_option maxHeartbeats 2000000 in
private theorem checked9968_9976 : ∀ i, 9968 ≤ i → i < 9976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9976_9984 : ∀ i, 9976 ≤ i → i < 9984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9976) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9984_9992 : ∀ i, 9984 ≤ i → i < 9992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked9992_10000 : ∀ i, 9992 ≤ i → i < 10000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 9992) (count := 8) (by decide +kernel)

private theorem checked9984_10000 : ∀ i, 9984 ≤ i → i < 10000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9984_9992 checked9992_10000

set_option maxHeartbeats 2000000 in
private theorem checked10000_10008 : ∀ i, 10000 ≤ i → i < 10008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10008_10016 : ∀ i, 10008 ≤ i → i < 10016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10008) (count := 8) (by decide +kernel)

private theorem checked10000_10016 : ∀ i, 10000 ≤ i → i < 10016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10000_10008 checked10008_10016

private theorem checked9984_10016 : ∀ i, 9984 ≤ i → i < 10016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9984_10000 checked10000_10016

set_option maxHeartbeats 2000000 in
private theorem checked10016_10024 : ∀ i, 10016 ≤ i → i < 10024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10024_10032 : ∀ i, 10024 ≤ i → i < 10032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10024) (count := 8) (by decide +kernel)

private theorem checked10016_10032 : ∀ i, 10016 ≤ i → i < 10032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10016_10024 checked10024_10032

set_option maxHeartbeats 2000000 in
private theorem checked10032_10040 : ∀ i, 10032 ≤ i → i < 10040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10040_10048 : ∀ i, 10040 ≤ i → i < 10048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10040) (count := 8) (by decide +kernel)

private theorem checked10032_10048 : ∀ i, 10032 ≤ i → i < 10048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10032_10040 checked10040_10048

private theorem checked10016_10048 : ∀ i, 10016 ≤ i → i < 10048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10016_10032 checked10032_10048

private theorem checked9984_10048 : ∀ i, 9984 ≤ i → i < 10048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked9984_10016 checked10016_10048

set_option maxHeartbeats 2000000 in
private theorem checked10048_10056 : ∀ i, 10048 ≤ i → i < 10056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10056_10064 : ∀ i, 10056 ≤ i → i < 10064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10056) (count := 8) (by decide +kernel)

private theorem checked10048_10064 : ∀ i, 10048 ≤ i → i < 10064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10048_10056 checked10056_10064

set_option maxHeartbeats 2000000 in
private theorem checked10064_10072 : ∀ i, 10064 ≤ i → i < 10072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10072_10080 : ∀ i, 10072 ≤ i → i < 10080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10072) (count := 8) (by decide +kernel)

private theorem checked10064_10080 : ∀ i, 10064 ≤ i → i < 10080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10064_10072 checked10072_10080

private theorem checked10048_10080 : ∀ i, 10048 ≤ i → i < 10080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10048_10064 checked10064_10080

set_option maxHeartbeats 2000000 in
private theorem checked10080_10088 : ∀ i, 10080 ≤ i → i < 10088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10088_10096 : ∀ i, 10088 ≤ i → i < 10096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10088) (count := 8) (by decide +kernel)

private theorem checked10080_10096 : ∀ i, 10080 ≤ i → i < 10096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10080_10088 checked10088_10096

set_option maxHeartbeats 2000000 in
private theorem checked10096_10104 : ∀ i, 10096 ≤ i → i < 10104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10104_10112 : ∀ i, 10104 ≤ i → i < 10112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10104) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 10112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10120_10128 : ∀ i, 10120 ≤ i → i < 10128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10120) (count := 8) (by decide +kernel)

private theorem checked10112_10128 : ∀ i, 10112 ≤ i → i < 10128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10112_10120 checked10120_10128

set_option maxHeartbeats 2000000 in
private theorem checked10128_10136 : ∀ i, 10128 ≤ i → i < 10136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10136_10144 : ∀ i, 10136 ≤ i → i < 10144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10136) (count := 8) (by decide +kernel)

private theorem checked10128_10144 : ∀ i, 10128 ≤ i → i < 10144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10128_10136 checked10136_10144

private theorem checked10112_10144 : ∀ i, 10112 ≤ i → i < 10144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10112_10128 checked10128_10144

set_option maxHeartbeats 2000000 in
private theorem checked10144_10152 : ∀ i, 10144 ≤ i → i < 10152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10152_10160 : ∀ i, 10152 ≤ i → i < 10160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10152) (count := 8) (by decide +kernel)

private theorem checked10144_10160 : ∀ i, 10144 ≤ i → i < 10160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10144_10152 checked10152_10160

set_option maxHeartbeats 2000000 in
private theorem checked10160_10168 : ∀ i, 10160 ≤ i → i < 10168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10168_10176 : ∀ i, 10168 ≤ i → i < 10176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10168) (count := 8) (by decide +kernel)

private theorem checked10160_10176 : ∀ i, 10160 ≤ i → i < 10176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10160_10168 checked10168_10176

private theorem checked10144_10176 : ∀ i, 10144 ≤ i → i < 10176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10144_10160 checked10160_10176

private theorem checked10112_10176 : ∀ i, 10112 ≤ i → i < 10176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10112_10144 checked10144_10176

set_option maxHeartbeats 2000000 in
private theorem checked10176_10184 : ∀ i, 10176 ≤ i → i < 10184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10184_10192 : ∀ i, 10184 ≤ i → i < 10192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10184) (count := 8) (by decide +kernel)

private theorem checked10176_10192 : ∀ i, 10176 ≤ i → i < 10192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10176_10184 checked10184_10192

set_option maxHeartbeats 2000000 in
private theorem checked10192_10200 : ∀ i, 10192 ≤ i → i < 10200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10192) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10200_10208 : ∀ i, 10200 ≤ i → i < 10208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10200) (count := 8) (by decide +kernel)

private theorem checked10192_10208 : ∀ i, 10192 ≤ i → i < 10208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10192_10200 checked10200_10208

private theorem checked10176_10208 : ∀ i, 10176 ≤ i → i < 10208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10176_10192 checked10192_10208

set_option maxHeartbeats 2000000 in
private theorem checked10208_10216 : ∀ i, 10208 ≤ i → i < 10216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10208) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10216_10224 : ∀ i, 10216 ≤ i → i < 10224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10216) (count := 8) (by decide +kernel)

private theorem checked10208_10224 : ∀ i, 10208 ≤ i → i < 10224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10208_10216 checked10216_10224

set_option maxHeartbeats 2000000 in
private theorem checked10224_10232 : ∀ i, 10224 ≤ i → i < 10232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10224) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10232_10240 : ∀ i, 10232 ≤ i → i < 10240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10232) (count := 8) (by decide +kernel)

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

theorem checked (i : Nat) (lo : 9216 ≤ i) (hi : i < 10240) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split Part09216.checked9216_9472
  Part09472.checked9472_9728)
  (replay_split Part09728.checked9728_9984
  Part09984.checked9984_10240)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From09216
