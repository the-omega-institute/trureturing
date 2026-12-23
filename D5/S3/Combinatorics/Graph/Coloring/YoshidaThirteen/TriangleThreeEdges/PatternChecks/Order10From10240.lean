/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order10From10240
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 10240 through 11263. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From10240

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part10240

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked10240_10248 : ∀ i, 10240 ≤ i → i < 10248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10240) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10248_10256 : ∀ i, 10248 ≤ i → i < 10256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10248) (count := 8) (by decide +kernel)

private theorem checked10240_10256 : ∀ i, 10240 ≤ i → i < 10256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10240_10248 checked10248_10256

set_option maxHeartbeats 2000000 in
private theorem checked10256_10264 : ∀ i, 10256 ≤ i → i < 10264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10256) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10264_10272 : ∀ i, 10264 ≤ i → i < 10272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10264) (count := 8) (by decide +kernel)

private theorem checked10256_10272 : ∀ i, 10256 ≤ i → i < 10272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10256_10264 checked10264_10272

private theorem checked10240_10272 : ∀ i, 10240 ≤ i → i < 10272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10240_10256 checked10256_10272

set_option maxHeartbeats 2000000 in
private theorem checked10272_10280 : ∀ i, 10272 ≤ i → i < 10280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10272) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10280_10288 : ∀ i, 10280 ≤ i → i < 10288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10280) (count := 8) (by decide +kernel)

private theorem checked10272_10288 : ∀ i, 10272 ≤ i → i < 10288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10272_10280 checked10280_10288

set_option maxHeartbeats 2000000 in
private theorem checked10288_10296 : ∀ i, 10288 ≤ i → i < 10296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10288) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10296_10304 : ∀ i, 10296 ≤ i → i < 10304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10296) (count := 8) (by decide +kernel)

private theorem checked10288_10304 : ∀ i, 10288 ≤ i → i < 10304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10288_10296 checked10296_10304

private theorem checked10272_10304 : ∀ i, 10272 ≤ i → i < 10304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10272_10288 checked10288_10304

private theorem checked10240_10304 : ∀ i, 10240 ≤ i → i < 10304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10240_10272 checked10272_10304

set_option maxHeartbeats 2000000 in
private theorem checked10304_10312 : ∀ i, 10304 ≤ i → i < 10312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10304) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10312_10320 : ∀ i, 10312 ≤ i → i < 10320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10312) (count := 8) (by decide +kernel)

private theorem checked10304_10320 : ∀ i, 10304 ≤ i → i < 10320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10304_10312 checked10312_10320

set_option maxHeartbeats 2000000 in
private theorem checked10320_10328 : ∀ i, 10320 ≤ i → i < 10328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10320) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10328_10336 : ∀ i, 10328 ≤ i → i < 10336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10328) (count := 8) (by decide +kernel)

private theorem checked10320_10336 : ∀ i, 10320 ≤ i → i < 10336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10320_10328 checked10328_10336

private theorem checked10304_10336 : ∀ i, 10304 ≤ i → i < 10336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10304_10320 checked10320_10336

set_option maxHeartbeats 2000000 in
private theorem checked10336_10344 : ∀ i, 10336 ≤ i → i < 10344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10336) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10344_10352 : ∀ i, 10344 ≤ i → i < 10352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10344) (count := 8) (by decide +kernel)

private theorem checked10336_10352 : ∀ i, 10336 ≤ i → i < 10352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10336_10344 checked10344_10352

set_option maxHeartbeats 2000000 in
private theorem checked10352_10360 : ∀ i, 10352 ≤ i → i < 10360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10352) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10360_10368 : ∀ i, 10360 ≤ i → i < 10368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10360) (count := 8) (by decide +kernel)

private theorem checked10352_10368 : ∀ i, 10352 ≤ i → i < 10368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10352_10360 checked10360_10368

private theorem checked10336_10368 : ∀ i, 10336 ≤ i → i < 10368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10336_10352 checked10352_10368

private theorem checked10304_10368 : ∀ i, 10304 ≤ i → i < 10368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10304_10336 checked10336_10368

private theorem checked10240_10368 : ∀ i, 10240 ≤ i → i < 10368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10240_10304 checked10304_10368

set_option maxHeartbeats 2000000 in
private theorem checked10368_10376 : ∀ i, 10368 ≤ i → i < 10376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10368) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10376_10384 : ∀ i, 10376 ≤ i → i < 10384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10376) (count := 8) (by decide +kernel)

private theorem checked10368_10384 : ∀ i, 10368 ≤ i → i < 10384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10368_10376 checked10376_10384

set_option maxHeartbeats 2000000 in
private theorem checked10384_10392 : ∀ i, 10384 ≤ i → i < 10392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10384) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10392_10400 : ∀ i, 10392 ≤ i → i < 10400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10392) (count := 8) (by decide +kernel)

private theorem checked10384_10400 : ∀ i, 10384 ≤ i → i < 10400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10384_10392 checked10392_10400

private theorem checked10368_10400 : ∀ i, 10368 ≤ i → i < 10400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10368_10384 checked10384_10400

set_option maxHeartbeats 2000000 in
private theorem checked10400_10408 : ∀ i, 10400 ≤ i → i < 10408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10400) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10408_10416 : ∀ i, 10408 ≤ i → i < 10416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10408) (count := 8) (by decide +kernel)

private theorem checked10400_10416 : ∀ i, 10400 ≤ i → i < 10416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10400_10408 checked10408_10416

set_option maxHeartbeats 2000000 in
private theorem checked10416_10424 : ∀ i, 10416 ≤ i → i < 10424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10416) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10424_10432 : ∀ i, 10424 ≤ i → i < 10432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10424) (count := 8) (by decide +kernel)

private theorem checked10416_10432 : ∀ i, 10416 ≤ i → i < 10432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10416_10424 checked10424_10432

private theorem checked10400_10432 : ∀ i, 10400 ≤ i → i < 10432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10400_10416 checked10416_10432

private theorem checked10368_10432 : ∀ i, 10368 ≤ i → i < 10432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10368_10400 checked10400_10432

set_option maxHeartbeats 2000000 in
private theorem checked10432_10440 : ∀ i, 10432 ≤ i → i < 10440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10432) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10440_10448 : ∀ i, 10440 ≤ i → i < 10448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10440) (count := 8) (by decide +kernel)

private theorem checked10432_10448 : ∀ i, 10432 ≤ i → i < 10448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10432_10440 checked10440_10448

set_option maxHeartbeats 2000000 in
private theorem checked10448_10456 : ∀ i, 10448 ≤ i → i < 10456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10448) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10456_10464 : ∀ i, 10456 ≤ i → i < 10464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10456) (count := 8) (by decide +kernel)

private theorem checked10448_10464 : ∀ i, 10448 ≤ i → i < 10464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10448_10456 checked10456_10464

private theorem checked10432_10464 : ∀ i, 10432 ≤ i → i < 10464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10432_10448 checked10448_10464

set_option maxHeartbeats 2000000 in
private theorem checked10464_10472 : ∀ i, 10464 ≤ i → i < 10472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10464) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10472_10480 : ∀ i, 10472 ≤ i → i < 10480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10472) (count := 8) (by decide +kernel)

private theorem checked10464_10480 : ∀ i, 10464 ≤ i → i < 10480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10464_10472 checked10472_10480

set_option maxHeartbeats 2000000 in
private theorem checked10480_10488 : ∀ i, 10480 ≤ i → i < 10488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10480) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10488_10496 : ∀ i, 10488 ≤ i → i < 10496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10488) (count := 8) (by decide +kernel)

private theorem checked10480_10496 : ∀ i, 10480 ≤ i → i < 10496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10480_10488 checked10488_10496

private theorem checked10464_10496 : ∀ i, 10464 ≤ i → i < 10496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10464_10480 checked10480_10496

private theorem checked10432_10496 : ∀ i, 10432 ≤ i → i < 10496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10432_10464 checked10464_10496

private theorem checked10368_10496 : ∀ i, 10368 ≤ i → i < 10496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10368_10432 checked10432_10496

private theorem checked10240_10496 : ∀ i, 10240 ≤ i → i < 10496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10240_10368 checked10368_10496

end Part10240

namespace Part10496

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked10496_10504 : ∀ i, 10496 ≤ i → i < 10504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10496) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10504_10512 : ∀ i, 10504 ≤ i → i < 10512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10504) (count := 8) (by decide +kernel)

private theorem checked10496_10512 : ∀ i, 10496 ≤ i → i < 10512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10496_10504 checked10504_10512

set_option maxHeartbeats 2000000 in
private theorem checked10512_10520 : ∀ i, 10512 ≤ i → i < 10520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10512) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10520_10528 : ∀ i, 10520 ≤ i → i < 10528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10520) (count := 8) (by decide +kernel)

private theorem checked10512_10528 : ∀ i, 10512 ≤ i → i < 10528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10512_10520 checked10520_10528

private theorem checked10496_10528 : ∀ i, 10496 ≤ i → i < 10528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10496_10512 checked10512_10528

set_option maxHeartbeats 2000000 in
private theorem checked10528_10536 : ∀ i, 10528 ≤ i → i < 10536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10528) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10536_10544 : ∀ i, 10536 ≤ i → i < 10544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10536) (count := 8) (by decide +kernel)

private theorem checked10528_10544 : ∀ i, 10528 ≤ i → i < 10544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10528_10536 checked10536_10544

set_option maxHeartbeats 2000000 in
private theorem checked10544_10552 : ∀ i, 10544 ≤ i → i < 10552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10544) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10552_10560 : ∀ i, 10552 ≤ i → i < 10560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10552) (count := 8) (by decide +kernel)

private theorem checked10544_10560 : ∀ i, 10544 ≤ i → i < 10560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10544_10552 checked10552_10560

private theorem checked10528_10560 : ∀ i, 10528 ≤ i → i < 10560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10528_10544 checked10544_10560

private theorem checked10496_10560 : ∀ i, 10496 ≤ i → i < 10560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10496_10528 checked10528_10560

set_option maxHeartbeats 2000000 in
private theorem checked10560_10568 : ∀ i, 10560 ≤ i → i < 10568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10560) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10568_10576 : ∀ i, 10568 ≤ i → i < 10576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10568) (count := 8) (by decide +kernel)

private theorem checked10560_10576 : ∀ i, 10560 ≤ i → i < 10576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10560_10568 checked10568_10576

set_option maxHeartbeats 2000000 in
private theorem checked10576_10584 : ∀ i, 10576 ≤ i → i < 10584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10576) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10584_10592 : ∀ i, 10584 ≤ i → i < 10592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10584) (count := 8) (by decide +kernel)

private theorem checked10576_10592 : ∀ i, 10576 ≤ i → i < 10592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10576_10584 checked10584_10592

private theorem checked10560_10592 : ∀ i, 10560 ≤ i → i < 10592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10560_10576 checked10576_10592

set_option maxHeartbeats 2000000 in
private theorem checked10592_10600 : ∀ i, 10592 ≤ i → i < 10600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10592) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10600_10608 : ∀ i, 10600 ≤ i → i < 10608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10600) (count := 8) (by decide +kernel)

private theorem checked10592_10608 : ∀ i, 10592 ≤ i → i < 10608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10592_10600 checked10600_10608

set_option maxHeartbeats 2000000 in
private theorem checked10608_10616 : ∀ i, 10608 ≤ i → i < 10616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10608) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10616_10624 : ∀ i, 10616 ≤ i → i < 10624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10616) (count := 8) (by decide +kernel)

private theorem checked10608_10624 : ∀ i, 10608 ≤ i → i < 10624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10608_10616 checked10616_10624

private theorem checked10592_10624 : ∀ i, 10592 ≤ i → i < 10624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10592_10608 checked10608_10624

private theorem checked10560_10624 : ∀ i, 10560 ≤ i → i < 10624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10560_10592 checked10592_10624

private theorem checked10496_10624 : ∀ i, 10496 ≤ i → i < 10624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10496_10560 checked10560_10624

set_option maxHeartbeats 2000000 in
private theorem checked10624_10632 : ∀ i, 10624 ≤ i → i < 10632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10624) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10632_10640 : ∀ i, 10632 ≤ i → i < 10640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10632) (count := 8) (by decide +kernel)

private theorem checked10624_10640 : ∀ i, 10624 ≤ i → i < 10640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10624_10632 checked10632_10640

set_option maxHeartbeats 2000000 in
private theorem checked10640_10648 : ∀ i, 10640 ≤ i → i < 10648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10640) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10648_10656 : ∀ i, 10648 ≤ i → i < 10656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10648) (count := 8) (by decide +kernel)

private theorem checked10640_10656 : ∀ i, 10640 ≤ i → i < 10656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10640_10648 checked10648_10656

private theorem checked10624_10656 : ∀ i, 10624 ≤ i → i < 10656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10624_10640 checked10640_10656

set_option maxHeartbeats 2000000 in
private theorem checked10656_10664 : ∀ i, 10656 ≤ i → i < 10664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10656) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10664_10672 : ∀ i, 10664 ≤ i → i < 10672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10664) (count := 8) (by decide +kernel)

private theorem checked10656_10672 : ∀ i, 10656 ≤ i → i < 10672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10656_10664 checked10664_10672

set_option maxHeartbeats 2000000 in
private theorem checked10672_10680 : ∀ i, 10672 ≤ i → i < 10680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10672) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10680_10688 : ∀ i, 10680 ≤ i → i < 10688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10680) (count := 8) (by decide +kernel)

private theorem checked10672_10688 : ∀ i, 10672 ≤ i → i < 10688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10672_10680 checked10680_10688

private theorem checked10656_10688 : ∀ i, 10656 ≤ i → i < 10688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10656_10672 checked10672_10688

private theorem checked10624_10688 : ∀ i, 10624 ≤ i → i < 10688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10624_10656 checked10656_10688

set_option maxHeartbeats 2000000 in
private theorem checked10688_10696 : ∀ i, 10688 ≤ i → i < 10696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10688) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10696_10704 : ∀ i, 10696 ≤ i → i < 10704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10696) (count := 8) (by decide +kernel)

private theorem checked10688_10704 : ∀ i, 10688 ≤ i → i < 10704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10688_10696 checked10696_10704

set_option maxHeartbeats 2000000 in
private theorem checked10704_10712 : ∀ i, 10704 ≤ i → i < 10712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10704) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10712_10720 : ∀ i, 10712 ≤ i → i < 10720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10712) (count := 8) (by decide +kernel)

private theorem checked10704_10720 : ∀ i, 10704 ≤ i → i < 10720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10704_10712 checked10712_10720

private theorem checked10688_10720 : ∀ i, 10688 ≤ i → i < 10720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10688_10704 checked10704_10720

set_option maxHeartbeats 2000000 in
private theorem checked10720_10728 : ∀ i, 10720 ≤ i → i < 10728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10720) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10728_10736 : ∀ i, 10728 ≤ i → i < 10736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10728) (count := 8) (by decide +kernel)

private theorem checked10720_10736 : ∀ i, 10720 ≤ i → i < 10736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10720_10728 checked10728_10736

set_option maxHeartbeats 2000000 in
private theorem checked10736_10744 : ∀ i, 10736 ≤ i → i < 10744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10736) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10744_10752 : ∀ i, 10744 ≤ i → i < 10752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10744) (count := 8) (by decide +kernel)

private theorem checked10736_10752 : ∀ i, 10736 ≤ i → i < 10752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10736_10744 checked10744_10752

private theorem checked10720_10752 : ∀ i, 10720 ≤ i → i < 10752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10720_10736 checked10736_10752

private theorem checked10688_10752 : ∀ i, 10688 ≤ i → i < 10752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10688_10720 checked10720_10752

private theorem checked10624_10752 : ∀ i, 10624 ≤ i → i < 10752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10624_10688 checked10688_10752

private theorem checked10496_10752 : ∀ i, 10496 ≤ i → i < 10752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10496_10624 checked10624_10752

end Part10496

namespace Part10752

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked10752_10760 : ∀ i, 10752 ≤ i → i < 10760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10752) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10760_10768 : ∀ i, 10760 ≤ i → i < 10768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10760) (count := 8) (by decide +kernel)

private theorem checked10752_10768 : ∀ i, 10752 ≤ i → i < 10768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10752_10760 checked10760_10768

set_option maxHeartbeats 2000000 in
private theorem checked10768_10776 : ∀ i, 10768 ≤ i → i < 10776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10768) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10776_10784 : ∀ i, 10776 ≤ i → i < 10784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10776) (count := 8) (by decide +kernel)

private theorem checked10768_10784 : ∀ i, 10768 ≤ i → i < 10784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10768_10776 checked10776_10784

private theorem checked10752_10784 : ∀ i, 10752 ≤ i → i < 10784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10752_10768 checked10768_10784

set_option maxHeartbeats 2000000 in
private theorem checked10784_10792 : ∀ i, 10784 ≤ i → i < 10792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10784) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10792_10800 : ∀ i, 10792 ≤ i → i < 10800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10792) (count := 8) (by decide +kernel)

private theorem checked10784_10800 : ∀ i, 10784 ≤ i → i < 10800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10784_10792 checked10792_10800

set_option maxHeartbeats 2000000 in
private theorem checked10800_10808 : ∀ i, 10800 ≤ i → i < 10808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10800) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10808_10816 : ∀ i, 10808 ≤ i → i < 10816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10808) (count := 8) (by decide +kernel)

private theorem checked10800_10816 : ∀ i, 10800 ≤ i → i < 10816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10800_10808 checked10808_10816

private theorem checked10784_10816 : ∀ i, 10784 ≤ i → i < 10816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10784_10800 checked10800_10816

private theorem checked10752_10816 : ∀ i, 10752 ≤ i → i < 10816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10752_10784 checked10784_10816

set_option maxHeartbeats 2000000 in
private theorem checked10816_10824 : ∀ i, 10816 ≤ i → i < 10824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10816) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10824_10832 : ∀ i, 10824 ≤ i → i < 10832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10824) (count := 8) (by decide +kernel)

private theorem checked10816_10832 : ∀ i, 10816 ≤ i → i < 10832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10816_10824 checked10824_10832

set_option maxHeartbeats 2000000 in
private theorem checked10832_10840 : ∀ i, 10832 ≤ i → i < 10840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10832) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10840_10848 : ∀ i, 10840 ≤ i → i < 10848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10840) (count := 8) (by decide +kernel)

private theorem checked10832_10848 : ∀ i, 10832 ≤ i → i < 10848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10832_10840 checked10840_10848

private theorem checked10816_10848 : ∀ i, 10816 ≤ i → i < 10848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10816_10832 checked10832_10848

set_option maxHeartbeats 2000000 in
private theorem checked10848_10856 : ∀ i, 10848 ≤ i → i < 10856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10848) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10856_10864 : ∀ i, 10856 ≤ i → i < 10864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10856) (count := 8) (by decide +kernel)

private theorem checked10848_10864 : ∀ i, 10848 ≤ i → i < 10864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10848_10856 checked10856_10864

set_option maxHeartbeats 2000000 in
private theorem checked10864_10872 : ∀ i, 10864 ≤ i → i < 10872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10864) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10872_10880 : ∀ i, 10872 ≤ i → i < 10880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10872) (count := 8) (by decide +kernel)

private theorem checked10864_10880 : ∀ i, 10864 ≤ i → i < 10880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10864_10872 checked10872_10880

private theorem checked10848_10880 : ∀ i, 10848 ≤ i → i < 10880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10848_10864 checked10864_10880

private theorem checked10816_10880 : ∀ i, 10816 ≤ i → i < 10880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10816_10848 checked10848_10880

private theorem checked10752_10880 : ∀ i, 10752 ≤ i → i < 10880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10752_10816 checked10816_10880

set_option maxHeartbeats 2000000 in
private theorem checked10880_10888 : ∀ i, 10880 ≤ i → i < 10888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10880) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10888_10896 : ∀ i, 10888 ≤ i → i < 10896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10888) (count := 8) (by decide +kernel)

private theorem checked10880_10896 : ∀ i, 10880 ≤ i → i < 10896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10880_10888 checked10888_10896

set_option maxHeartbeats 2000000 in
private theorem checked10896_10904 : ∀ i, 10896 ≤ i → i < 10904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10896) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10904_10912 : ∀ i, 10904 ≤ i → i < 10912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10904) (count := 8) (by decide +kernel)

private theorem checked10896_10912 : ∀ i, 10896 ≤ i → i < 10912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10896_10904 checked10904_10912

private theorem checked10880_10912 : ∀ i, 10880 ≤ i → i < 10912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10880_10896 checked10896_10912

set_option maxHeartbeats 2000000 in
private theorem checked10912_10920 : ∀ i, 10912 ≤ i → i < 10920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10912) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10920_10928 : ∀ i, 10920 ≤ i → i < 10928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10920) (count := 8) (by decide +kernel)

private theorem checked10912_10928 : ∀ i, 10912 ≤ i → i < 10928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10912_10920 checked10920_10928

set_option maxHeartbeats 2000000 in
private theorem checked10928_10936 : ∀ i, 10928 ≤ i → i < 10936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10928) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10936_10944 : ∀ i, 10936 ≤ i → i < 10944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10936) (count := 8) (by decide +kernel)

private theorem checked10928_10944 : ∀ i, 10928 ≤ i → i < 10944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10928_10936 checked10936_10944

private theorem checked10912_10944 : ∀ i, 10912 ≤ i → i < 10944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10912_10928 checked10928_10944

private theorem checked10880_10944 : ∀ i, 10880 ≤ i → i < 10944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10880_10912 checked10912_10944

set_option maxHeartbeats 2000000 in
private theorem checked10944_10952 : ∀ i, 10944 ≤ i → i < 10952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10944) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10952_10960 : ∀ i, 10952 ≤ i → i < 10960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10952) (count := 8) (by decide +kernel)

private theorem checked10944_10960 : ∀ i, 10944 ≤ i → i < 10960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10944_10952 checked10952_10960

set_option maxHeartbeats 2000000 in
private theorem checked10960_10968 : ∀ i, 10960 ≤ i → i < 10968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10960) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10968_10976 : ∀ i, 10968 ≤ i → i < 10976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10968) (count := 8) (by decide +kernel)

private theorem checked10960_10976 : ∀ i, 10960 ≤ i → i < 10976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10960_10968 checked10968_10976

private theorem checked10944_10976 : ∀ i, 10944 ≤ i → i < 10976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10944_10960 checked10960_10976

set_option maxHeartbeats 2000000 in
private theorem checked10976_10984 : ∀ i, 10976 ≤ i → i < 10984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10976) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked10984_10992 : ∀ i, 10984 ≤ i → i < 10992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10984) (count := 8) (by decide +kernel)

private theorem checked10976_10992 : ∀ i, 10976 ≤ i → i < 10992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10976_10984 checked10984_10992

set_option maxHeartbeats 2000000 in
private theorem checked10992_11000 : ∀ i, 10992 ≤ i → i < 11000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10992) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11000_11008 : ∀ i, 11000 ≤ i → i < 11008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11000) (count := 8) (by decide +kernel)

private theorem checked10992_11008 : ∀ i, 10992 ≤ i → i < 11008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10992_11000 checked11000_11008

private theorem checked10976_11008 : ∀ i, 10976 ≤ i → i < 11008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10976_10992 checked10992_11008

private theorem checked10944_11008 : ∀ i, 10944 ≤ i → i < 11008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10944_10976 checked10976_11008

private theorem checked10880_11008 : ∀ i, 10880 ≤ i → i < 11008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10880_10944 checked10944_11008

private theorem checked10752_11008 : ∀ i, 10752 ≤ i → i < 11008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10752_10880 checked10880_11008

end Part10752

namespace Part11008

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked11008_11016 : ∀ i, 11008 ≤ i → i < 11016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11008) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11016_11024 : ∀ i, 11016 ≤ i → i < 11024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11016) (count := 8) (by decide +kernel)

private theorem checked11008_11024 : ∀ i, 11008 ≤ i → i < 11024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11008_11016 checked11016_11024

set_option maxHeartbeats 2000000 in
private theorem checked11024_11032 : ∀ i, 11024 ≤ i → i < 11032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11024) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11032_11040 : ∀ i, 11032 ≤ i → i < 11040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11032) (count := 8) (by decide +kernel)

private theorem checked11024_11040 : ∀ i, 11024 ≤ i → i < 11040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11024_11032 checked11032_11040

private theorem checked11008_11040 : ∀ i, 11008 ≤ i → i < 11040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11008_11024 checked11024_11040

set_option maxHeartbeats 2000000 in
private theorem checked11040_11048 : ∀ i, 11040 ≤ i → i < 11048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11040) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11048_11056 : ∀ i, 11048 ≤ i → i < 11056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11048) (count := 8) (by decide +kernel)

private theorem checked11040_11056 : ∀ i, 11040 ≤ i → i < 11056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11040_11048 checked11048_11056

set_option maxHeartbeats 2000000 in
private theorem checked11056_11064 : ∀ i, 11056 ≤ i → i < 11064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11056) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11064_11072 : ∀ i, 11064 ≤ i → i < 11072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11064) (count := 8) (by decide +kernel)

private theorem checked11056_11072 : ∀ i, 11056 ≤ i → i < 11072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11056_11064 checked11064_11072

private theorem checked11040_11072 : ∀ i, 11040 ≤ i → i < 11072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11040_11056 checked11056_11072

private theorem checked11008_11072 : ∀ i, 11008 ≤ i → i < 11072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11008_11040 checked11040_11072

set_option maxHeartbeats 2000000 in
private theorem checked11072_11080 : ∀ i, 11072 ≤ i → i < 11080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11072) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11080_11088 : ∀ i, 11080 ≤ i → i < 11088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11080) (count := 8) (by decide +kernel)

private theorem checked11072_11088 : ∀ i, 11072 ≤ i → i < 11088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11072_11080 checked11080_11088

set_option maxHeartbeats 2000000 in
private theorem checked11088_11096 : ∀ i, 11088 ≤ i → i < 11096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11088) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11096_11104 : ∀ i, 11096 ≤ i → i < 11104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11096) (count := 8) (by decide +kernel)

private theorem checked11088_11104 : ∀ i, 11088 ≤ i → i < 11104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11088_11096 checked11096_11104

private theorem checked11072_11104 : ∀ i, 11072 ≤ i → i < 11104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11072_11088 checked11088_11104

set_option maxHeartbeats 2000000 in
private theorem checked11104_11112 : ∀ i, 11104 ≤ i → i < 11112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11104) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11112_11120 : ∀ i, 11112 ≤ i → i < 11120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11112) (count := 8) (by decide +kernel)

private theorem checked11104_11120 : ∀ i, 11104 ≤ i → i < 11120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11104_11112 checked11112_11120

set_option maxHeartbeats 2000000 in
private theorem checked11120_11128 : ∀ i, 11120 ≤ i → i < 11128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11120) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11128_11136 : ∀ i, 11128 ≤ i → i < 11136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11128) (count := 8) (by decide +kernel)

private theorem checked11120_11136 : ∀ i, 11120 ≤ i → i < 11136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11120_11128 checked11128_11136

private theorem checked11104_11136 : ∀ i, 11104 ≤ i → i < 11136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11104_11120 checked11120_11136

private theorem checked11072_11136 : ∀ i, 11072 ≤ i → i < 11136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11072_11104 checked11104_11136

private theorem checked11008_11136 : ∀ i, 11008 ≤ i → i < 11136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11008_11072 checked11072_11136

set_option maxHeartbeats 2000000 in
private theorem checked11136_11144 : ∀ i, 11136 ≤ i → i < 11144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11136) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11144_11152 : ∀ i, 11144 ≤ i → i < 11152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11144) (count := 8) (by decide +kernel)

private theorem checked11136_11152 : ∀ i, 11136 ≤ i → i < 11152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11136_11144 checked11144_11152

set_option maxHeartbeats 2000000 in
private theorem checked11152_11160 : ∀ i, 11152 ≤ i → i < 11160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11152) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11160_11168 : ∀ i, 11160 ≤ i → i < 11168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11160) (count := 8) (by decide +kernel)

private theorem checked11152_11168 : ∀ i, 11152 ≤ i → i < 11168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11152_11160 checked11160_11168

private theorem checked11136_11168 : ∀ i, 11136 ≤ i → i < 11168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11136_11152 checked11152_11168

set_option maxHeartbeats 2000000 in
private theorem checked11168_11176 : ∀ i, 11168 ≤ i → i < 11176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11168) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11176_11184 : ∀ i, 11176 ≤ i → i < 11184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11176) (count := 8) (by decide +kernel)

private theorem checked11168_11184 : ∀ i, 11168 ≤ i → i < 11184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11168_11176 checked11176_11184

set_option maxHeartbeats 2000000 in
private theorem checked11184_11192 : ∀ i, 11184 ≤ i → i < 11192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11184) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11192_11200 : ∀ i, 11192 ≤ i → i < 11200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11192) (count := 8) (by decide +kernel)

private theorem checked11184_11200 : ∀ i, 11184 ≤ i → i < 11200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11184_11192 checked11192_11200

private theorem checked11168_11200 : ∀ i, 11168 ≤ i → i < 11200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11168_11184 checked11184_11200

private theorem checked11136_11200 : ∀ i, 11136 ≤ i → i < 11200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11136_11168 checked11168_11200

set_option maxHeartbeats 2000000 in
private theorem checked11200_11208 : ∀ i, 11200 ≤ i → i < 11208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11200) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11208_11216 : ∀ i, 11208 ≤ i → i < 11216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11208) (count := 8) (by decide +kernel)

private theorem checked11200_11216 : ∀ i, 11200 ≤ i → i < 11216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11200_11208 checked11208_11216

set_option maxHeartbeats 2000000 in
private theorem checked11216_11224 : ∀ i, 11216 ≤ i → i < 11224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11224_11232 : ∀ i, 11224 ≤ i → i < 11232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11224) (count := 8) (by decide +kernel)

private theorem checked11216_11232 : ∀ i, 11216 ≤ i → i < 11232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11216_11224 checked11224_11232

private theorem checked11200_11232 : ∀ i, 11200 ≤ i → i < 11232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11200_11216 checked11216_11232

set_option maxHeartbeats 2000000 in
private theorem checked11232_11240 : ∀ i, 11232 ≤ i → i < 11240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11240_11248 : ∀ i, 11240 ≤ i → i < 11248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11240) (count := 8) (by decide +kernel)

private theorem checked11232_11248 : ∀ i, 11232 ≤ i → i < 11248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11232_11240 checked11240_11248

set_option maxHeartbeats 2000000 in
private theorem checked11248_11256 : ∀ i, 11248 ≤ i → i < 11256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11256_11264 : ∀ i, 11256 ≤ i → i < 11264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11256) (count := 8) (by decide +kernel)

private theorem checked11248_11264 : ∀ i, 11248 ≤ i → i < 11264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11248_11256 checked11256_11264

private theorem checked11232_11264 : ∀ i, 11232 ≤ i → i < 11264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11232_11248 checked11248_11264

private theorem checked11200_11264 : ∀ i, 11200 ≤ i → i < 11264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11200_11232 checked11232_11264

private theorem checked11136_11264 : ∀ i, 11136 ≤ i → i < 11264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11136_11200 checked11200_11264

private theorem checked11008_11264 : ∀ i, 11008 ≤ i → i < 11264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11008_11136 checked11136_11264

end Part11008

theorem checked (i : Nat) (lo : 10240 ≤ i) (hi : i < 11264) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split Part10240.checked10240_10496
  Part10496.checked10496_10752)
  (replay_split Part10752.checked10752_11008
  Part11008.checked11008_11264)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From10240
