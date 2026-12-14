/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns10From10240
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 10240 through 12287. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From10240

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part10240

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked10240_10248 : ∀ i, 10240 ≤ i → i < 10248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10248_10256 : ∀ i, 10248 ≤ i → i < 10256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10248) (count := 8) rfl

private theorem checked10240_10256 : ∀ i, 10240 ≤ i → i < 10256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10240_10248 checked10248_10256

set_option maxHeartbeats 2000000 in
private theorem checked10256_10264 : ∀ i, 10256 ≤ i → i < 10264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10264_10272 : ∀ i, 10264 ≤ i → i < 10272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10264) (count := 8) rfl

private theorem checked10256_10272 : ∀ i, 10256 ≤ i → i < 10272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10256_10264 checked10264_10272

private theorem checked10240_10272 : ∀ i, 10240 ≤ i → i < 10272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10240_10256 checked10256_10272

set_option maxHeartbeats 2000000 in
private theorem checked10272_10280 : ∀ i, 10272 ≤ i → i < 10280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10280_10288 : ∀ i, 10280 ≤ i → i < 10288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10280) (count := 8) rfl

private theorem checked10272_10288 : ∀ i, 10272 ≤ i → i < 10288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10272_10280 checked10280_10288

set_option maxHeartbeats 2000000 in
private theorem checked10288_10296 : ∀ i, 10288 ≤ i → i < 10296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10296_10304 : ∀ i, 10296 ≤ i → i < 10304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10296) (count := 8) rfl

private theorem checked10288_10304 : ∀ i, 10288 ≤ i → i < 10304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10288_10296 checked10296_10304

private theorem checked10272_10304 : ∀ i, 10272 ≤ i → i < 10304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10272_10288 checked10288_10304

private theorem checked10240_10304 : ∀ i, 10240 ≤ i → i < 10304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10240_10272 checked10272_10304

set_option maxHeartbeats 2000000 in
private theorem checked10304_10312 : ∀ i, 10304 ≤ i → i < 10312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10312_10320 : ∀ i, 10312 ≤ i → i < 10320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10312) (count := 8) rfl

private theorem checked10304_10320 : ∀ i, 10304 ≤ i → i < 10320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10304_10312 checked10312_10320

set_option maxHeartbeats 2000000 in
private theorem checked10320_10328 : ∀ i, 10320 ≤ i → i < 10328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10328_10336 : ∀ i, 10328 ≤ i → i < 10336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10328) (count := 8) rfl

private theorem checked10320_10336 : ∀ i, 10320 ≤ i → i < 10336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10320_10328 checked10328_10336

private theorem checked10304_10336 : ∀ i, 10304 ≤ i → i < 10336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10304_10320 checked10320_10336

set_option maxHeartbeats 2000000 in
private theorem checked10336_10344 : ∀ i, 10336 ≤ i → i < 10344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10344_10352 : ∀ i, 10344 ≤ i → i < 10352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10344) (count := 8) rfl

private theorem checked10336_10352 : ∀ i, 10336 ≤ i → i < 10352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10336_10344 checked10344_10352

set_option maxHeartbeats 2000000 in
private theorem checked10352_10360 : ∀ i, 10352 ≤ i → i < 10360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10360_10368 : ∀ i, 10360 ≤ i → i < 10368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10360) (count := 8) rfl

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
  checkBlock_sound (start := 10368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10376_10384 : ∀ i, 10376 ≤ i → i < 10384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10376) (count := 8) rfl

private theorem checked10368_10384 : ∀ i, 10368 ≤ i → i < 10384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10368_10376 checked10376_10384

set_option maxHeartbeats 2000000 in
private theorem checked10384_10392 : ∀ i, 10384 ≤ i → i < 10392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10392_10400 : ∀ i, 10392 ≤ i → i < 10400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10392) (count := 8) rfl

private theorem checked10384_10400 : ∀ i, 10384 ≤ i → i < 10400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10384_10392 checked10392_10400

private theorem checked10368_10400 : ∀ i, 10368 ≤ i → i < 10400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10368_10384 checked10384_10400

set_option maxHeartbeats 2000000 in
private theorem checked10400_10408 : ∀ i, 10400 ≤ i → i < 10408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10408_10416 : ∀ i, 10408 ≤ i → i < 10416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10408) (count := 8) rfl

private theorem checked10400_10416 : ∀ i, 10400 ≤ i → i < 10416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10400_10408 checked10408_10416

set_option maxHeartbeats 2000000 in
private theorem checked10416_10424 : ∀ i, 10416 ≤ i → i < 10424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10424_10432 : ∀ i, 10424 ≤ i → i < 10432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10424) (count := 8) rfl

private theorem checked10416_10432 : ∀ i, 10416 ≤ i → i < 10432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10416_10424 checked10424_10432

private theorem checked10400_10432 : ∀ i, 10400 ≤ i → i < 10432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10400_10416 checked10416_10432

private theorem checked10368_10432 : ∀ i, 10368 ≤ i → i < 10432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10368_10400 checked10400_10432

set_option maxHeartbeats 2000000 in
private theorem checked10432_10440 : ∀ i, 10432 ≤ i → i < 10440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10440_10448 : ∀ i, 10440 ≤ i → i < 10448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10440) (count := 8) rfl

private theorem checked10432_10448 : ∀ i, 10432 ≤ i → i < 10448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10432_10440 checked10440_10448

set_option maxHeartbeats 2000000 in
private theorem checked10448_10456 : ∀ i, 10448 ≤ i → i < 10456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10456_10464 : ∀ i, 10456 ≤ i → i < 10464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10456) (count := 8) rfl

private theorem checked10448_10464 : ∀ i, 10448 ≤ i → i < 10464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10448_10456 checked10456_10464

private theorem checked10432_10464 : ∀ i, 10432 ≤ i → i < 10464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10432_10448 checked10448_10464

set_option maxHeartbeats 2000000 in
private theorem checked10464_10472 : ∀ i, 10464 ≤ i → i < 10472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10472_10480 : ∀ i, 10472 ≤ i → i < 10480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10472) (count := 8) rfl

private theorem checked10464_10480 : ∀ i, 10464 ≤ i → i < 10480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10464_10472 checked10472_10480

set_option maxHeartbeats 2000000 in
private theorem checked10480_10488 : ∀ i, 10480 ≤ i → i < 10488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10488_10496 : ∀ i, 10488 ≤ i → i < 10496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10488) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked10496_10504 : ∀ i, 10496 ≤ i → i < 10504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10504_10512 : ∀ i, 10504 ≤ i → i < 10512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10504) (count := 8) rfl

private theorem checked10496_10512 : ∀ i, 10496 ≤ i → i < 10512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10496_10504 checked10504_10512

set_option maxHeartbeats 2000000 in
private theorem checked10512_10520 : ∀ i, 10512 ≤ i → i < 10520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10520_10528 : ∀ i, 10520 ≤ i → i < 10528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10520) (count := 8) rfl

private theorem checked10512_10528 : ∀ i, 10512 ≤ i → i < 10528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10512_10520 checked10520_10528

private theorem checked10496_10528 : ∀ i, 10496 ≤ i → i < 10528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10496_10512 checked10512_10528

set_option maxHeartbeats 2000000 in
private theorem checked10528_10536 : ∀ i, 10528 ≤ i → i < 10536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10536_10544 : ∀ i, 10536 ≤ i → i < 10544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10536) (count := 8) rfl

private theorem checked10528_10544 : ∀ i, 10528 ≤ i → i < 10544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10528_10536 checked10536_10544

set_option maxHeartbeats 2000000 in
private theorem checked10544_10552 : ∀ i, 10544 ≤ i → i < 10552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10552_10560 : ∀ i, 10552 ≤ i → i < 10560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10552) (count := 8) rfl

private theorem checked10544_10560 : ∀ i, 10544 ≤ i → i < 10560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10544_10552 checked10552_10560

private theorem checked10528_10560 : ∀ i, 10528 ≤ i → i < 10560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10528_10544 checked10544_10560

private theorem checked10496_10560 : ∀ i, 10496 ≤ i → i < 10560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10496_10528 checked10528_10560

set_option maxHeartbeats 2000000 in
private theorem checked10560_10568 : ∀ i, 10560 ≤ i → i < 10568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10568_10576 : ∀ i, 10568 ≤ i → i < 10576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10568) (count := 8) rfl

private theorem checked10560_10576 : ∀ i, 10560 ≤ i → i < 10576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10560_10568 checked10568_10576

set_option maxHeartbeats 2000000 in
private theorem checked10576_10584 : ∀ i, 10576 ≤ i → i < 10584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10584_10592 : ∀ i, 10584 ≤ i → i < 10592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10584) (count := 8) rfl

private theorem checked10576_10592 : ∀ i, 10576 ≤ i → i < 10592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10576_10584 checked10584_10592

private theorem checked10560_10592 : ∀ i, 10560 ≤ i → i < 10592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10560_10576 checked10576_10592

set_option maxHeartbeats 2000000 in
private theorem checked10592_10600 : ∀ i, 10592 ≤ i → i < 10600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10600_10608 : ∀ i, 10600 ≤ i → i < 10608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10600) (count := 8) rfl

private theorem checked10592_10608 : ∀ i, 10592 ≤ i → i < 10608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10592_10600 checked10600_10608

set_option maxHeartbeats 2000000 in
private theorem checked10608_10616 : ∀ i, 10608 ≤ i → i < 10616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10616_10624 : ∀ i, 10616 ≤ i → i < 10624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10616) (count := 8) rfl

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
  checkBlock_sound (start := 10624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10632_10640 : ∀ i, 10632 ≤ i → i < 10640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10632) (count := 8) rfl

private theorem checked10624_10640 : ∀ i, 10624 ≤ i → i < 10640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10624_10632 checked10632_10640

set_option maxHeartbeats 2000000 in
private theorem checked10640_10648 : ∀ i, 10640 ≤ i → i < 10648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10648_10656 : ∀ i, 10648 ≤ i → i < 10656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10648) (count := 8) rfl

private theorem checked10640_10656 : ∀ i, 10640 ≤ i → i < 10656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10640_10648 checked10648_10656

private theorem checked10624_10656 : ∀ i, 10624 ≤ i → i < 10656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10624_10640 checked10640_10656

set_option maxHeartbeats 2000000 in
private theorem checked10656_10664 : ∀ i, 10656 ≤ i → i < 10664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10664_10672 : ∀ i, 10664 ≤ i → i < 10672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10664) (count := 8) rfl

private theorem checked10656_10672 : ∀ i, 10656 ≤ i → i < 10672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10656_10664 checked10664_10672

set_option maxHeartbeats 2000000 in
private theorem checked10672_10680 : ∀ i, 10672 ≤ i → i < 10680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10680_10688 : ∀ i, 10680 ≤ i → i < 10688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10680) (count := 8) rfl

private theorem checked10672_10688 : ∀ i, 10672 ≤ i → i < 10688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10672_10680 checked10680_10688

private theorem checked10656_10688 : ∀ i, 10656 ≤ i → i < 10688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10656_10672 checked10672_10688

private theorem checked10624_10688 : ∀ i, 10624 ≤ i → i < 10688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10624_10656 checked10656_10688

set_option maxHeartbeats 2000000 in
private theorem checked10688_10696 : ∀ i, 10688 ≤ i → i < 10696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10696_10704 : ∀ i, 10696 ≤ i → i < 10704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10696) (count := 8) rfl

private theorem checked10688_10704 : ∀ i, 10688 ≤ i → i < 10704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10688_10696 checked10696_10704

set_option maxHeartbeats 2000000 in
private theorem checked10704_10712 : ∀ i, 10704 ≤ i → i < 10712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10712_10720 : ∀ i, 10712 ≤ i → i < 10720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10712) (count := 8) rfl

private theorem checked10704_10720 : ∀ i, 10704 ≤ i → i < 10720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10704_10712 checked10712_10720

private theorem checked10688_10720 : ∀ i, 10688 ≤ i → i < 10720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10688_10704 checked10704_10720

set_option maxHeartbeats 2000000 in
private theorem checked10720_10728 : ∀ i, 10720 ≤ i → i < 10728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10728_10736 : ∀ i, 10728 ≤ i → i < 10736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10728) (count := 8) rfl

private theorem checked10720_10736 : ∀ i, 10720 ≤ i → i < 10736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10720_10728 checked10728_10736

set_option maxHeartbeats 2000000 in
private theorem checked10736_10744 : ∀ i, 10736 ≤ i → i < 10744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10744_10752 : ∀ i, 10744 ≤ i → i < 10752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10744) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked10752_10760 : ∀ i, 10752 ≤ i → i < 10760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10760_10768 : ∀ i, 10760 ≤ i → i < 10768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10760) (count := 8) rfl

private theorem checked10752_10768 : ∀ i, 10752 ≤ i → i < 10768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10752_10760 checked10760_10768

set_option maxHeartbeats 2000000 in
private theorem checked10768_10776 : ∀ i, 10768 ≤ i → i < 10776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10776_10784 : ∀ i, 10776 ≤ i → i < 10784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10776) (count := 8) rfl

private theorem checked10768_10784 : ∀ i, 10768 ≤ i → i < 10784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10768_10776 checked10776_10784

private theorem checked10752_10784 : ∀ i, 10752 ≤ i → i < 10784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10752_10768 checked10768_10784

set_option maxHeartbeats 2000000 in
private theorem checked10784_10792 : ∀ i, 10784 ≤ i → i < 10792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10792_10800 : ∀ i, 10792 ≤ i → i < 10800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10792) (count := 8) rfl

private theorem checked10784_10800 : ∀ i, 10784 ≤ i → i < 10800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10784_10792 checked10792_10800

set_option maxHeartbeats 2000000 in
private theorem checked10800_10808 : ∀ i, 10800 ≤ i → i < 10808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10808_10816 : ∀ i, 10808 ≤ i → i < 10816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10808) (count := 8) rfl

private theorem checked10800_10816 : ∀ i, 10800 ≤ i → i < 10816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10800_10808 checked10808_10816

private theorem checked10784_10816 : ∀ i, 10784 ≤ i → i < 10816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10784_10800 checked10800_10816

private theorem checked10752_10816 : ∀ i, 10752 ≤ i → i < 10816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10752_10784 checked10784_10816

set_option maxHeartbeats 2000000 in
private theorem checked10816_10824 : ∀ i, 10816 ≤ i → i < 10824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10824_10832 : ∀ i, 10824 ≤ i → i < 10832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10824) (count := 8) rfl

private theorem checked10816_10832 : ∀ i, 10816 ≤ i → i < 10832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10816_10824 checked10824_10832

set_option maxHeartbeats 2000000 in
private theorem checked10832_10840 : ∀ i, 10832 ≤ i → i < 10840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10840_10848 : ∀ i, 10840 ≤ i → i < 10848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10840) (count := 8) rfl

private theorem checked10832_10848 : ∀ i, 10832 ≤ i → i < 10848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10832_10840 checked10840_10848

private theorem checked10816_10848 : ∀ i, 10816 ≤ i → i < 10848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10816_10832 checked10832_10848

set_option maxHeartbeats 2000000 in
private theorem checked10848_10856 : ∀ i, 10848 ≤ i → i < 10856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10856_10864 : ∀ i, 10856 ≤ i → i < 10864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10856) (count := 8) rfl

private theorem checked10848_10864 : ∀ i, 10848 ≤ i → i < 10864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10848_10856 checked10856_10864

set_option maxHeartbeats 2000000 in
private theorem checked10864_10872 : ∀ i, 10864 ≤ i → i < 10872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10872_10880 : ∀ i, 10872 ≤ i → i < 10880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10872) (count := 8) rfl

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
  checkBlock_sound (start := 10880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10888_10896 : ∀ i, 10888 ≤ i → i < 10896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10888) (count := 8) rfl

private theorem checked10880_10896 : ∀ i, 10880 ≤ i → i < 10896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10880_10888 checked10888_10896

set_option maxHeartbeats 2000000 in
private theorem checked10896_10904 : ∀ i, 10896 ≤ i → i < 10904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10904_10912 : ∀ i, 10904 ≤ i → i < 10912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10904) (count := 8) rfl

private theorem checked10896_10912 : ∀ i, 10896 ≤ i → i < 10912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10896_10904 checked10904_10912

private theorem checked10880_10912 : ∀ i, 10880 ≤ i → i < 10912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10880_10896 checked10896_10912

set_option maxHeartbeats 2000000 in
private theorem checked10912_10920 : ∀ i, 10912 ≤ i → i < 10920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10920_10928 : ∀ i, 10920 ≤ i → i < 10928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10920) (count := 8) rfl

private theorem checked10912_10928 : ∀ i, 10912 ≤ i → i < 10928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10912_10920 checked10920_10928

set_option maxHeartbeats 2000000 in
private theorem checked10928_10936 : ∀ i, 10928 ≤ i → i < 10936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10936_10944 : ∀ i, 10936 ≤ i → i < 10944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10936) (count := 8) rfl

private theorem checked10928_10944 : ∀ i, 10928 ≤ i → i < 10944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10928_10936 checked10936_10944

private theorem checked10912_10944 : ∀ i, 10912 ≤ i → i < 10944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10912_10928 checked10928_10944

private theorem checked10880_10944 : ∀ i, 10880 ≤ i → i < 10944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10880_10912 checked10912_10944

set_option maxHeartbeats 2000000 in
private theorem checked10944_10952 : ∀ i, 10944 ≤ i → i < 10952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10952_10960 : ∀ i, 10952 ≤ i → i < 10960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10952) (count := 8) rfl

private theorem checked10944_10960 : ∀ i, 10944 ≤ i → i < 10960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10944_10952 checked10952_10960

set_option maxHeartbeats 2000000 in
private theorem checked10960_10968 : ∀ i, 10960 ≤ i → i < 10968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10968_10976 : ∀ i, 10968 ≤ i → i < 10976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10968) (count := 8) rfl

private theorem checked10960_10976 : ∀ i, 10960 ≤ i → i < 10976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10960_10968 checked10968_10976

private theorem checked10944_10976 : ∀ i, 10944 ≤ i → i < 10976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10944_10960 checked10960_10976

set_option maxHeartbeats 2000000 in
private theorem checked10976_10984 : ∀ i, 10976 ≤ i → i < 10984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10984_10992 : ∀ i, 10984 ≤ i → i < 10992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10984) (count := 8) rfl

private theorem checked10976_10992 : ∀ i, 10976 ≤ i → i < 10992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked10976_10984 checked10984_10992

set_option maxHeartbeats 2000000 in
private theorem checked10992_11000 : ∀ i, 10992 ≤ i → i < 11000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 10992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11000_11008 : ∀ i, 11000 ≤ i → i < 11008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11000) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked11008_11016 : ∀ i, 11008 ≤ i → i < 11016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11016_11024 : ∀ i, 11016 ≤ i → i < 11024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11016) (count := 8) rfl

private theorem checked11008_11024 : ∀ i, 11008 ≤ i → i < 11024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11008_11016 checked11016_11024

set_option maxHeartbeats 2000000 in
private theorem checked11024_11032 : ∀ i, 11024 ≤ i → i < 11032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11032_11040 : ∀ i, 11032 ≤ i → i < 11040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11032) (count := 8) rfl

private theorem checked11024_11040 : ∀ i, 11024 ≤ i → i < 11040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11024_11032 checked11032_11040

private theorem checked11008_11040 : ∀ i, 11008 ≤ i → i < 11040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11008_11024 checked11024_11040

set_option maxHeartbeats 2000000 in
private theorem checked11040_11048 : ∀ i, 11040 ≤ i → i < 11048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11048_11056 : ∀ i, 11048 ≤ i → i < 11056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11048) (count := 8) rfl

private theorem checked11040_11056 : ∀ i, 11040 ≤ i → i < 11056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11040_11048 checked11048_11056

set_option maxHeartbeats 2000000 in
private theorem checked11056_11064 : ∀ i, 11056 ≤ i → i < 11064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11064_11072 : ∀ i, 11064 ≤ i → i < 11072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11064) (count := 8) rfl

private theorem checked11056_11072 : ∀ i, 11056 ≤ i → i < 11072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11056_11064 checked11064_11072

private theorem checked11040_11072 : ∀ i, 11040 ≤ i → i < 11072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11040_11056 checked11056_11072

private theorem checked11008_11072 : ∀ i, 11008 ≤ i → i < 11072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11008_11040 checked11040_11072

set_option maxHeartbeats 2000000 in
private theorem checked11072_11080 : ∀ i, 11072 ≤ i → i < 11080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11080_11088 : ∀ i, 11080 ≤ i → i < 11088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11080) (count := 8) rfl

private theorem checked11072_11088 : ∀ i, 11072 ≤ i → i < 11088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11072_11080 checked11080_11088

set_option maxHeartbeats 2000000 in
private theorem checked11088_11096 : ∀ i, 11088 ≤ i → i < 11096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11096_11104 : ∀ i, 11096 ≤ i → i < 11104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11096) (count := 8) rfl

private theorem checked11088_11104 : ∀ i, 11088 ≤ i → i < 11104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11088_11096 checked11096_11104

private theorem checked11072_11104 : ∀ i, 11072 ≤ i → i < 11104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11072_11088 checked11088_11104

set_option maxHeartbeats 2000000 in
private theorem checked11104_11112 : ∀ i, 11104 ≤ i → i < 11112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11112_11120 : ∀ i, 11112 ≤ i → i < 11120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11112) (count := 8) rfl

private theorem checked11104_11120 : ∀ i, 11104 ≤ i → i < 11120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11104_11112 checked11112_11120

set_option maxHeartbeats 2000000 in
private theorem checked11120_11128 : ∀ i, 11120 ≤ i → i < 11128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11128_11136 : ∀ i, 11128 ≤ i → i < 11136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11128) (count := 8) rfl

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
  checkBlock_sound (start := 11136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11144_11152 : ∀ i, 11144 ≤ i → i < 11152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11144) (count := 8) rfl

private theorem checked11136_11152 : ∀ i, 11136 ≤ i → i < 11152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11136_11144 checked11144_11152

set_option maxHeartbeats 2000000 in
private theorem checked11152_11160 : ∀ i, 11152 ≤ i → i < 11160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11160_11168 : ∀ i, 11160 ≤ i → i < 11168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11160) (count := 8) rfl

private theorem checked11152_11168 : ∀ i, 11152 ≤ i → i < 11168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11152_11160 checked11160_11168

private theorem checked11136_11168 : ∀ i, 11136 ≤ i → i < 11168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11136_11152 checked11152_11168

set_option maxHeartbeats 2000000 in
private theorem checked11168_11176 : ∀ i, 11168 ≤ i → i < 11176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11176_11184 : ∀ i, 11176 ≤ i → i < 11184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11176) (count := 8) rfl

private theorem checked11168_11184 : ∀ i, 11168 ≤ i → i < 11184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11168_11176 checked11176_11184

set_option maxHeartbeats 2000000 in
private theorem checked11184_11192 : ∀ i, 11184 ≤ i → i < 11192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11192_11200 : ∀ i, 11192 ≤ i → i < 11200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11192) (count := 8) rfl

private theorem checked11184_11200 : ∀ i, 11184 ≤ i → i < 11200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11184_11192 checked11192_11200

private theorem checked11168_11200 : ∀ i, 11168 ≤ i → i < 11200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11168_11184 checked11184_11200

private theorem checked11136_11200 : ∀ i, 11136 ≤ i → i < 11200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11136_11168 checked11168_11200

set_option maxHeartbeats 2000000 in
private theorem checked11200_11208 : ∀ i, 11200 ≤ i → i < 11208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11208_11216 : ∀ i, 11208 ≤ i → i < 11216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11208) (count := 8) rfl

private theorem checked11200_11216 : ∀ i, 11200 ≤ i → i < 11216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11200_11208 checked11208_11216

set_option maxHeartbeats 2000000 in
private theorem checked11216_11224 : ∀ i, 11216 ≤ i → i < 11224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11224_11232 : ∀ i, 11224 ≤ i → i < 11232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11224) (count := 8) rfl

private theorem checked11216_11232 : ∀ i, 11216 ≤ i → i < 11232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11216_11224 checked11224_11232

private theorem checked11200_11232 : ∀ i, 11200 ≤ i → i < 11232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11200_11216 checked11216_11232

set_option maxHeartbeats 2000000 in
private theorem checked11232_11240 : ∀ i, 11232 ≤ i → i < 11240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11240_11248 : ∀ i, 11240 ≤ i → i < 11248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11240) (count := 8) rfl

private theorem checked11232_11248 : ∀ i, 11232 ≤ i → i < 11248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11232_11240 checked11240_11248

set_option maxHeartbeats 2000000 in
private theorem checked11248_11256 : ∀ i, 11248 ≤ i → i < 11256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11256_11264 : ∀ i, 11256 ≤ i → i < 11264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11256) (count := 8) rfl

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

namespace Part11264

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked11264_11272 : ∀ i, 11264 ≤ i → i < 11272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11272_11280 : ∀ i, 11272 ≤ i → i < 11280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11272) (count := 8) rfl

private theorem checked11264_11280 : ∀ i, 11264 ≤ i → i < 11280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11264_11272 checked11272_11280

set_option maxHeartbeats 2000000 in
private theorem checked11280_11288 : ∀ i, 11280 ≤ i → i < 11288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11288_11296 : ∀ i, 11288 ≤ i → i < 11296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11288) (count := 8) rfl

private theorem checked11280_11296 : ∀ i, 11280 ≤ i → i < 11296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11280_11288 checked11288_11296

private theorem checked11264_11296 : ∀ i, 11264 ≤ i → i < 11296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11264_11280 checked11280_11296

set_option maxHeartbeats 2000000 in
private theorem checked11296_11304 : ∀ i, 11296 ≤ i → i < 11304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11304_11312 : ∀ i, 11304 ≤ i → i < 11312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11304) (count := 8) rfl

private theorem checked11296_11312 : ∀ i, 11296 ≤ i → i < 11312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11296_11304 checked11304_11312

set_option maxHeartbeats 2000000 in
private theorem checked11312_11320 : ∀ i, 11312 ≤ i → i < 11320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11320_11328 : ∀ i, 11320 ≤ i → i < 11328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11320) (count := 8) rfl

private theorem checked11312_11328 : ∀ i, 11312 ≤ i → i < 11328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11312_11320 checked11320_11328

private theorem checked11296_11328 : ∀ i, 11296 ≤ i → i < 11328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11296_11312 checked11312_11328

private theorem checked11264_11328 : ∀ i, 11264 ≤ i → i < 11328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11264_11296 checked11296_11328

set_option maxHeartbeats 2000000 in
private theorem checked11328_11336 : ∀ i, 11328 ≤ i → i < 11336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11336_11344 : ∀ i, 11336 ≤ i → i < 11344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11336) (count := 8) rfl

private theorem checked11328_11344 : ∀ i, 11328 ≤ i → i < 11344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11328_11336 checked11336_11344

set_option maxHeartbeats 2000000 in
private theorem checked11344_11352 : ∀ i, 11344 ≤ i → i < 11352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11352_11360 : ∀ i, 11352 ≤ i → i < 11360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11352) (count := 8) rfl

private theorem checked11344_11360 : ∀ i, 11344 ≤ i → i < 11360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11344_11352 checked11352_11360

private theorem checked11328_11360 : ∀ i, 11328 ≤ i → i < 11360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11328_11344 checked11344_11360

set_option maxHeartbeats 2000000 in
private theorem checked11360_11368 : ∀ i, 11360 ≤ i → i < 11368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11368_11376 : ∀ i, 11368 ≤ i → i < 11376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11368) (count := 8) rfl

private theorem checked11360_11376 : ∀ i, 11360 ≤ i → i < 11376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11360_11368 checked11368_11376

set_option maxHeartbeats 2000000 in
private theorem checked11376_11384 : ∀ i, 11376 ≤ i → i < 11384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11384_11392 : ∀ i, 11384 ≤ i → i < 11392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11384) (count := 8) rfl

private theorem checked11376_11392 : ∀ i, 11376 ≤ i → i < 11392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11376_11384 checked11384_11392

private theorem checked11360_11392 : ∀ i, 11360 ≤ i → i < 11392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11360_11376 checked11376_11392

private theorem checked11328_11392 : ∀ i, 11328 ≤ i → i < 11392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11328_11360 checked11360_11392

private theorem checked11264_11392 : ∀ i, 11264 ≤ i → i < 11392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11264_11328 checked11328_11392

set_option maxHeartbeats 2000000 in
private theorem checked11392_11400 : ∀ i, 11392 ≤ i → i < 11400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11400_11408 : ∀ i, 11400 ≤ i → i < 11408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11400) (count := 8) rfl

private theorem checked11392_11408 : ∀ i, 11392 ≤ i → i < 11408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11392_11400 checked11400_11408

set_option maxHeartbeats 2000000 in
private theorem checked11408_11416 : ∀ i, 11408 ≤ i → i < 11416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11416_11424 : ∀ i, 11416 ≤ i → i < 11424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11416) (count := 8) rfl

private theorem checked11408_11424 : ∀ i, 11408 ≤ i → i < 11424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11408_11416 checked11416_11424

private theorem checked11392_11424 : ∀ i, 11392 ≤ i → i < 11424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11392_11408 checked11408_11424

set_option maxHeartbeats 2000000 in
private theorem checked11424_11432 : ∀ i, 11424 ≤ i → i < 11432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11432_11440 : ∀ i, 11432 ≤ i → i < 11440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11432) (count := 8) rfl

private theorem checked11424_11440 : ∀ i, 11424 ≤ i → i < 11440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11424_11432 checked11432_11440

set_option maxHeartbeats 2000000 in
private theorem checked11440_11448 : ∀ i, 11440 ≤ i → i < 11448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11448_11456 : ∀ i, 11448 ≤ i → i < 11456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11448) (count := 8) rfl

private theorem checked11440_11456 : ∀ i, 11440 ≤ i → i < 11456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11440_11448 checked11448_11456

private theorem checked11424_11456 : ∀ i, 11424 ≤ i → i < 11456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11424_11440 checked11440_11456

private theorem checked11392_11456 : ∀ i, 11392 ≤ i → i < 11456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11392_11424 checked11424_11456

set_option maxHeartbeats 2000000 in
private theorem checked11456_11464 : ∀ i, 11456 ≤ i → i < 11464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11464_11472 : ∀ i, 11464 ≤ i → i < 11472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11464) (count := 8) rfl

private theorem checked11456_11472 : ∀ i, 11456 ≤ i → i < 11472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11456_11464 checked11464_11472

set_option maxHeartbeats 2000000 in
private theorem checked11472_11480 : ∀ i, 11472 ≤ i → i < 11480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11480_11488 : ∀ i, 11480 ≤ i → i < 11488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11480) (count := 8) rfl

private theorem checked11472_11488 : ∀ i, 11472 ≤ i → i < 11488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11472_11480 checked11480_11488

private theorem checked11456_11488 : ∀ i, 11456 ≤ i → i < 11488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11456_11472 checked11472_11488

set_option maxHeartbeats 2000000 in
private theorem checked11488_11496 : ∀ i, 11488 ≤ i → i < 11496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11496_11504 : ∀ i, 11496 ≤ i → i < 11504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11496) (count := 8) rfl

private theorem checked11488_11504 : ∀ i, 11488 ≤ i → i < 11504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11488_11496 checked11496_11504

set_option maxHeartbeats 2000000 in
private theorem checked11504_11512 : ∀ i, 11504 ≤ i → i < 11512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11512_11520 : ∀ i, 11512 ≤ i → i < 11520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11512) (count := 8) rfl

private theorem checked11504_11520 : ∀ i, 11504 ≤ i → i < 11520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11504_11512 checked11512_11520

private theorem checked11488_11520 : ∀ i, 11488 ≤ i → i < 11520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11488_11504 checked11504_11520

private theorem checked11456_11520 : ∀ i, 11456 ≤ i → i < 11520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11456_11488 checked11488_11520

private theorem checked11392_11520 : ∀ i, 11392 ≤ i → i < 11520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11392_11456 checked11456_11520

private theorem checked11264_11520 : ∀ i, 11264 ≤ i → i < 11520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11264_11392 checked11392_11520

end Part11264

namespace Part11520

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked11520_11528 : ∀ i, 11520 ≤ i → i < 11528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11528_11536 : ∀ i, 11528 ≤ i → i < 11536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11528) (count := 8) rfl

private theorem checked11520_11536 : ∀ i, 11520 ≤ i → i < 11536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11520_11528 checked11528_11536

set_option maxHeartbeats 2000000 in
private theorem checked11536_11544 : ∀ i, 11536 ≤ i → i < 11544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11544_11552 : ∀ i, 11544 ≤ i → i < 11552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11544) (count := 8) rfl

private theorem checked11536_11552 : ∀ i, 11536 ≤ i → i < 11552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11536_11544 checked11544_11552

private theorem checked11520_11552 : ∀ i, 11520 ≤ i → i < 11552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11520_11536 checked11536_11552

set_option maxHeartbeats 2000000 in
private theorem checked11552_11560 : ∀ i, 11552 ≤ i → i < 11560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11560_11568 : ∀ i, 11560 ≤ i → i < 11568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11560) (count := 8) rfl

private theorem checked11552_11568 : ∀ i, 11552 ≤ i → i < 11568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11552_11560 checked11560_11568

set_option maxHeartbeats 2000000 in
private theorem checked11568_11576 : ∀ i, 11568 ≤ i → i < 11576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11576_11584 : ∀ i, 11576 ≤ i → i < 11584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11576) (count := 8) rfl

private theorem checked11568_11584 : ∀ i, 11568 ≤ i → i < 11584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11568_11576 checked11576_11584

private theorem checked11552_11584 : ∀ i, 11552 ≤ i → i < 11584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11552_11568 checked11568_11584

private theorem checked11520_11584 : ∀ i, 11520 ≤ i → i < 11584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11520_11552 checked11552_11584

set_option maxHeartbeats 2000000 in
private theorem checked11584_11592 : ∀ i, 11584 ≤ i → i < 11592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11592_11600 : ∀ i, 11592 ≤ i → i < 11600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11592) (count := 8) rfl

private theorem checked11584_11600 : ∀ i, 11584 ≤ i → i < 11600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11584_11592 checked11592_11600

set_option maxHeartbeats 2000000 in
private theorem checked11600_11608 : ∀ i, 11600 ≤ i → i < 11608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11608_11616 : ∀ i, 11608 ≤ i → i < 11616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11608) (count := 8) rfl

private theorem checked11600_11616 : ∀ i, 11600 ≤ i → i < 11616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11600_11608 checked11608_11616

private theorem checked11584_11616 : ∀ i, 11584 ≤ i → i < 11616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11584_11600 checked11600_11616

set_option maxHeartbeats 2000000 in
private theorem checked11616_11624 : ∀ i, 11616 ≤ i → i < 11624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11624_11632 : ∀ i, 11624 ≤ i → i < 11632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11624) (count := 8) rfl

private theorem checked11616_11632 : ∀ i, 11616 ≤ i → i < 11632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11616_11624 checked11624_11632

set_option maxHeartbeats 2000000 in
private theorem checked11632_11640 : ∀ i, 11632 ≤ i → i < 11640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11640_11648 : ∀ i, 11640 ≤ i → i < 11648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11640) (count := 8) rfl

private theorem checked11632_11648 : ∀ i, 11632 ≤ i → i < 11648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11632_11640 checked11640_11648

private theorem checked11616_11648 : ∀ i, 11616 ≤ i → i < 11648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11616_11632 checked11632_11648

private theorem checked11584_11648 : ∀ i, 11584 ≤ i → i < 11648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11584_11616 checked11616_11648

private theorem checked11520_11648 : ∀ i, 11520 ≤ i → i < 11648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11520_11584 checked11584_11648

set_option maxHeartbeats 2000000 in
private theorem checked11648_11656 : ∀ i, 11648 ≤ i → i < 11656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11656_11664 : ∀ i, 11656 ≤ i → i < 11664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11656) (count := 8) rfl

private theorem checked11648_11664 : ∀ i, 11648 ≤ i → i < 11664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11648_11656 checked11656_11664

set_option maxHeartbeats 2000000 in
private theorem checked11664_11672 : ∀ i, 11664 ≤ i → i < 11672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11672_11680 : ∀ i, 11672 ≤ i → i < 11680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11672) (count := 8) rfl

private theorem checked11664_11680 : ∀ i, 11664 ≤ i → i < 11680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11664_11672 checked11672_11680

private theorem checked11648_11680 : ∀ i, 11648 ≤ i → i < 11680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11648_11664 checked11664_11680

set_option maxHeartbeats 2000000 in
private theorem checked11680_11688 : ∀ i, 11680 ≤ i → i < 11688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11688_11696 : ∀ i, 11688 ≤ i → i < 11696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11688) (count := 8) rfl

private theorem checked11680_11696 : ∀ i, 11680 ≤ i → i < 11696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11680_11688 checked11688_11696

set_option maxHeartbeats 2000000 in
private theorem checked11696_11704 : ∀ i, 11696 ≤ i → i < 11704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11704_11712 : ∀ i, 11704 ≤ i → i < 11712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11704) (count := 8) rfl

private theorem checked11696_11712 : ∀ i, 11696 ≤ i → i < 11712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11696_11704 checked11704_11712

private theorem checked11680_11712 : ∀ i, 11680 ≤ i → i < 11712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11680_11696 checked11696_11712

private theorem checked11648_11712 : ∀ i, 11648 ≤ i → i < 11712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11648_11680 checked11680_11712

set_option maxHeartbeats 2000000 in
private theorem checked11712_11720 : ∀ i, 11712 ≤ i → i < 11720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11720_11728 : ∀ i, 11720 ≤ i → i < 11728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11720) (count := 8) rfl

private theorem checked11712_11728 : ∀ i, 11712 ≤ i → i < 11728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11712_11720 checked11720_11728

set_option maxHeartbeats 2000000 in
private theorem checked11728_11736 : ∀ i, 11728 ≤ i → i < 11736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11736_11744 : ∀ i, 11736 ≤ i → i < 11744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11736) (count := 8) rfl

private theorem checked11728_11744 : ∀ i, 11728 ≤ i → i < 11744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11728_11736 checked11736_11744

private theorem checked11712_11744 : ∀ i, 11712 ≤ i → i < 11744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11712_11728 checked11728_11744

set_option maxHeartbeats 2000000 in
private theorem checked11744_11752 : ∀ i, 11744 ≤ i → i < 11752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11752_11760 : ∀ i, 11752 ≤ i → i < 11760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11752) (count := 8) rfl

private theorem checked11744_11760 : ∀ i, 11744 ≤ i → i < 11760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11744_11752 checked11752_11760

set_option maxHeartbeats 2000000 in
private theorem checked11760_11768 : ∀ i, 11760 ≤ i → i < 11768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11768_11776 : ∀ i, 11768 ≤ i → i < 11776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11768) (count := 8) rfl

private theorem checked11760_11776 : ∀ i, 11760 ≤ i → i < 11776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11760_11768 checked11768_11776

private theorem checked11744_11776 : ∀ i, 11744 ≤ i → i < 11776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11744_11760 checked11760_11776

private theorem checked11712_11776 : ∀ i, 11712 ≤ i → i < 11776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11712_11744 checked11744_11776

private theorem checked11648_11776 : ∀ i, 11648 ≤ i → i < 11776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11648_11712 checked11712_11776

private theorem checked11520_11776 : ∀ i, 11520 ≤ i → i < 11776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11520_11648 checked11648_11776

end Part11520

namespace Part11776

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked11776_11784 : ∀ i, 11776 ≤ i → i < 11784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11784_11792 : ∀ i, 11784 ≤ i → i < 11792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11784) (count := 8) rfl

private theorem checked11776_11792 : ∀ i, 11776 ≤ i → i < 11792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11776_11784 checked11784_11792

set_option maxHeartbeats 2000000 in
private theorem checked11792_11800 : ∀ i, 11792 ≤ i → i < 11800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11800_11808 : ∀ i, 11800 ≤ i → i < 11808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11800) (count := 8) rfl

private theorem checked11792_11808 : ∀ i, 11792 ≤ i → i < 11808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11792_11800 checked11800_11808

private theorem checked11776_11808 : ∀ i, 11776 ≤ i → i < 11808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11776_11792 checked11792_11808

set_option maxHeartbeats 2000000 in
private theorem checked11808_11816 : ∀ i, 11808 ≤ i → i < 11816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11816_11824 : ∀ i, 11816 ≤ i → i < 11824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11816) (count := 8) rfl

private theorem checked11808_11824 : ∀ i, 11808 ≤ i → i < 11824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11808_11816 checked11816_11824

set_option maxHeartbeats 2000000 in
private theorem checked11824_11832 : ∀ i, 11824 ≤ i → i < 11832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11832_11840 : ∀ i, 11832 ≤ i → i < 11840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11832) (count := 8) rfl

private theorem checked11824_11840 : ∀ i, 11824 ≤ i → i < 11840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11824_11832 checked11832_11840

private theorem checked11808_11840 : ∀ i, 11808 ≤ i → i < 11840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11808_11824 checked11824_11840

private theorem checked11776_11840 : ∀ i, 11776 ≤ i → i < 11840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11776_11808 checked11808_11840

set_option maxHeartbeats 2000000 in
private theorem checked11840_11848 : ∀ i, 11840 ≤ i → i < 11848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11848_11856 : ∀ i, 11848 ≤ i → i < 11856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11848) (count := 8) rfl

private theorem checked11840_11856 : ∀ i, 11840 ≤ i → i < 11856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11840_11848 checked11848_11856

set_option maxHeartbeats 2000000 in
private theorem checked11856_11864 : ∀ i, 11856 ≤ i → i < 11864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11864_11872 : ∀ i, 11864 ≤ i → i < 11872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11864) (count := 8) rfl

private theorem checked11856_11872 : ∀ i, 11856 ≤ i → i < 11872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11856_11864 checked11864_11872

private theorem checked11840_11872 : ∀ i, 11840 ≤ i → i < 11872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11840_11856 checked11856_11872

set_option maxHeartbeats 2000000 in
private theorem checked11872_11880 : ∀ i, 11872 ≤ i → i < 11880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11880_11888 : ∀ i, 11880 ≤ i → i < 11888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11880) (count := 8) rfl

private theorem checked11872_11888 : ∀ i, 11872 ≤ i → i < 11888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11872_11880 checked11880_11888

set_option maxHeartbeats 2000000 in
private theorem checked11888_11896 : ∀ i, 11888 ≤ i → i < 11896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11896_11904 : ∀ i, 11896 ≤ i → i < 11904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11896) (count := 8) rfl

private theorem checked11888_11904 : ∀ i, 11888 ≤ i → i < 11904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11888_11896 checked11896_11904

private theorem checked11872_11904 : ∀ i, 11872 ≤ i → i < 11904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11872_11888 checked11888_11904

private theorem checked11840_11904 : ∀ i, 11840 ≤ i → i < 11904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11840_11872 checked11872_11904

private theorem checked11776_11904 : ∀ i, 11776 ≤ i → i < 11904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11776_11840 checked11840_11904

set_option maxHeartbeats 2000000 in
private theorem checked11904_11912 : ∀ i, 11904 ≤ i → i < 11912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11912_11920 : ∀ i, 11912 ≤ i → i < 11920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11912) (count := 8) rfl

private theorem checked11904_11920 : ∀ i, 11904 ≤ i → i < 11920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11904_11912 checked11912_11920

set_option maxHeartbeats 2000000 in
private theorem checked11920_11928 : ∀ i, 11920 ≤ i → i < 11928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11928_11936 : ∀ i, 11928 ≤ i → i < 11936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11928) (count := 8) rfl

private theorem checked11920_11936 : ∀ i, 11920 ≤ i → i < 11936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11920_11928 checked11928_11936

private theorem checked11904_11936 : ∀ i, 11904 ≤ i → i < 11936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11904_11920 checked11920_11936

set_option maxHeartbeats 2000000 in
private theorem checked11936_11944 : ∀ i, 11936 ≤ i → i < 11944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11944_11952 : ∀ i, 11944 ≤ i → i < 11952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11944) (count := 8) rfl

private theorem checked11936_11952 : ∀ i, 11936 ≤ i → i < 11952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11936_11944 checked11944_11952

set_option maxHeartbeats 2000000 in
private theorem checked11952_11960 : ∀ i, 11952 ≤ i → i < 11960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11960_11968 : ∀ i, 11960 ≤ i → i < 11968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11960) (count := 8) rfl

private theorem checked11952_11968 : ∀ i, 11952 ≤ i → i < 11968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11952_11960 checked11960_11968

private theorem checked11936_11968 : ∀ i, 11936 ≤ i → i < 11968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11936_11952 checked11952_11968

private theorem checked11904_11968 : ∀ i, 11904 ≤ i → i < 11968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11904_11936 checked11936_11968

set_option maxHeartbeats 2000000 in
private theorem checked11968_11976 : ∀ i, 11968 ≤ i → i < 11976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11976_11984 : ∀ i, 11976 ≤ i → i < 11984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11976) (count := 8) rfl

private theorem checked11968_11984 : ∀ i, 11968 ≤ i → i < 11984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11968_11976 checked11976_11984

set_option maxHeartbeats 2000000 in
private theorem checked11984_11992 : ∀ i, 11984 ≤ i → i < 11992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked11992_12000 : ∀ i, 11992 ≤ i → i < 12000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11992) (count := 8) rfl

private theorem checked11984_12000 : ∀ i, 11984 ≤ i → i < 12000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11984_11992 checked11992_12000

private theorem checked11968_12000 : ∀ i, 11968 ≤ i → i < 12000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11968_11984 checked11984_12000

set_option maxHeartbeats 2000000 in
private theorem checked12000_12008 : ∀ i, 12000 ≤ i → i < 12008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12008_12016 : ∀ i, 12008 ≤ i → i < 12016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12008) (count := 8) rfl

private theorem checked12000_12016 : ∀ i, 12000 ≤ i → i < 12016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12000_12008 checked12008_12016

set_option maxHeartbeats 2000000 in
private theorem checked12016_12024 : ∀ i, 12016 ≤ i → i < 12024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12024_12032 : ∀ i, 12024 ≤ i → i < 12032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12024) (count := 8) rfl

private theorem checked12016_12032 : ∀ i, 12016 ≤ i → i < 12032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12016_12024 checked12024_12032

private theorem checked12000_12032 : ∀ i, 12000 ≤ i → i < 12032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12000_12016 checked12016_12032

private theorem checked11968_12032 : ∀ i, 11968 ≤ i → i < 12032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11968_12000 checked12000_12032

private theorem checked11904_12032 : ∀ i, 11904 ≤ i → i < 12032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11904_11968 checked11968_12032

private theorem checked11776_12032 : ∀ i, 11776 ≤ i → i < 12032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11776_11904 checked11904_12032

end Part11776

namespace Part12032

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked12032_12040 : ∀ i, 12032 ≤ i → i < 12040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12040_12048 : ∀ i, 12040 ≤ i → i < 12048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12040) (count := 8) rfl

private theorem checked12032_12048 : ∀ i, 12032 ≤ i → i < 12048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12032_12040 checked12040_12048

set_option maxHeartbeats 2000000 in
private theorem checked12048_12056 : ∀ i, 12048 ≤ i → i < 12056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12056_12064 : ∀ i, 12056 ≤ i → i < 12064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12056) (count := 8) rfl

private theorem checked12048_12064 : ∀ i, 12048 ≤ i → i < 12064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12048_12056 checked12056_12064

private theorem checked12032_12064 : ∀ i, 12032 ≤ i → i < 12064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12032_12048 checked12048_12064

set_option maxHeartbeats 2000000 in
private theorem checked12064_12072 : ∀ i, 12064 ≤ i → i < 12072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12072_12080 : ∀ i, 12072 ≤ i → i < 12080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12072) (count := 8) rfl

private theorem checked12064_12080 : ∀ i, 12064 ≤ i → i < 12080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12064_12072 checked12072_12080

set_option maxHeartbeats 2000000 in
private theorem checked12080_12088 : ∀ i, 12080 ≤ i → i < 12088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12088_12096 : ∀ i, 12088 ≤ i → i < 12096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12088) (count := 8) rfl

private theorem checked12080_12096 : ∀ i, 12080 ≤ i → i < 12096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12080_12088 checked12088_12096

private theorem checked12064_12096 : ∀ i, 12064 ≤ i → i < 12096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12064_12080 checked12080_12096

private theorem checked12032_12096 : ∀ i, 12032 ≤ i → i < 12096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12032_12064 checked12064_12096

set_option maxHeartbeats 2000000 in
private theorem checked12096_12104 : ∀ i, 12096 ≤ i → i < 12104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12104_12112 : ∀ i, 12104 ≤ i → i < 12112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12104) (count := 8) rfl

private theorem checked12096_12112 : ∀ i, 12096 ≤ i → i < 12112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12096_12104 checked12104_12112

set_option maxHeartbeats 2000000 in
private theorem checked12112_12120 : ∀ i, 12112 ≤ i → i < 12120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12120_12128 : ∀ i, 12120 ≤ i → i < 12128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12120) (count := 8) rfl

private theorem checked12112_12128 : ∀ i, 12112 ≤ i → i < 12128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12112_12120 checked12120_12128

private theorem checked12096_12128 : ∀ i, 12096 ≤ i → i < 12128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12096_12112 checked12112_12128

set_option maxHeartbeats 2000000 in
private theorem checked12128_12136 : ∀ i, 12128 ≤ i → i < 12136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12136_12144 : ∀ i, 12136 ≤ i → i < 12144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12136) (count := 8) rfl

private theorem checked12128_12144 : ∀ i, 12128 ≤ i → i < 12144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12128_12136 checked12136_12144

set_option maxHeartbeats 2000000 in
private theorem checked12144_12152 : ∀ i, 12144 ≤ i → i < 12152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12152_12160 : ∀ i, 12152 ≤ i → i < 12160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12152) (count := 8) rfl

private theorem checked12144_12160 : ∀ i, 12144 ≤ i → i < 12160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12144_12152 checked12152_12160

private theorem checked12128_12160 : ∀ i, 12128 ≤ i → i < 12160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12128_12144 checked12144_12160

private theorem checked12096_12160 : ∀ i, 12096 ≤ i → i < 12160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12096_12128 checked12128_12160

private theorem checked12032_12160 : ∀ i, 12032 ≤ i → i < 12160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12032_12096 checked12096_12160

set_option maxHeartbeats 2000000 in
private theorem checked12160_12168 : ∀ i, 12160 ≤ i → i < 12168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12168_12176 : ∀ i, 12168 ≤ i → i < 12176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12168) (count := 8) rfl

private theorem checked12160_12176 : ∀ i, 12160 ≤ i → i < 12176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12160_12168 checked12168_12176

set_option maxHeartbeats 2000000 in
private theorem checked12176_12184 : ∀ i, 12176 ≤ i → i < 12184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12184_12192 : ∀ i, 12184 ≤ i → i < 12192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12184) (count := 8) rfl

private theorem checked12176_12192 : ∀ i, 12176 ≤ i → i < 12192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12176_12184 checked12184_12192

private theorem checked12160_12192 : ∀ i, 12160 ≤ i → i < 12192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12160_12176 checked12176_12192

set_option maxHeartbeats 2000000 in
private theorem checked12192_12200 : ∀ i, 12192 ≤ i → i < 12200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12200_12208 : ∀ i, 12200 ≤ i → i < 12208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12200) (count := 8) rfl

private theorem checked12192_12208 : ∀ i, 12192 ≤ i → i < 12208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12192_12200 checked12200_12208

set_option maxHeartbeats 2000000 in
private theorem checked12208_12216 : ∀ i, 12208 ≤ i → i < 12216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12216_12224 : ∀ i, 12216 ≤ i → i < 12224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12216) (count := 8) rfl

private theorem checked12208_12224 : ∀ i, 12208 ≤ i → i < 12224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12208_12216 checked12216_12224

private theorem checked12192_12224 : ∀ i, 12192 ≤ i → i < 12224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12192_12208 checked12208_12224

private theorem checked12160_12224 : ∀ i, 12160 ≤ i → i < 12224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12160_12192 checked12192_12224

set_option maxHeartbeats 2000000 in
private theorem checked12224_12232 : ∀ i, 12224 ≤ i → i < 12232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12232_12240 : ∀ i, 12232 ≤ i → i < 12240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12232) (count := 8) rfl

private theorem checked12224_12240 : ∀ i, 12224 ≤ i → i < 12240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12224_12232 checked12232_12240

set_option maxHeartbeats 2000000 in
private theorem checked12240_12248 : ∀ i, 12240 ≤ i → i < 12248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12248_12256 : ∀ i, 12248 ≤ i → i < 12256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12248) (count := 8) rfl

private theorem checked12240_12256 : ∀ i, 12240 ≤ i → i < 12256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12240_12248 checked12248_12256

private theorem checked12224_12256 : ∀ i, 12224 ≤ i → i < 12256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12224_12240 checked12240_12256

set_option maxHeartbeats 2000000 in
private theorem checked12256_12264 : ∀ i, 12256 ≤ i → i < 12264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12264_12272 : ∀ i, 12264 ≤ i → i < 12272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12264) (count := 8) rfl

private theorem checked12256_12272 : ∀ i, 12256 ≤ i → i < 12272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12256_12264 checked12264_12272

set_option maxHeartbeats 2000000 in
private theorem checked12272_12280 : ∀ i, 12272 ≤ i → i < 12280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked12280_12288 : ∀ i, 12280 ≤ i → i < 12288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12280) (count := 8) rfl

private theorem checked12272_12288 : ∀ i, 12272 ≤ i → i < 12288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12272_12280 checked12280_12288

private theorem checked12256_12288 : ∀ i, 12256 ≤ i → i < 12288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12256_12272 checked12272_12288

private theorem checked12224_12288 : ∀ i, 12224 ≤ i → i < 12288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12224_12256 checked12256_12288

private theorem checked12160_12288 : ∀ i, 12160 ≤ i → i < 12288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12160_12224 checked12224_12288

private theorem checked12032_12288 : ∀ i, 12032 ≤ i → i < 12288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12032_12160 checked12160_12288

end Part12032

theorem checked (i : Nat) (lo : 10240 ≤ i) (hi : i < 12288) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split (replay_split Part10240.checked10240_10496
  Part10496.checked10496_10752)
  (replay_split Part10752.checked10752_11008
  Part11008.checked11008_11264))
  (replay_split (replay_split Part11264.checked11264_11520
  Part11520.checked11520_11776)
  (replay_split Part11776.checked11776_12032
  Part12032.checked12032_12288))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From10240
