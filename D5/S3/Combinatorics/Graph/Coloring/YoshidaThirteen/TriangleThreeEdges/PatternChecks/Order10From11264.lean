/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order10From11264
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 11264 through 12287. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From11264

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part11264

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked11264_11272 : ∀ i, 11264 ≤ i → i < 11272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11272_11280 : ∀ i, 11272 ≤ i → i < 11280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11272) (count := 8) (by decide +kernel)

private theorem checked11264_11280 : ∀ i, 11264 ≤ i → i < 11280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11264_11272 checked11272_11280

set_option maxHeartbeats 2000000 in
private theorem checked11280_11288 : ∀ i, 11280 ≤ i → i < 11288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11288_11296 : ∀ i, 11288 ≤ i → i < 11296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11288) (count := 8) (by decide +kernel)

private theorem checked11280_11296 : ∀ i, 11280 ≤ i → i < 11296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11280_11288 checked11288_11296

private theorem checked11264_11296 : ∀ i, 11264 ≤ i → i < 11296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11264_11280 checked11280_11296

set_option maxHeartbeats 2000000 in
private theorem checked11296_11304 : ∀ i, 11296 ≤ i → i < 11304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11304_11312 : ∀ i, 11304 ≤ i → i < 11312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11304) (count := 8) (by decide +kernel)

private theorem checked11296_11312 : ∀ i, 11296 ≤ i → i < 11312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11296_11304 checked11304_11312

set_option maxHeartbeats 2000000 in
private theorem checked11312_11320 : ∀ i, 11312 ≤ i → i < 11320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11320_11328 : ∀ i, 11320 ≤ i → i < 11328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11320) (count := 8) (by decide +kernel)

private theorem checked11312_11328 : ∀ i, 11312 ≤ i → i < 11328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11312_11320 checked11320_11328

private theorem checked11296_11328 : ∀ i, 11296 ≤ i → i < 11328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11296_11312 checked11312_11328

private theorem checked11264_11328 : ∀ i, 11264 ≤ i → i < 11328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11264_11296 checked11296_11328

set_option maxHeartbeats 2000000 in
private theorem checked11328_11336 : ∀ i, 11328 ≤ i → i < 11336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11336_11344 : ∀ i, 11336 ≤ i → i < 11344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11336) (count := 8) (by decide +kernel)

private theorem checked11328_11344 : ∀ i, 11328 ≤ i → i < 11344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11328_11336 checked11336_11344

set_option maxHeartbeats 2000000 in
private theorem checked11344_11352 : ∀ i, 11344 ≤ i → i < 11352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11352_11360 : ∀ i, 11352 ≤ i → i < 11360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11352) (count := 8) (by decide +kernel)

private theorem checked11344_11360 : ∀ i, 11344 ≤ i → i < 11360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11344_11352 checked11352_11360

private theorem checked11328_11360 : ∀ i, 11328 ≤ i → i < 11360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11328_11344 checked11344_11360

set_option maxHeartbeats 2000000 in
private theorem checked11360_11368 : ∀ i, 11360 ≤ i → i < 11368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11368_11376 : ∀ i, 11368 ≤ i → i < 11376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11368) (count := 8) (by decide +kernel)

private theorem checked11360_11376 : ∀ i, 11360 ≤ i → i < 11376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11360_11368 checked11368_11376

set_option maxHeartbeats 2000000 in
private theorem checked11376_11384 : ∀ i, 11376 ≤ i → i < 11384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11384_11392 : ∀ i, 11384 ≤ i → i < 11392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11384) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 11392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11400_11408 : ∀ i, 11400 ≤ i → i < 11408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11400) (count := 8) (by decide +kernel)

private theorem checked11392_11408 : ∀ i, 11392 ≤ i → i < 11408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11392_11400 checked11400_11408

set_option maxHeartbeats 2000000 in
private theorem checked11408_11416 : ∀ i, 11408 ≤ i → i < 11416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11416_11424 : ∀ i, 11416 ≤ i → i < 11424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11416) (count := 8) (by decide +kernel)

private theorem checked11408_11424 : ∀ i, 11408 ≤ i → i < 11424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11408_11416 checked11416_11424

private theorem checked11392_11424 : ∀ i, 11392 ≤ i → i < 11424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11392_11408 checked11408_11424

set_option maxHeartbeats 2000000 in
private theorem checked11424_11432 : ∀ i, 11424 ≤ i → i < 11432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11432_11440 : ∀ i, 11432 ≤ i → i < 11440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11432) (count := 8) (by decide +kernel)

private theorem checked11424_11440 : ∀ i, 11424 ≤ i → i < 11440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11424_11432 checked11432_11440

set_option maxHeartbeats 2000000 in
private theorem checked11440_11448 : ∀ i, 11440 ≤ i → i < 11448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11448_11456 : ∀ i, 11448 ≤ i → i < 11456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11448) (count := 8) (by decide +kernel)

private theorem checked11440_11456 : ∀ i, 11440 ≤ i → i < 11456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11440_11448 checked11448_11456

private theorem checked11424_11456 : ∀ i, 11424 ≤ i → i < 11456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11424_11440 checked11440_11456

private theorem checked11392_11456 : ∀ i, 11392 ≤ i → i < 11456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11392_11424 checked11424_11456

set_option maxHeartbeats 2000000 in
private theorem checked11456_11464 : ∀ i, 11456 ≤ i → i < 11464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11464_11472 : ∀ i, 11464 ≤ i → i < 11472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11464) (count := 8) (by decide +kernel)

private theorem checked11456_11472 : ∀ i, 11456 ≤ i → i < 11472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11456_11464 checked11464_11472

set_option maxHeartbeats 2000000 in
private theorem checked11472_11480 : ∀ i, 11472 ≤ i → i < 11480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11480_11488 : ∀ i, 11480 ≤ i → i < 11488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11480) (count := 8) (by decide +kernel)

private theorem checked11472_11488 : ∀ i, 11472 ≤ i → i < 11488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11472_11480 checked11480_11488

private theorem checked11456_11488 : ∀ i, 11456 ≤ i → i < 11488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11456_11472 checked11472_11488

set_option maxHeartbeats 2000000 in
private theorem checked11488_11496 : ∀ i, 11488 ≤ i → i < 11496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11496_11504 : ∀ i, 11496 ≤ i → i < 11504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11496) (count := 8) (by decide +kernel)

private theorem checked11488_11504 : ∀ i, 11488 ≤ i → i < 11504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11488_11496 checked11496_11504

set_option maxHeartbeats 2000000 in
private theorem checked11504_11512 : ∀ i, 11504 ≤ i → i < 11512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11512_11520 : ∀ i, 11512 ≤ i → i < 11520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11512) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked11520_11528 : ∀ i, 11520 ≤ i → i < 11528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11528_11536 : ∀ i, 11528 ≤ i → i < 11536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11528) (count := 8) (by decide +kernel)

private theorem checked11520_11536 : ∀ i, 11520 ≤ i → i < 11536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11520_11528 checked11528_11536

set_option maxHeartbeats 2000000 in
private theorem checked11536_11544 : ∀ i, 11536 ≤ i → i < 11544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11544_11552 : ∀ i, 11544 ≤ i → i < 11552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11544) (count := 8) (by decide +kernel)

private theorem checked11536_11552 : ∀ i, 11536 ≤ i → i < 11552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11536_11544 checked11544_11552

private theorem checked11520_11552 : ∀ i, 11520 ≤ i → i < 11552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11520_11536 checked11536_11552

set_option maxHeartbeats 2000000 in
private theorem checked11552_11560 : ∀ i, 11552 ≤ i → i < 11560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11560_11568 : ∀ i, 11560 ≤ i → i < 11568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11560) (count := 8) (by decide +kernel)

private theorem checked11552_11568 : ∀ i, 11552 ≤ i → i < 11568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11552_11560 checked11560_11568

set_option maxHeartbeats 2000000 in
private theorem checked11568_11576 : ∀ i, 11568 ≤ i → i < 11576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11576_11584 : ∀ i, 11576 ≤ i → i < 11584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11576) (count := 8) (by decide +kernel)

private theorem checked11568_11584 : ∀ i, 11568 ≤ i → i < 11584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11568_11576 checked11576_11584

private theorem checked11552_11584 : ∀ i, 11552 ≤ i → i < 11584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11552_11568 checked11568_11584

private theorem checked11520_11584 : ∀ i, 11520 ≤ i → i < 11584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11520_11552 checked11552_11584

set_option maxHeartbeats 2000000 in
private theorem checked11584_11592 : ∀ i, 11584 ≤ i → i < 11592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11592_11600 : ∀ i, 11592 ≤ i → i < 11600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11592) (count := 8) (by decide +kernel)

private theorem checked11584_11600 : ∀ i, 11584 ≤ i → i < 11600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11584_11592 checked11592_11600

set_option maxHeartbeats 2000000 in
private theorem checked11600_11608 : ∀ i, 11600 ≤ i → i < 11608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11608_11616 : ∀ i, 11608 ≤ i → i < 11616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11608) (count := 8) (by decide +kernel)

private theorem checked11600_11616 : ∀ i, 11600 ≤ i → i < 11616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11600_11608 checked11608_11616

private theorem checked11584_11616 : ∀ i, 11584 ≤ i → i < 11616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11584_11600 checked11600_11616

set_option maxHeartbeats 2000000 in
private theorem checked11616_11624 : ∀ i, 11616 ≤ i → i < 11624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11624_11632 : ∀ i, 11624 ≤ i → i < 11632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11624) (count := 8) (by decide +kernel)

private theorem checked11616_11632 : ∀ i, 11616 ≤ i → i < 11632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11616_11624 checked11624_11632

set_option maxHeartbeats 2000000 in
private theorem checked11632_11640 : ∀ i, 11632 ≤ i → i < 11640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11640_11648 : ∀ i, 11640 ≤ i → i < 11648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11640) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 11648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11656_11664 : ∀ i, 11656 ≤ i → i < 11664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11656) (count := 8) (by decide +kernel)

private theorem checked11648_11664 : ∀ i, 11648 ≤ i → i < 11664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11648_11656 checked11656_11664

set_option maxHeartbeats 2000000 in
private theorem checked11664_11672 : ∀ i, 11664 ≤ i → i < 11672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11672_11680 : ∀ i, 11672 ≤ i → i < 11680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11672) (count := 8) (by decide +kernel)

private theorem checked11664_11680 : ∀ i, 11664 ≤ i → i < 11680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11664_11672 checked11672_11680

private theorem checked11648_11680 : ∀ i, 11648 ≤ i → i < 11680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11648_11664 checked11664_11680

set_option maxHeartbeats 2000000 in
private theorem checked11680_11688 : ∀ i, 11680 ≤ i → i < 11688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11688_11696 : ∀ i, 11688 ≤ i → i < 11696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11688) (count := 8) (by decide +kernel)

private theorem checked11680_11696 : ∀ i, 11680 ≤ i → i < 11696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11680_11688 checked11688_11696

set_option maxHeartbeats 2000000 in
private theorem checked11696_11704 : ∀ i, 11696 ≤ i → i < 11704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11704_11712 : ∀ i, 11704 ≤ i → i < 11712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11704) (count := 8) (by decide +kernel)

private theorem checked11696_11712 : ∀ i, 11696 ≤ i → i < 11712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11696_11704 checked11704_11712

private theorem checked11680_11712 : ∀ i, 11680 ≤ i → i < 11712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11680_11696 checked11696_11712

private theorem checked11648_11712 : ∀ i, 11648 ≤ i → i < 11712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11648_11680 checked11680_11712

set_option maxHeartbeats 2000000 in
private theorem checked11712_11720 : ∀ i, 11712 ≤ i → i < 11720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11720_11728 : ∀ i, 11720 ≤ i → i < 11728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11720) (count := 8) (by decide +kernel)

private theorem checked11712_11728 : ∀ i, 11712 ≤ i → i < 11728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11712_11720 checked11720_11728

set_option maxHeartbeats 2000000 in
private theorem checked11728_11736 : ∀ i, 11728 ≤ i → i < 11736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11736_11744 : ∀ i, 11736 ≤ i → i < 11744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11736) (count := 8) (by decide +kernel)

private theorem checked11728_11744 : ∀ i, 11728 ≤ i → i < 11744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11728_11736 checked11736_11744

private theorem checked11712_11744 : ∀ i, 11712 ≤ i → i < 11744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11712_11728 checked11728_11744

set_option maxHeartbeats 2000000 in
private theorem checked11744_11752 : ∀ i, 11744 ≤ i → i < 11752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11752_11760 : ∀ i, 11752 ≤ i → i < 11760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11752) (count := 8) (by decide +kernel)

private theorem checked11744_11760 : ∀ i, 11744 ≤ i → i < 11760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11744_11752 checked11752_11760

set_option maxHeartbeats 2000000 in
private theorem checked11760_11768 : ∀ i, 11760 ≤ i → i < 11768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11768_11776 : ∀ i, 11768 ≤ i → i < 11776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11768) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked11776_11784 : ∀ i, 11776 ≤ i → i < 11784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11784_11792 : ∀ i, 11784 ≤ i → i < 11792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11784) (count := 8) (by decide +kernel)

private theorem checked11776_11792 : ∀ i, 11776 ≤ i → i < 11792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11776_11784 checked11784_11792

set_option maxHeartbeats 2000000 in
private theorem checked11792_11800 : ∀ i, 11792 ≤ i → i < 11800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11800_11808 : ∀ i, 11800 ≤ i → i < 11808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11800) (count := 8) (by decide +kernel)

private theorem checked11792_11808 : ∀ i, 11792 ≤ i → i < 11808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11792_11800 checked11800_11808

private theorem checked11776_11808 : ∀ i, 11776 ≤ i → i < 11808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11776_11792 checked11792_11808

set_option maxHeartbeats 2000000 in
private theorem checked11808_11816 : ∀ i, 11808 ≤ i → i < 11816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11816_11824 : ∀ i, 11816 ≤ i → i < 11824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11816) (count := 8) (by decide +kernel)

private theorem checked11808_11824 : ∀ i, 11808 ≤ i → i < 11824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11808_11816 checked11816_11824

set_option maxHeartbeats 2000000 in
private theorem checked11824_11832 : ∀ i, 11824 ≤ i → i < 11832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11832_11840 : ∀ i, 11832 ≤ i → i < 11840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11832) (count := 8) (by decide +kernel)

private theorem checked11824_11840 : ∀ i, 11824 ≤ i → i < 11840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11824_11832 checked11832_11840

private theorem checked11808_11840 : ∀ i, 11808 ≤ i → i < 11840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11808_11824 checked11824_11840

private theorem checked11776_11840 : ∀ i, 11776 ≤ i → i < 11840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11776_11808 checked11808_11840

set_option maxHeartbeats 2000000 in
private theorem checked11840_11848 : ∀ i, 11840 ≤ i → i < 11848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11848_11856 : ∀ i, 11848 ≤ i → i < 11856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11848) (count := 8) (by decide +kernel)

private theorem checked11840_11856 : ∀ i, 11840 ≤ i → i < 11856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11840_11848 checked11848_11856

set_option maxHeartbeats 2000000 in
private theorem checked11856_11864 : ∀ i, 11856 ≤ i → i < 11864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11864_11872 : ∀ i, 11864 ≤ i → i < 11872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11864) (count := 8) (by decide +kernel)

private theorem checked11856_11872 : ∀ i, 11856 ≤ i → i < 11872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11856_11864 checked11864_11872

private theorem checked11840_11872 : ∀ i, 11840 ≤ i → i < 11872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11840_11856 checked11856_11872

set_option maxHeartbeats 2000000 in
private theorem checked11872_11880 : ∀ i, 11872 ≤ i → i < 11880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11880_11888 : ∀ i, 11880 ≤ i → i < 11888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11880) (count := 8) (by decide +kernel)

private theorem checked11872_11888 : ∀ i, 11872 ≤ i → i < 11888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11872_11880 checked11880_11888

set_option maxHeartbeats 2000000 in
private theorem checked11888_11896 : ∀ i, 11888 ≤ i → i < 11896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11896_11904 : ∀ i, 11896 ≤ i → i < 11904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11896) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 11904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11912_11920 : ∀ i, 11912 ≤ i → i < 11920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11912) (count := 8) (by decide +kernel)

private theorem checked11904_11920 : ∀ i, 11904 ≤ i → i < 11920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11904_11912 checked11912_11920

set_option maxHeartbeats 2000000 in
private theorem checked11920_11928 : ∀ i, 11920 ≤ i → i < 11928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11928_11936 : ∀ i, 11928 ≤ i → i < 11936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11928) (count := 8) (by decide +kernel)

private theorem checked11920_11936 : ∀ i, 11920 ≤ i → i < 11936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11920_11928 checked11928_11936

private theorem checked11904_11936 : ∀ i, 11904 ≤ i → i < 11936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11904_11920 checked11920_11936

set_option maxHeartbeats 2000000 in
private theorem checked11936_11944 : ∀ i, 11936 ≤ i → i < 11944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11944_11952 : ∀ i, 11944 ≤ i → i < 11952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11944) (count := 8) (by decide +kernel)

private theorem checked11936_11952 : ∀ i, 11936 ≤ i → i < 11952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11936_11944 checked11944_11952

set_option maxHeartbeats 2000000 in
private theorem checked11952_11960 : ∀ i, 11952 ≤ i → i < 11960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11960_11968 : ∀ i, 11960 ≤ i → i < 11968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11960) (count := 8) (by decide +kernel)

private theorem checked11952_11968 : ∀ i, 11952 ≤ i → i < 11968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11952_11960 checked11960_11968

private theorem checked11936_11968 : ∀ i, 11936 ≤ i → i < 11968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11936_11952 checked11952_11968

private theorem checked11904_11968 : ∀ i, 11904 ≤ i → i < 11968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11904_11936 checked11936_11968

set_option maxHeartbeats 2000000 in
private theorem checked11968_11976 : ∀ i, 11968 ≤ i → i < 11976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11976_11984 : ∀ i, 11976 ≤ i → i < 11984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11976) (count := 8) (by decide +kernel)

private theorem checked11968_11984 : ∀ i, 11968 ≤ i → i < 11984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11968_11976 checked11976_11984

set_option maxHeartbeats 2000000 in
private theorem checked11984_11992 : ∀ i, 11984 ≤ i → i < 11992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked11992_12000 : ∀ i, 11992 ≤ i → i < 12000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 11992) (count := 8) (by decide +kernel)

private theorem checked11984_12000 : ∀ i, 11984 ≤ i → i < 12000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11984_11992 checked11992_12000

private theorem checked11968_12000 : ∀ i, 11968 ≤ i → i < 12000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked11968_11984 checked11984_12000

set_option maxHeartbeats 2000000 in
private theorem checked12000_12008 : ∀ i, 12000 ≤ i → i < 12008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12008_12016 : ∀ i, 12008 ≤ i → i < 12016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12008) (count := 8) (by decide +kernel)

private theorem checked12000_12016 : ∀ i, 12000 ≤ i → i < 12016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12000_12008 checked12008_12016

set_option maxHeartbeats 2000000 in
private theorem checked12016_12024 : ∀ i, 12016 ≤ i → i < 12024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12024_12032 : ∀ i, 12024 ≤ i → i < 12032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12024) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked12032_12040 : ∀ i, 12032 ≤ i → i < 12040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12040_12048 : ∀ i, 12040 ≤ i → i < 12048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12040) (count := 8) (by decide +kernel)

private theorem checked12032_12048 : ∀ i, 12032 ≤ i → i < 12048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12032_12040 checked12040_12048

set_option maxHeartbeats 2000000 in
private theorem checked12048_12056 : ∀ i, 12048 ≤ i → i < 12056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12056_12064 : ∀ i, 12056 ≤ i → i < 12064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12056) (count := 8) (by decide +kernel)

private theorem checked12048_12064 : ∀ i, 12048 ≤ i → i < 12064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12048_12056 checked12056_12064

private theorem checked12032_12064 : ∀ i, 12032 ≤ i → i < 12064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12032_12048 checked12048_12064

set_option maxHeartbeats 2000000 in
private theorem checked12064_12072 : ∀ i, 12064 ≤ i → i < 12072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12072_12080 : ∀ i, 12072 ≤ i → i < 12080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12072) (count := 8) (by decide +kernel)

private theorem checked12064_12080 : ∀ i, 12064 ≤ i → i < 12080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12064_12072 checked12072_12080

set_option maxHeartbeats 2000000 in
private theorem checked12080_12088 : ∀ i, 12080 ≤ i → i < 12088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12088_12096 : ∀ i, 12088 ≤ i → i < 12096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12088) (count := 8) (by decide +kernel)

private theorem checked12080_12096 : ∀ i, 12080 ≤ i → i < 12096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12080_12088 checked12088_12096

private theorem checked12064_12096 : ∀ i, 12064 ≤ i → i < 12096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12064_12080 checked12080_12096

private theorem checked12032_12096 : ∀ i, 12032 ≤ i → i < 12096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12032_12064 checked12064_12096

set_option maxHeartbeats 2000000 in
private theorem checked12096_12104 : ∀ i, 12096 ≤ i → i < 12104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12104_12112 : ∀ i, 12104 ≤ i → i < 12112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12104) (count := 8) (by decide +kernel)

private theorem checked12096_12112 : ∀ i, 12096 ≤ i → i < 12112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12096_12104 checked12104_12112

set_option maxHeartbeats 2000000 in
private theorem checked12112_12120 : ∀ i, 12112 ≤ i → i < 12120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12120_12128 : ∀ i, 12120 ≤ i → i < 12128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12120) (count := 8) (by decide +kernel)

private theorem checked12112_12128 : ∀ i, 12112 ≤ i → i < 12128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12112_12120 checked12120_12128

private theorem checked12096_12128 : ∀ i, 12096 ≤ i → i < 12128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12096_12112 checked12112_12128

set_option maxHeartbeats 2000000 in
private theorem checked12128_12136 : ∀ i, 12128 ≤ i → i < 12136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12136_12144 : ∀ i, 12136 ≤ i → i < 12144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12136) (count := 8) (by decide +kernel)

private theorem checked12128_12144 : ∀ i, 12128 ≤ i → i < 12144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12128_12136 checked12136_12144

set_option maxHeartbeats 2000000 in
private theorem checked12144_12152 : ∀ i, 12144 ≤ i → i < 12152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12152_12160 : ∀ i, 12152 ≤ i → i < 12160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12152) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 12160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12168_12176 : ∀ i, 12168 ≤ i → i < 12176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12168) (count := 8) (by decide +kernel)

private theorem checked12160_12176 : ∀ i, 12160 ≤ i → i < 12176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12160_12168 checked12168_12176

set_option maxHeartbeats 2000000 in
private theorem checked12176_12184 : ∀ i, 12176 ≤ i → i < 12184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12184_12192 : ∀ i, 12184 ≤ i → i < 12192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12184) (count := 8) (by decide +kernel)

private theorem checked12176_12192 : ∀ i, 12176 ≤ i → i < 12192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12176_12184 checked12184_12192

private theorem checked12160_12192 : ∀ i, 12160 ≤ i → i < 12192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12160_12176 checked12176_12192

set_option maxHeartbeats 2000000 in
private theorem checked12192_12200 : ∀ i, 12192 ≤ i → i < 12200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12192) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12200_12208 : ∀ i, 12200 ≤ i → i < 12208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12200) (count := 8) (by decide +kernel)

private theorem checked12192_12208 : ∀ i, 12192 ≤ i → i < 12208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12192_12200 checked12200_12208

set_option maxHeartbeats 2000000 in
private theorem checked12208_12216 : ∀ i, 12208 ≤ i → i < 12216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12208) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12216_12224 : ∀ i, 12216 ≤ i → i < 12224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12216) (count := 8) (by decide +kernel)

private theorem checked12208_12224 : ∀ i, 12208 ≤ i → i < 12224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12208_12216 checked12216_12224

private theorem checked12192_12224 : ∀ i, 12192 ≤ i → i < 12224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12192_12208 checked12208_12224

private theorem checked12160_12224 : ∀ i, 12160 ≤ i → i < 12224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12160_12192 checked12192_12224

set_option maxHeartbeats 2000000 in
private theorem checked12224_12232 : ∀ i, 12224 ≤ i → i < 12232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12224) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12232_12240 : ∀ i, 12232 ≤ i → i < 12240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12232) (count := 8) (by decide +kernel)

private theorem checked12224_12240 : ∀ i, 12224 ≤ i → i < 12240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12224_12232 checked12232_12240

set_option maxHeartbeats 2000000 in
private theorem checked12240_12248 : ∀ i, 12240 ≤ i → i < 12248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12240) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12248_12256 : ∀ i, 12248 ≤ i → i < 12256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12248) (count := 8) (by decide +kernel)

private theorem checked12240_12256 : ∀ i, 12240 ≤ i → i < 12256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12240_12248 checked12248_12256

private theorem checked12224_12256 : ∀ i, 12224 ≤ i → i < 12256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12224_12240 checked12240_12256

set_option maxHeartbeats 2000000 in
private theorem checked12256_12264 : ∀ i, 12256 ≤ i → i < 12264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12256) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12264_12272 : ∀ i, 12264 ≤ i → i < 12272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12264) (count := 8) (by decide +kernel)

private theorem checked12256_12272 : ∀ i, 12256 ≤ i → i < 12272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked12256_12264 checked12264_12272

set_option maxHeartbeats 2000000 in
private theorem checked12272_12280 : ∀ i, 12272 ≤ i → i < 12280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12272) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked12280_12288 : ∀ i, 12280 ≤ i → i < 12288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 12280) (count := 8) (by decide +kernel)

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

theorem checked (i : Nat) (lo : 11264 ≤ i) (hi : i < 12288) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split Part11264.checked11264_11520
  Part11520.checked11520_11776)
  (replay_split Part11776.checked11776_12032
  Part12032.checked12032_12288)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From11264
