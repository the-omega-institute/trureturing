/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order10From13312
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 13312 through 14335. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From13312

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part13312

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked13312_13320 : ∀ i, 13312 ≤ i → i < 13320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13320_13328 : ∀ i, 13320 ≤ i → i < 13328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13320) (count := 8) (by decide +kernel)

private theorem checked13312_13328 : ∀ i, 13312 ≤ i → i < 13328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13312_13320 checked13320_13328

set_option maxHeartbeats 2000000 in
private theorem checked13328_13336 : ∀ i, 13328 ≤ i → i < 13336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13336_13344 : ∀ i, 13336 ≤ i → i < 13344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13336) (count := 8) (by decide +kernel)

private theorem checked13328_13344 : ∀ i, 13328 ≤ i → i < 13344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13328_13336 checked13336_13344

private theorem checked13312_13344 : ∀ i, 13312 ≤ i → i < 13344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13312_13328 checked13328_13344

set_option maxHeartbeats 2000000 in
private theorem checked13344_13352 : ∀ i, 13344 ≤ i → i < 13352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13352_13360 : ∀ i, 13352 ≤ i → i < 13360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13352) (count := 8) (by decide +kernel)

private theorem checked13344_13360 : ∀ i, 13344 ≤ i → i < 13360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13344_13352 checked13352_13360

set_option maxHeartbeats 2000000 in
private theorem checked13360_13368 : ∀ i, 13360 ≤ i → i < 13368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13368_13376 : ∀ i, 13368 ≤ i → i < 13376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13368) (count := 8) (by decide +kernel)

private theorem checked13360_13376 : ∀ i, 13360 ≤ i → i < 13376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13360_13368 checked13368_13376

private theorem checked13344_13376 : ∀ i, 13344 ≤ i → i < 13376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13344_13360 checked13360_13376

private theorem checked13312_13376 : ∀ i, 13312 ≤ i → i < 13376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13312_13344 checked13344_13376

set_option maxHeartbeats 2000000 in
private theorem checked13376_13384 : ∀ i, 13376 ≤ i → i < 13384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13384_13392 : ∀ i, 13384 ≤ i → i < 13392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13384) (count := 8) (by decide +kernel)

private theorem checked13376_13392 : ∀ i, 13376 ≤ i → i < 13392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13376_13384 checked13384_13392

set_option maxHeartbeats 2000000 in
private theorem checked13392_13400 : ∀ i, 13392 ≤ i → i < 13400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13400_13408 : ∀ i, 13400 ≤ i → i < 13408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13400) (count := 8) (by decide +kernel)

private theorem checked13392_13408 : ∀ i, 13392 ≤ i → i < 13408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13392_13400 checked13400_13408

private theorem checked13376_13408 : ∀ i, 13376 ≤ i → i < 13408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13376_13392 checked13392_13408

set_option maxHeartbeats 2000000 in
private theorem checked13408_13416 : ∀ i, 13408 ≤ i → i < 13416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13416_13424 : ∀ i, 13416 ≤ i → i < 13424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13416) (count := 8) (by decide +kernel)

private theorem checked13408_13424 : ∀ i, 13408 ≤ i → i < 13424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13408_13416 checked13416_13424

set_option maxHeartbeats 2000000 in
private theorem checked13424_13432 : ∀ i, 13424 ≤ i → i < 13432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13432_13440 : ∀ i, 13432 ≤ i → i < 13440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13432) (count := 8) (by decide +kernel)

private theorem checked13424_13440 : ∀ i, 13424 ≤ i → i < 13440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13424_13432 checked13432_13440

private theorem checked13408_13440 : ∀ i, 13408 ≤ i → i < 13440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13408_13424 checked13424_13440

private theorem checked13376_13440 : ∀ i, 13376 ≤ i → i < 13440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13376_13408 checked13408_13440

private theorem checked13312_13440 : ∀ i, 13312 ≤ i → i < 13440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13312_13376 checked13376_13440

set_option maxHeartbeats 2000000 in
private theorem checked13440_13448 : ∀ i, 13440 ≤ i → i < 13448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13448_13456 : ∀ i, 13448 ≤ i → i < 13456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13448) (count := 8) (by decide +kernel)

private theorem checked13440_13456 : ∀ i, 13440 ≤ i → i < 13456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13440_13448 checked13448_13456

set_option maxHeartbeats 2000000 in
private theorem checked13456_13464 : ∀ i, 13456 ≤ i → i < 13464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13464_13472 : ∀ i, 13464 ≤ i → i < 13472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13464) (count := 8) (by decide +kernel)

private theorem checked13456_13472 : ∀ i, 13456 ≤ i → i < 13472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13456_13464 checked13464_13472

private theorem checked13440_13472 : ∀ i, 13440 ≤ i → i < 13472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13440_13456 checked13456_13472

set_option maxHeartbeats 2000000 in
private theorem checked13472_13480 : ∀ i, 13472 ≤ i → i < 13480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13480_13488 : ∀ i, 13480 ≤ i → i < 13488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13480) (count := 8) (by decide +kernel)

private theorem checked13472_13488 : ∀ i, 13472 ≤ i → i < 13488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13472_13480 checked13480_13488

set_option maxHeartbeats 2000000 in
private theorem checked13488_13496 : ∀ i, 13488 ≤ i → i < 13496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13496_13504 : ∀ i, 13496 ≤ i → i < 13504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13496) (count := 8) (by decide +kernel)

private theorem checked13488_13504 : ∀ i, 13488 ≤ i → i < 13504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13488_13496 checked13496_13504

private theorem checked13472_13504 : ∀ i, 13472 ≤ i → i < 13504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13472_13488 checked13488_13504

private theorem checked13440_13504 : ∀ i, 13440 ≤ i → i < 13504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13440_13472 checked13472_13504

set_option maxHeartbeats 2000000 in
private theorem checked13504_13512 : ∀ i, 13504 ≤ i → i < 13512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13512_13520 : ∀ i, 13512 ≤ i → i < 13520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13512) (count := 8) (by decide +kernel)

private theorem checked13504_13520 : ∀ i, 13504 ≤ i → i < 13520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13504_13512 checked13512_13520

set_option maxHeartbeats 2000000 in
private theorem checked13520_13528 : ∀ i, 13520 ≤ i → i < 13528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13528_13536 : ∀ i, 13528 ≤ i → i < 13536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13528) (count := 8) (by decide +kernel)

private theorem checked13520_13536 : ∀ i, 13520 ≤ i → i < 13536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13520_13528 checked13528_13536

private theorem checked13504_13536 : ∀ i, 13504 ≤ i → i < 13536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13504_13520 checked13520_13536

set_option maxHeartbeats 2000000 in
private theorem checked13536_13544 : ∀ i, 13536 ≤ i → i < 13544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13544_13552 : ∀ i, 13544 ≤ i → i < 13552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13544) (count := 8) (by decide +kernel)

private theorem checked13536_13552 : ∀ i, 13536 ≤ i → i < 13552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13536_13544 checked13544_13552

set_option maxHeartbeats 2000000 in
private theorem checked13552_13560 : ∀ i, 13552 ≤ i → i < 13560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13560_13568 : ∀ i, 13560 ≤ i → i < 13568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13560) (count := 8) (by decide +kernel)

private theorem checked13552_13568 : ∀ i, 13552 ≤ i → i < 13568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13552_13560 checked13560_13568

private theorem checked13536_13568 : ∀ i, 13536 ≤ i → i < 13568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13536_13552 checked13552_13568

private theorem checked13504_13568 : ∀ i, 13504 ≤ i → i < 13568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13504_13536 checked13536_13568

private theorem checked13440_13568 : ∀ i, 13440 ≤ i → i < 13568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13440_13504 checked13504_13568

private theorem checked13312_13568 : ∀ i, 13312 ≤ i → i < 13568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13312_13440 checked13440_13568

end Part13312

namespace Part13568

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked13568_13576 : ∀ i, 13568 ≤ i → i < 13576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13576_13584 : ∀ i, 13576 ≤ i → i < 13584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13576) (count := 8) (by decide +kernel)

private theorem checked13568_13584 : ∀ i, 13568 ≤ i → i < 13584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13568_13576 checked13576_13584

set_option maxHeartbeats 2000000 in
private theorem checked13584_13592 : ∀ i, 13584 ≤ i → i < 13592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13592_13600 : ∀ i, 13592 ≤ i → i < 13600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13592) (count := 8) (by decide +kernel)

private theorem checked13584_13600 : ∀ i, 13584 ≤ i → i < 13600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13584_13592 checked13592_13600

private theorem checked13568_13600 : ∀ i, 13568 ≤ i → i < 13600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13568_13584 checked13584_13600

set_option maxHeartbeats 2000000 in
private theorem checked13600_13608 : ∀ i, 13600 ≤ i → i < 13608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13608_13616 : ∀ i, 13608 ≤ i → i < 13616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13608) (count := 8) (by decide +kernel)

private theorem checked13600_13616 : ∀ i, 13600 ≤ i → i < 13616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13600_13608 checked13608_13616

set_option maxHeartbeats 2000000 in
private theorem checked13616_13624 : ∀ i, 13616 ≤ i → i < 13624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13624_13632 : ∀ i, 13624 ≤ i → i < 13632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13624) (count := 8) (by decide +kernel)

private theorem checked13616_13632 : ∀ i, 13616 ≤ i → i < 13632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13616_13624 checked13624_13632

private theorem checked13600_13632 : ∀ i, 13600 ≤ i → i < 13632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13600_13616 checked13616_13632

private theorem checked13568_13632 : ∀ i, 13568 ≤ i → i < 13632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13568_13600 checked13600_13632

set_option maxHeartbeats 2000000 in
private theorem checked13632_13640 : ∀ i, 13632 ≤ i → i < 13640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13640_13648 : ∀ i, 13640 ≤ i → i < 13648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13640) (count := 8) (by decide +kernel)

private theorem checked13632_13648 : ∀ i, 13632 ≤ i → i < 13648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13632_13640 checked13640_13648

set_option maxHeartbeats 2000000 in
private theorem checked13648_13656 : ∀ i, 13648 ≤ i → i < 13656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13656_13664 : ∀ i, 13656 ≤ i → i < 13664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13656) (count := 8) (by decide +kernel)

private theorem checked13648_13664 : ∀ i, 13648 ≤ i → i < 13664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13648_13656 checked13656_13664

private theorem checked13632_13664 : ∀ i, 13632 ≤ i → i < 13664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13632_13648 checked13648_13664

set_option maxHeartbeats 2000000 in
private theorem checked13664_13672 : ∀ i, 13664 ≤ i → i < 13672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13672_13680 : ∀ i, 13672 ≤ i → i < 13680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13672) (count := 8) (by decide +kernel)

private theorem checked13664_13680 : ∀ i, 13664 ≤ i → i < 13680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13664_13672 checked13672_13680

set_option maxHeartbeats 2000000 in
private theorem checked13680_13688 : ∀ i, 13680 ≤ i → i < 13688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13688_13696 : ∀ i, 13688 ≤ i → i < 13696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13688) (count := 8) (by decide +kernel)

private theorem checked13680_13696 : ∀ i, 13680 ≤ i → i < 13696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13680_13688 checked13688_13696

private theorem checked13664_13696 : ∀ i, 13664 ≤ i → i < 13696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13664_13680 checked13680_13696

private theorem checked13632_13696 : ∀ i, 13632 ≤ i → i < 13696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13632_13664 checked13664_13696

private theorem checked13568_13696 : ∀ i, 13568 ≤ i → i < 13696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13568_13632 checked13632_13696

set_option maxHeartbeats 2000000 in
private theorem checked13696_13704 : ∀ i, 13696 ≤ i → i < 13704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13704_13712 : ∀ i, 13704 ≤ i → i < 13712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13704) (count := 8) (by decide +kernel)

private theorem checked13696_13712 : ∀ i, 13696 ≤ i → i < 13712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13696_13704 checked13704_13712

set_option maxHeartbeats 2000000 in
private theorem checked13712_13720 : ∀ i, 13712 ≤ i → i < 13720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13720_13728 : ∀ i, 13720 ≤ i → i < 13728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13720) (count := 8) (by decide +kernel)

private theorem checked13712_13728 : ∀ i, 13712 ≤ i → i < 13728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13712_13720 checked13720_13728

private theorem checked13696_13728 : ∀ i, 13696 ≤ i → i < 13728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13696_13712 checked13712_13728

set_option maxHeartbeats 2000000 in
private theorem checked13728_13736 : ∀ i, 13728 ≤ i → i < 13736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13736_13744 : ∀ i, 13736 ≤ i → i < 13744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13736) (count := 8) (by decide +kernel)

private theorem checked13728_13744 : ∀ i, 13728 ≤ i → i < 13744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13728_13736 checked13736_13744

set_option maxHeartbeats 2000000 in
private theorem checked13744_13752 : ∀ i, 13744 ≤ i → i < 13752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13752_13760 : ∀ i, 13752 ≤ i → i < 13760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13752) (count := 8) (by decide +kernel)

private theorem checked13744_13760 : ∀ i, 13744 ≤ i → i < 13760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13744_13752 checked13752_13760

private theorem checked13728_13760 : ∀ i, 13728 ≤ i → i < 13760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13728_13744 checked13744_13760

private theorem checked13696_13760 : ∀ i, 13696 ≤ i → i < 13760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13696_13728 checked13728_13760

set_option maxHeartbeats 2000000 in
private theorem checked13760_13768 : ∀ i, 13760 ≤ i → i < 13768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13768_13776 : ∀ i, 13768 ≤ i → i < 13776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13768) (count := 8) (by decide +kernel)

private theorem checked13760_13776 : ∀ i, 13760 ≤ i → i < 13776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13760_13768 checked13768_13776

set_option maxHeartbeats 2000000 in
private theorem checked13776_13784 : ∀ i, 13776 ≤ i → i < 13784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13784_13792 : ∀ i, 13784 ≤ i → i < 13792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13784) (count := 8) (by decide +kernel)

private theorem checked13776_13792 : ∀ i, 13776 ≤ i → i < 13792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13776_13784 checked13784_13792

private theorem checked13760_13792 : ∀ i, 13760 ≤ i → i < 13792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13760_13776 checked13776_13792

set_option maxHeartbeats 2000000 in
private theorem checked13792_13800 : ∀ i, 13792 ≤ i → i < 13800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13800_13808 : ∀ i, 13800 ≤ i → i < 13808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13800) (count := 8) (by decide +kernel)

private theorem checked13792_13808 : ∀ i, 13792 ≤ i → i < 13808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13792_13800 checked13800_13808

set_option maxHeartbeats 2000000 in
private theorem checked13808_13816 : ∀ i, 13808 ≤ i → i < 13816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13816_13824 : ∀ i, 13816 ≤ i → i < 13824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13816) (count := 8) (by decide +kernel)

private theorem checked13808_13824 : ∀ i, 13808 ≤ i → i < 13824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13808_13816 checked13816_13824

private theorem checked13792_13824 : ∀ i, 13792 ≤ i → i < 13824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13792_13808 checked13808_13824

private theorem checked13760_13824 : ∀ i, 13760 ≤ i → i < 13824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13760_13792 checked13792_13824

private theorem checked13696_13824 : ∀ i, 13696 ≤ i → i < 13824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13696_13760 checked13760_13824

private theorem checked13568_13824 : ∀ i, 13568 ≤ i → i < 13824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13568_13696 checked13696_13824

end Part13568

namespace Part13824

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked13824_13832 : ∀ i, 13824 ≤ i → i < 13832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13832_13840 : ∀ i, 13832 ≤ i → i < 13840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13832) (count := 8) (by decide +kernel)

private theorem checked13824_13840 : ∀ i, 13824 ≤ i → i < 13840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13824_13832 checked13832_13840

set_option maxHeartbeats 2000000 in
private theorem checked13840_13848 : ∀ i, 13840 ≤ i → i < 13848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13848_13856 : ∀ i, 13848 ≤ i → i < 13856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13848) (count := 8) (by decide +kernel)

private theorem checked13840_13856 : ∀ i, 13840 ≤ i → i < 13856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13840_13848 checked13848_13856

private theorem checked13824_13856 : ∀ i, 13824 ≤ i → i < 13856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13824_13840 checked13840_13856

set_option maxHeartbeats 2000000 in
private theorem checked13856_13864 : ∀ i, 13856 ≤ i → i < 13864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13864_13872 : ∀ i, 13864 ≤ i → i < 13872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13864) (count := 8) (by decide +kernel)

private theorem checked13856_13872 : ∀ i, 13856 ≤ i → i < 13872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13856_13864 checked13864_13872

set_option maxHeartbeats 2000000 in
private theorem checked13872_13880 : ∀ i, 13872 ≤ i → i < 13880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13880_13888 : ∀ i, 13880 ≤ i → i < 13888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13880) (count := 8) (by decide +kernel)

private theorem checked13872_13888 : ∀ i, 13872 ≤ i → i < 13888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13872_13880 checked13880_13888

private theorem checked13856_13888 : ∀ i, 13856 ≤ i → i < 13888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13856_13872 checked13872_13888

private theorem checked13824_13888 : ∀ i, 13824 ≤ i → i < 13888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13824_13856 checked13856_13888

set_option maxHeartbeats 2000000 in
private theorem checked13888_13896 : ∀ i, 13888 ≤ i → i < 13896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13896_13904 : ∀ i, 13896 ≤ i → i < 13904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13896) (count := 8) (by decide +kernel)

private theorem checked13888_13904 : ∀ i, 13888 ≤ i → i < 13904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13888_13896 checked13896_13904

set_option maxHeartbeats 2000000 in
private theorem checked13904_13912 : ∀ i, 13904 ≤ i → i < 13912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13912_13920 : ∀ i, 13912 ≤ i → i < 13920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13912) (count := 8) (by decide +kernel)

private theorem checked13904_13920 : ∀ i, 13904 ≤ i → i < 13920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13904_13912 checked13912_13920

private theorem checked13888_13920 : ∀ i, 13888 ≤ i → i < 13920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13888_13904 checked13904_13920

set_option maxHeartbeats 2000000 in
private theorem checked13920_13928 : ∀ i, 13920 ≤ i → i < 13928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13928_13936 : ∀ i, 13928 ≤ i → i < 13936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13928) (count := 8) (by decide +kernel)

private theorem checked13920_13936 : ∀ i, 13920 ≤ i → i < 13936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13920_13928 checked13928_13936

set_option maxHeartbeats 2000000 in
private theorem checked13936_13944 : ∀ i, 13936 ≤ i → i < 13944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13944_13952 : ∀ i, 13944 ≤ i → i < 13952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13944) (count := 8) (by decide +kernel)

private theorem checked13936_13952 : ∀ i, 13936 ≤ i → i < 13952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13936_13944 checked13944_13952

private theorem checked13920_13952 : ∀ i, 13920 ≤ i → i < 13952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13920_13936 checked13936_13952

private theorem checked13888_13952 : ∀ i, 13888 ≤ i → i < 13952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13888_13920 checked13920_13952

private theorem checked13824_13952 : ∀ i, 13824 ≤ i → i < 13952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13824_13888 checked13888_13952

set_option maxHeartbeats 2000000 in
private theorem checked13952_13960 : ∀ i, 13952 ≤ i → i < 13960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13960_13968 : ∀ i, 13960 ≤ i → i < 13968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13960) (count := 8) (by decide +kernel)

private theorem checked13952_13968 : ∀ i, 13952 ≤ i → i < 13968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13952_13960 checked13960_13968

set_option maxHeartbeats 2000000 in
private theorem checked13968_13976 : ∀ i, 13968 ≤ i → i < 13976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13976_13984 : ∀ i, 13976 ≤ i → i < 13984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13976) (count := 8) (by decide +kernel)

private theorem checked13968_13984 : ∀ i, 13968 ≤ i → i < 13984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13968_13976 checked13976_13984

private theorem checked13952_13984 : ∀ i, 13952 ≤ i → i < 13984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13952_13968 checked13968_13984

set_option maxHeartbeats 2000000 in
private theorem checked13984_13992 : ∀ i, 13984 ≤ i → i < 13992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked13992_14000 : ∀ i, 13992 ≤ i → i < 14000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 13992) (count := 8) (by decide +kernel)

private theorem checked13984_14000 : ∀ i, 13984 ≤ i → i < 14000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13984_13992 checked13992_14000

set_option maxHeartbeats 2000000 in
private theorem checked14000_14008 : ∀ i, 14000 ≤ i → i < 14008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14008_14016 : ∀ i, 14008 ≤ i → i < 14016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14008) (count := 8) (by decide +kernel)

private theorem checked14000_14016 : ∀ i, 14000 ≤ i → i < 14016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14000_14008 checked14008_14016

private theorem checked13984_14016 : ∀ i, 13984 ≤ i → i < 14016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13984_14000 checked14000_14016

private theorem checked13952_14016 : ∀ i, 13952 ≤ i → i < 14016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13952_13984 checked13984_14016

set_option maxHeartbeats 2000000 in
private theorem checked14016_14024 : ∀ i, 14016 ≤ i → i < 14024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14024_14032 : ∀ i, 14024 ≤ i → i < 14032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14024) (count := 8) (by decide +kernel)

private theorem checked14016_14032 : ∀ i, 14016 ≤ i → i < 14032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14016_14024 checked14024_14032

set_option maxHeartbeats 2000000 in
private theorem checked14032_14040 : ∀ i, 14032 ≤ i → i < 14040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14040_14048 : ∀ i, 14040 ≤ i → i < 14048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14040) (count := 8) (by decide +kernel)

private theorem checked14032_14048 : ∀ i, 14032 ≤ i → i < 14048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14032_14040 checked14040_14048

private theorem checked14016_14048 : ∀ i, 14016 ≤ i → i < 14048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14016_14032 checked14032_14048

set_option maxHeartbeats 2000000 in
private theorem checked14048_14056 : ∀ i, 14048 ≤ i → i < 14056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14056_14064 : ∀ i, 14056 ≤ i → i < 14064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14056) (count := 8) (by decide +kernel)

private theorem checked14048_14064 : ∀ i, 14048 ≤ i → i < 14064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14048_14056 checked14056_14064

set_option maxHeartbeats 2000000 in
private theorem checked14064_14072 : ∀ i, 14064 ≤ i → i < 14072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14072_14080 : ∀ i, 14072 ≤ i → i < 14080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14072) (count := 8) (by decide +kernel)

private theorem checked14064_14080 : ∀ i, 14064 ≤ i → i < 14080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14064_14072 checked14072_14080

private theorem checked14048_14080 : ∀ i, 14048 ≤ i → i < 14080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14048_14064 checked14064_14080

private theorem checked14016_14080 : ∀ i, 14016 ≤ i → i < 14080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14016_14048 checked14048_14080

private theorem checked13952_14080 : ∀ i, 13952 ≤ i → i < 14080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13952_14016 checked14016_14080

private theorem checked13824_14080 : ∀ i, 13824 ≤ i → i < 14080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked13824_13952 checked13952_14080

end Part13824

namespace Part14080

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked14080_14088 : ∀ i, 14080 ≤ i → i < 14088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14088_14096 : ∀ i, 14088 ≤ i → i < 14096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14088) (count := 8) (by decide +kernel)

private theorem checked14080_14096 : ∀ i, 14080 ≤ i → i < 14096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14080_14088 checked14088_14096

set_option maxHeartbeats 2000000 in
private theorem checked14096_14104 : ∀ i, 14096 ≤ i → i < 14104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14104_14112 : ∀ i, 14104 ≤ i → i < 14112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14104) (count := 8) (by decide +kernel)

private theorem checked14096_14112 : ∀ i, 14096 ≤ i → i < 14112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14096_14104 checked14104_14112

private theorem checked14080_14112 : ∀ i, 14080 ≤ i → i < 14112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14080_14096 checked14096_14112

set_option maxHeartbeats 2000000 in
private theorem checked14112_14120 : ∀ i, 14112 ≤ i → i < 14120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14120_14128 : ∀ i, 14120 ≤ i → i < 14128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14120) (count := 8) (by decide +kernel)

private theorem checked14112_14128 : ∀ i, 14112 ≤ i → i < 14128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14112_14120 checked14120_14128

set_option maxHeartbeats 2000000 in
private theorem checked14128_14136 : ∀ i, 14128 ≤ i → i < 14136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14136_14144 : ∀ i, 14136 ≤ i → i < 14144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14136) (count := 8) (by decide +kernel)

private theorem checked14128_14144 : ∀ i, 14128 ≤ i → i < 14144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14128_14136 checked14136_14144

private theorem checked14112_14144 : ∀ i, 14112 ≤ i → i < 14144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14112_14128 checked14128_14144

private theorem checked14080_14144 : ∀ i, 14080 ≤ i → i < 14144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14080_14112 checked14112_14144

set_option maxHeartbeats 2000000 in
private theorem checked14144_14152 : ∀ i, 14144 ≤ i → i < 14152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14152_14160 : ∀ i, 14152 ≤ i → i < 14160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14152) (count := 8) (by decide +kernel)

private theorem checked14144_14160 : ∀ i, 14144 ≤ i → i < 14160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14144_14152 checked14152_14160

set_option maxHeartbeats 2000000 in
private theorem checked14160_14168 : ∀ i, 14160 ≤ i → i < 14168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14168_14176 : ∀ i, 14168 ≤ i → i < 14176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14168) (count := 8) (by decide +kernel)

private theorem checked14160_14176 : ∀ i, 14160 ≤ i → i < 14176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14160_14168 checked14168_14176

private theorem checked14144_14176 : ∀ i, 14144 ≤ i → i < 14176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14144_14160 checked14160_14176

set_option maxHeartbeats 2000000 in
private theorem checked14176_14184 : ∀ i, 14176 ≤ i → i < 14184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14184_14192 : ∀ i, 14184 ≤ i → i < 14192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14184) (count := 8) (by decide +kernel)

private theorem checked14176_14192 : ∀ i, 14176 ≤ i → i < 14192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14176_14184 checked14184_14192

set_option maxHeartbeats 2000000 in
private theorem checked14192_14200 : ∀ i, 14192 ≤ i → i < 14200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14192) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14200_14208 : ∀ i, 14200 ≤ i → i < 14208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14200) (count := 8) (by decide +kernel)

private theorem checked14192_14208 : ∀ i, 14192 ≤ i → i < 14208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14192_14200 checked14200_14208

private theorem checked14176_14208 : ∀ i, 14176 ≤ i → i < 14208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14176_14192 checked14192_14208

private theorem checked14144_14208 : ∀ i, 14144 ≤ i → i < 14208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14144_14176 checked14176_14208

private theorem checked14080_14208 : ∀ i, 14080 ≤ i → i < 14208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14080_14144 checked14144_14208

set_option maxHeartbeats 2000000 in
private theorem checked14208_14216 : ∀ i, 14208 ≤ i → i < 14216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14208) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14216_14224 : ∀ i, 14216 ≤ i → i < 14224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14216) (count := 8) (by decide +kernel)

private theorem checked14208_14224 : ∀ i, 14208 ≤ i → i < 14224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14208_14216 checked14216_14224

set_option maxHeartbeats 2000000 in
private theorem checked14224_14232 : ∀ i, 14224 ≤ i → i < 14232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14224) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14232_14240 : ∀ i, 14232 ≤ i → i < 14240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14232) (count := 8) (by decide +kernel)

private theorem checked14224_14240 : ∀ i, 14224 ≤ i → i < 14240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14224_14232 checked14232_14240

private theorem checked14208_14240 : ∀ i, 14208 ≤ i → i < 14240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14208_14224 checked14224_14240

set_option maxHeartbeats 2000000 in
private theorem checked14240_14248 : ∀ i, 14240 ≤ i → i < 14248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14240) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14248_14256 : ∀ i, 14248 ≤ i → i < 14256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14248) (count := 8) (by decide +kernel)

private theorem checked14240_14256 : ∀ i, 14240 ≤ i → i < 14256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14240_14248 checked14248_14256

set_option maxHeartbeats 2000000 in
private theorem checked14256_14264 : ∀ i, 14256 ≤ i → i < 14264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14256) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14264_14272 : ∀ i, 14264 ≤ i → i < 14272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14264) (count := 8) (by decide +kernel)

private theorem checked14256_14272 : ∀ i, 14256 ≤ i → i < 14272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14256_14264 checked14264_14272

private theorem checked14240_14272 : ∀ i, 14240 ≤ i → i < 14272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14240_14256 checked14256_14272

private theorem checked14208_14272 : ∀ i, 14208 ≤ i → i < 14272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14208_14240 checked14240_14272

set_option maxHeartbeats 2000000 in
private theorem checked14272_14280 : ∀ i, 14272 ≤ i → i < 14280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14272) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14280_14288 : ∀ i, 14280 ≤ i → i < 14288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14280) (count := 8) (by decide +kernel)

private theorem checked14272_14288 : ∀ i, 14272 ≤ i → i < 14288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14272_14280 checked14280_14288

set_option maxHeartbeats 2000000 in
private theorem checked14288_14296 : ∀ i, 14288 ≤ i → i < 14296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14288) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14296_14304 : ∀ i, 14296 ≤ i → i < 14304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14296) (count := 8) (by decide +kernel)

private theorem checked14288_14304 : ∀ i, 14288 ≤ i → i < 14304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14288_14296 checked14296_14304

private theorem checked14272_14304 : ∀ i, 14272 ≤ i → i < 14304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14272_14288 checked14288_14304

set_option maxHeartbeats 2000000 in
private theorem checked14304_14312 : ∀ i, 14304 ≤ i → i < 14312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14304) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14312_14320 : ∀ i, 14312 ≤ i → i < 14320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14312) (count := 8) (by decide +kernel)

private theorem checked14304_14320 : ∀ i, 14304 ≤ i → i < 14320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14304_14312 checked14312_14320

set_option maxHeartbeats 2000000 in
private theorem checked14320_14328 : ∀ i, 14320 ≤ i → i < 14328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14320) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked14328_14336 : ∀ i, 14328 ≤ i → i < 14336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14328) (count := 8) (by decide +kernel)

private theorem checked14320_14336 : ∀ i, 14320 ≤ i → i < 14336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14320_14328 checked14328_14336

private theorem checked14304_14336 : ∀ i, 14304 ≤ i → i < 14336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14304_14320 checked14320_14336

private theorem checked14272_14336 : ∀ i, 14272 ≤ i → i < 14336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14272_14304 checked14304_14336

private theorem checked14208_14336 : ∀ i, 14208 ≤ i → i < 14336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14208_14272 checked14272_14336

private theorem checked14080_14336 : ∀ i, 14080 ≤ i → i < 14336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14080_14208 checked14208_14336

end Part14080

theorem checked (i : Nat) (lo : 13312 ≤ i) (hi : i < 14336) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split Part13312.checked13312_13568
  Part13568.checked13568_13824)
  (replay_split Part13824.checked13824_14080
  Part14080.checked14080_14336)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From13312
