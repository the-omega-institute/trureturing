/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order10From16384
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 16384 through 16873. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From16384

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part16384

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked16384_16392 : ∀ i, 16384 ≤ i → i < 16392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16384) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16392_16400 : ∀ i, 16392 ≤ i → i < 16400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16392) (count := 8) (by decide +kernel)

private theorem checked16384_16400 : ∀ i, 16384 ≤ i → i < 16400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16384_16392 checked16392_16400

set_option maxHeartbeats 2000000 in
private theorem checked16400_16408 : ∀ i, 16400 ≤ i → i < 16408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16400) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16408_16416 : ∀ i, 16408 ≤ i → i < 16416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16408) (count := 8) (by decide +kernel)

private theorem checked16400_16416 : ∀ i, 16400 ≤ i → i < 16416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16400_16408 checked16408_16416

private theorem checked16384_16416 : ∀ i, 16384 ≤ i → i < 16416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16384_16400 checked16400_16416

set_option maxHeartbeats 2000000 in
private theorem checked16416_16424 : ∀ i, 16416 ≤ i → i < 16424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16416) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16424_16432 : ∀ i, 16424 ≤ i → i < 16432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16424) (count := 8) (by decide +kernel)

private theorem checked16416_16432 : ∀ i, 16416 ≤ i → i < 16432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16416_16424 checked16424_16432

set_option maxHeartbeats 2000000 in
private theorem checked16432_16440 : ∀ i, 16432 ≤ i → i < 16440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16432) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16440_16448 : ∀ i, 16440 ≤ i → i < 16448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16440) (count := 8) (by decide +kernel)

private theorem checked16432_16448 : ∀ i, 16432 ≤ i → i < 16448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16432_16440 checked16440_16448

private theorem checked16416_16448 : ∀ i, 16416 ≤ i → i < 16448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16416_16432 checked16432_16448

private theorem checked16384_16448 : ∀ i, 16384 ≤ i → i < 16448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16384_16416 checked16416_16448

set_option maxHeartbeats 2000000 in
private theorem checked16448_16456 : ∀ i, 16448 ≤ i → i < 16456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16448) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16456_16464 : ∀ i, 16456 ≤ i → i < 16464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16456) (count := 8) (by decide +kernel)

private theorem checked16448_16464 : ∀ i, 16448 ≤ i → i < 16464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16448_16456 checked16456_16464

set_option maxHeartbeats 2000000 in
private theorem checked16464_16472 : ∀ i, 16464 ≤ i → i < 16472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16464) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16472_16480 : ∀ i, 16472 ≤ i → i < 16480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16472) (count := 8) (by decide +kernel)

private theorem checked16464_16480 : ∀ i, 16464 ≤ i → i < 16480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16464_16472 checked16472_16480

private theorem checked16448_16480 : ∀ i, 16448 ≤ i → i < 16480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16448_16464 checked16464_16480

set_option maxHeartbeats 2000000 in
private theorem checked16480_16488 : ∀ i, 16480 ≤ i → i < 16488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16480) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16488_16496 : ∀ i, 16488 ≤ i → i < 16496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16488) (count := 8) (by decide +kernel)

private theorem checked16480_16496 : ∀ i, 16480 ≤ i → i < 16496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16480_16488 checked16488_16496

set_option maxHeartbeats 2000000 in
private theorem checked16496_16504 : ∀ i, 16496 ≤ i → i < 16504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16496) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16504_16512 : ∀ i, 16504 ≤ i → i < 16512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16504) (count := 8) (by decide +kernel)

private theorem checked16496_16512 : ∀ i, 16496 ≤ i → i < 16512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16496_16504 checked16504_16512

private theorem checked16480_16512 : ∀ i, 16480 ≤ i → i < 16512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16480_16496 checked16496_16512

private theorem checked16448_16512 : ∀ i, 16448 ≤ i → i < 16512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16448_16480 checked16480_16512

private theorem checked16384_16512 : ∀ i, 16384 ≤ i → i < 16512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16384_16448 checked16448_16512

set_option maxHeartbeats 2000000 in
private theorem checked16512_16520 : ∀ i, 16512 ≤ i → i < 16520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16512) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16520_16528 : ∀ i, 16520 ≤ i → i < 16528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16520) (count := 8) (by decide +kernel)

private theorem checked16512_16528 : ∀ i, 16512 ≤ i → i < 16528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16512_16520 checked16520_16528

set_option maxHeartbeats 2000000 in
private theorem checked16528_16536 : ∀ i, 16528 ≤ i → i < 16536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16528) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16536_16544 : ∀ i, 16536 ≤ i → i < 16544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16536) (count := 8) (by decide +kernel)

private theorem checked16528_16544 : ∀ i, 16528 ≤ i → i < 16544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16528_16536 checked16536_16544

private theorem checked16512_16544 : ∀ i, 16512 ≤ i → i < 16544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16512_16528 checked16528_16544

set_option maxHeartbeats 2000000 in
private theorem checked16544_16552 : ∀ i, 16544 ≤ i → i < 16552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16544) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16552_16560 : ∀ i, 16552 ≤ i → i < 16560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16552) (count := 8) (by decide +kernel)

private theorem checked16544_16560 : ∀ i, 16544 ≤ i → i < 16560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16544_16552 checked16552_16560

set_option maxHeartbeats 2000000 in
private theorem checked16560_16568 : ∀ i, 16560 ≤ i → i < 16568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16560) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16568_16576 : ∀ i, 16568 ≤ i → i < 16576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16568) (count := 8) (by decide +kernel)

private theorem checked16560_16576 : ∀ i, 16560 ≤ i → i < 16576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16560_16568 checked16568_16576

private theorem checked16544_16576 : ∀ i, 16544 ≤ i → i < 16576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16544_16560 checked16560_16576

private theorem checked16512_16576 : ∀ i, 16512 ≤ i → i < 16576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16512_16544 checked16544_16576

set_option maxHeartbeats 2000000 in
private theorem checked16576_16584 : ∀ i, 16576 ≤ i → i < 16584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16576) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16584_16592 : ∀ i, 16584 ≤ i → i < 16592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16584) (count := 8) (by decide +kernel)

private theorem checked16576_16592 : ∀ i, 16576 ≤ i → i < 16592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16576_16584 checked16584_16592

set_option maxHeartbeats 2000000 in
private theorem checked16592_16600 : ∀ i, 16592 ≤ i → i < 16600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16592) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16600_16608 : ∀ i, 16600 ≤ i → i < 16608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16600) (count := 8) (by decide +kernel)

private theorem checked16592_16608 : ∀ i, 16592 ≤ i → i < 16608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16592_16600 checked16600_16608

private theorem checked16576_16608 : ∀ i, 16576 ≤ i → i < 16608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16576_16592 checked16592_16608

set_option maxHeartbeats 2000000 in
private theorem checked16608_16616 : ∀ i, 16608 ≤ i → i < 16616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16608) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16616_16624 : ∀ i, 16616 ≤ i → i < 16624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16616) (count := 8) (by decide +kernel)

private theorem checked16608_16624 : ∀ i, 16608 ≤ i → i < 16624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16608_16616 checked16616_16624

set_option maxHeartbeats 2000000 in
private theorem checked16624_16632 : ∀ i, 16624 ≤ i → i < 16632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16624) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16632_16640 : ∀ i, 16632 ≤ i → i < 16640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16632) (count := 8) (by decide +kernel)

private theorem checked16624_16640 : ∀ i, 16624 ≤ i → i < 16640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16624_16632 checked16632_16640

private theorem checked16608_16640 : ∀ i, 16608 ≤ i → i < 16640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16608_16624 checked16624_16640

private theorem checked16576_16640 : ∀ i, 16576 ≤ i → i < 16640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16576_16608 checked16608_16640

private theorem checked16512_16640 : ∀ i, 16512 ≤ i → i < 16640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16512_16576 checked16576_16640

private theorem checked16384_16640 : ∀ i, 16384 ≤ i → i < 16640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16384_16512 checked16512_16640

end Part16384

namespace Part16640

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked16640_16648 : ∀ i, 16640 ≤ i → i < 16648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16640) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16648_16656 : ∀ i, 16648 ≤ i → i < 16656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16656_16664 : ∀ i, 16656 ≤ i → i < 16664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16656) (count := 8) (by decide +kernel)

private theorem checked16648_16664 : ∀ i, 16648 ≤ i → i < 16664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16648_16656 checked16656_16664

private theorem checked16640_16664 : ∀ i, 16640 ≤ i → i < 16664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16640_16648 checked16648_16664

set_option maxHeartbeats 2000000 in
private theorem checked16664_16672 : ∀ i, 16664 ≤ i → i < 16672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16672_16680 : ∀ i, 16672 ≤ i → i < 16680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16672) (count := 8) (by decide +kernel)

private theorem checked16664_16680 : ∀ i, 16664 ≤ i → i < 16680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16664_16672 checked16672_16680

set_option maxHeartbeats 2000000 in
private theorem checked16680_16688 : ∀ i, 16680 ≤ i → i < 16688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16688_16696 : ∀ i, 16688 ≤ i → i < 16696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16688) (count := 8) (by decide +kernel)

private theorem checked16680_16696 : ∀ i, 16680 ≤ i → i < 16696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16680_16688 checked16688_16696

private theorem checked16664_16696 : ∀ i, 16664 ≤ i → i < 16696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16664_16680 checked16680_16696

private theorem checked16640_16696 : ∀ i, 16640 ≤ i → i < 16696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16640_16664 checked16664_16696

set_option maxHeartbeats 2000000 in
private theorem checked16696_16704 : ∀ i, 16696 ≤ i → i < 16704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16704_16712 : ∀ i, 16704 ≤ i → i < 16712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16704) (count := 8) (by decide +kernel)

private theorem checked16696_16712 : ∀ i, 16696 ≤ i → i < 16712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16696_16704 checked16704_16712

set_option maxHeartbeats 2000000 in
private theorem checked16712_16720 : ∀ i, 16712 ≤ i → i < 16720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16720_16728 : ∀ i, 16720 ≤ i → i < 16728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16720) (count := 8) (by decide +kernel)

private theorem checked16712_16728 : ∀ i, 16712 ≤ i → i < 16728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16712_16720 checked16720_16728

private theorem checked16696_16728 : ∀ i, 16696 ≤ i → i < 16728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16696_16712 checked16712_16728

set_option maxHeartbeats 2000000 in
private theorem checked16728_16736 : ∀ i, 16728 ≤ i → i < 16736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16736_16744 : ∀ i, 16736 ≤ i → i < 16744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16736) (count := 8) (by decide +kernel)

private theorem checked16728_16744 : ∀ i, 16728 ≤ i → i < 16744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16728_16736 checked16736_16744

set_option maxHeartbeats 2000000 in
private theorem checked16744_16752 : ∀ i, 16744 ≤ i → i < 16752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16752_16760 : ∀ i, 16752 ≤ i → i < 16760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16752) (count := 8) (by decide +kernel)

private theorem checked16744_16760 : ∀ i, 16744 ≤ i → i < 16760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16744_16752 checked16752_16760

private theorem checked16728_16760 : ∀ i, 16728 ≤ i → i < 16760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16728_16744 checked16744_16760

private theorem checked16696_16760 : ∀ i, 16696 ≤ i → i < 16760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16696_16728 checked16728_16760

private theorem checked16640_16760 : ∀ i, 16640 ≤ i → i < 16760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16640_16696 checked16696_16760

set_option maxHeartbeats 2000000 in
private theorem checked16760_16768 : ∀ i, 16760 ≤ i → i < 16768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16768_16776 : ∀ i, 16768 ≤ i → i < 16776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16768) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16776_16784 : ∀ i, 16776 ≤ i → i < 16784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16776) (count := 8) (by decide +kernel)

private theorem checked16768_16784 : ∀ i, 16768 ≤ i → i < 16784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16768_16776 checked16776_16784

private theorem checked16760_16784 : ∀ i, 16760 ≤ i → i < 16784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16760_16768 checked16768_16784

set_option maxHeartbeats 2000000 in
private theorem checked16784_16792 : ∀ i, 16784 ≤ i → i < 16792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16784) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16792_16800 : ∀ i, 16792 ≤ i → i < 16800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16792) (count := 8) (by decide +kernel)

private theorem checked16784_16800 : ∀ i, 16784 ≤ i → i < 16800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16784_16792 checked16792_16800

set_option maxHeartbeats 2000000 in
private theorem checked16800_16808 : ∀ i, 16800 ≤ i → i < 16808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16800) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16808_16816 : ∀ i, 16808 ≤ i → i < 16816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16808) (count := 8) (by decide +kernel)

private theorem checked16800_16816 : ∀ i, 16800 ≤ i → i < 16816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16800_16808 checked16808_16816

private theorem checked16784_16816 : ∀ i, 16784 ≤ i → i < 16816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16784_16800 checked16800_16816

private theorem checked16760_16816 : ∀ i, 16760 ≤ i → i < 16816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16760_16784 checked16784_16816

set_option maxHeartbeats 2000000 in
private theorem checked16816_16824 : ∀ i, 16816 ≤ i → i < 16824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16816) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16824_16832 : ∀ i, 16824 ≤ i → i < 16832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16824) (count := 8) (by decide +kernel)

private theorem checked16816_16832 : ∀ i, 16816 ≤ i → i < 16832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16816_16824 checked16824_16832

set_option maxHeartbeats 2000000 in
private theorem checked16832_16840 : ∀ i, 16832 ≤ i → i < 16840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16832) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16840_16848 : ∀ i, 16840 ≤ i → i < 16848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16840) (count := 8) (by decide +kernel)

private theorem checked16832_16848 : ∀ i, 16832 ≤ i → i < 16848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16832_16840 checked16840_16848

private theorem checked16816_16848 : ∀ i, 16816 ≤ i → i < 16848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16816_16832 checked16832_16848

set_option maxHeartbeats 2000000 in
private theorem checked16848_16856 : ∀ i, 16848 ≤ i → i < 16856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16848) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16856_16864 : ∀ i, 16856 ≤ i → i < 16864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16856) (count := 8) (by decide +kernel)

private theorem checked16848_16864 : ∀ i, 16848 ≤ i → i < 16864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16848_16856 checked16856_16864

set_option maxHeartbeats 2000000 in
private theorem checked16864_16872 : ∀ i, 16864 ≤ i → i < 16872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16864) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16872_16874 : ∀ i, 16872 ≤ i → i < 16874 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16872) (count := 2) (by decide +kernel)

private theorem checked16864_16874 : ∀ i, 16864 ≤ i → i < 16874 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16864_16872 checked16872_16874

private theorem checked16848_16874 : ∀ i, 16848 ≤ i → i < 16874 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16848_16864 checked16864_16874

private theorem checked16816_16874 : ∀ i, 16816 ≤ i → i < 16874 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16816_16848 checked16848_16874

private theorem checked16760_16874 : ∀ i, 16760 ≤ i → i < 16874 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16760_16816 checked16816_16874

private theorem checked16640_16874 : ∀ i, 16640 ≤ i → i < 16874 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16640_16760 checked16760_16874

end Part16640

theorem checked (i : Nat) (lo : 16384 ≤ i) (hi : i < 16874) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split Part16384.checked16384_16640
  Part16640.checked16640_16874) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From16384
