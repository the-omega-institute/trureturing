/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order9From16384
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 16384 through 17407. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From16384

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part16384

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked16384_16392 : ∀ i, 16384 ≤ i → i < 16392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16384) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16392_16400 : ∀ i, 16392 ≤ i → i < 16400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16392) (count := 8) (by decide +kernel)

private theorem checked16384_16400 : ∀ i, 16384 ≤ i → i < 16400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16384_16392 checked16392_16400

set_option maxHeartbeats 2000000 in
private theorem checked16400_16408 : ∀ i, 16400 ≤ i → i < 16408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16400) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16408_16416 : ∀ i, 16408 ≤ i → i < 16416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16408) (count := 8) (by decide +kernel)

private theorem checked16400_16416 : ∀ i, 16400 ≤ i → i < 16416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16400_16408 checked16408_16416

private theorem checked16384_16416 : ∀ i, 16384 ≤ i → i < 16416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16384_16400 checked16400_16416

set_option maxHeartbeats 2000000 in
private theorem checked16416_16424 : ∀ i, 16416 ≤ i → i < 16424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16416) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16424_16432 : ∀ i, 16424 ≤ i → i < 16432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16424) (count := 8) (by decide +kernel)

private theorem checked16416_16432 : ∀ i, 16416 ≤ i → i < 16432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16416_16424 checked16424_16432

set_option maxHeartbeats 2000000 in
private theorem checked16432_16440 : ∀ i, 16432 ≤ i → i < 16440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16432) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16440_16448 : ∀ i, 16440 ≤ i → i < 16448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16440) (count := 8) (by decide +kernel)

private theorem checked16432_16448 : ∀ i, 16432 ≤ i → i < 16448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16432_16440 checked16440_16448

private theorem checked16416_16448 : ∀ i, 16416 ≤ i → i < 16448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16416_16432 checked16432_16448

private theorem checked16384_16448 : ∀ i, 16384 ≤ i → i < 16448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16384_16416 checked16416_16448

set_option maxHeartbeats 2000000 in
private theorem checked16448_16456 : ∀ i, 16448 ≤ i → i < 16456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16448) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16456_16464 : ∀ i, 16456 ≤ i → i < 16464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16456) (count := 8) (by decide +kernel)

private theorem checked16448_16464 : ∀ i, 16448 ≤ i → i < 16464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16448_16456 checked16456_16464

set_option maxHeartbeats 2000000 in
private theorem checked16464_16472 : ∀ i, 16464 ≤ i → i < 16472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16464) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16472_16480 : ∀ i, 16472 ≤ i → i < 16480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16472) (count := 8) (by decide +kernel)

private theorem checked16464_16480 : ∀ i, 16464 ≤ i → i < 16480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16464_16472 checked16472_16480

private theorem checked16448_16480 : ∀ i, 16448 ≤ i → i < 16480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16448_16464 checked16464_16480

set_option maxHeartbeats 2000000 in
private theorem checked16480_16488 : ∀ i, 16480 ≤ i → i < 16488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16480) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16488_16496 : ∀ i, 16488 ≤ i → i < 16496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16488) (count := 8) (by decide +kernel)

private theorem checked16480_16496 : ∀ i, 16480 ≤ i → i < 16496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16480_16488 checked16488_16496

set_option maxHeartbeats 2000000 in
private theorem checked16496_16504 : ∀ i, 16496 ≤ i → i < 16504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16496) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16504_16512 : ∀ i, 16504 ≤ i → i < 16512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16504) (count := 8) (by decide +kernel)

private theorem checked16496_16512 : ∀ i, 16496 ≤ i → i < 16512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16496_16504 checked16504_16512

private theorem checked16480_16512 : ∀ i, 16480 ≤ i → i < 16512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16480_16496 checked16496_16512

private theorem checked16448_16512 : ∀ i, 16448 ≤ i → i < 16512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16448_16480 checked16480_16512

private theorem checked16384_16512 : ∀ i, 16384 ≤ i → i < 16512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16384_16448 checked16448_16512

set_option maxHeartbeats 2000000 in
private theorem checked16512_16520 : ∀ i, 16512 ≤ i → i < 16520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16512) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16520_16528 : ∀ i, 16520 ≤ i → i < 16528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16520) (count := 8) (by decide +kernel)

private theorem checked16512_16528 : ∀ i, 16512 ≤ i → i < 16528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16512_16520 checked16520_16528

set_option maxHeartbeats 2000000 in
private theorem checked16528_16536 : ∀ i, 16528 ≤ i → i < 16536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16528) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16536_16544 : ∀ i, 16536 ≤ i → i < 16544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16536) (count := 8) (by decide +kernel)

private theorem checked16528_16544 : ∀ i, 16528 ≤ i → i < 16544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16528_16536 checked16536_16544

private theorem checked16512_16544 : ∀ i, 16512 ≤ i → i < 16544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16512_16528 checked16528_16544

set_option maxHeartbeats 2000000 in
private theorem checked16544_16552 : ∀ i, 16544 ≤ i → i < 16552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16544) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16552_16560 : ∀ i, 16552 ≤ i → i < 16560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16552) (count := 8) (by decide +kernel)

private theorem checked16544_16560 : ∀ i, 16544 ≤ i → i < 16560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16544_16552 checked16552_16560

set_option maxHeartbeats 2000000 in
private theorem checked16560_16568 : ∀ i, 16560 ≤ i → i < 16568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16560) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16568_16576 : ∀ i, 16568 ≤ i → i < 16576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16568) (count := 8) (by decide +kernel)

private theorem checked16560_16576 : ∀ i, 16560 ≤ i → i < 16576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16560_16568 checked16568_16576

private theorem checked16544_16576 : ∀ i, 16544 ≤ i → i < 16576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16544_16560 checked16560_16576

private theorem checked16512_16576 : ∀ i, 16512 ≤ i → i < 16576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16512_16544 checked16544_16576

set_option maxHeartbeats 2000000 in
private theorem checked16576_16584 : ∀ i, 16576 ≤ i → i < 16584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16576) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16584_16592 : ∀ i, 16584 ≤ i → i < 16592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16584) (count := 8) (by decide +kernel)

private theorem checked16576_16592 : ∀ i, 16576 ≤ i → i < 16592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16576_16584 checked16584_16592

set_option maxHeartbeats 2000000 in
private theorem checked16592_16600 : ∀ i, 16592 ≤ i → i < 16600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16592) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16600_16608 : ∀ i, 16600 ≤ i → i < 16608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16600) (count := 8) (by decide +kernel)

private theorem checked16592_16608 : ∀ i, 16592 ≤ i → i < 16608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16592_16600 checked16600_16608

private theorem checked16576_16608 : ∀ i, 16576 ≤ i → i < 16608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16576_16592 checked16592_16608

set_option maxHeartbeats 2000000 in
private theorem checked16608_16616 : ∀ i, 16608 ≤ i → i < 16616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16608) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16616_16624 : ∀ i, 16616 ≤ i → i < 16624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16616) (count := 8) (by decide +kernel)

private theorem checked16608_16624 : ∀ i, 16608 ≤ i → i < 16624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16608_16616 checked16616_16624

set_option maxHeartbeats 2000000 in
private theorem checked16624_16632 : ∀ i, 16624 ≤ i → i < 16632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16624) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16632_16640 : ∀ i, 16632 ≤ i → i < 16640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16632) (count := 8) (by decide +kernel)

private theorem checked16624_16640 : ∀ i, 16624 ≤ i → i < 16640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16624_16632 checked16632_16640

private theorem checked16608_16640 : ∀ i, 16608 ≤ i → i < 16640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16608_16624 checked16624_16640

private theorem checked16576_16640 : ∀ i, 16576 ≤ i → i < 16640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16576_16608 checked16608_16640

private theorem checked16512_16640 : ∀ i, 16512 ≤ i → i < 16640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16512_16576 checked16576_16640

private theorem checked16384_16640 : ∀ i, 16384 ≤ i → i < 16640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16384_16512 checked16512_16640

end Part16384

namespace Part16640

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked16640_16648 : ∀ i, 16640 ≤ i → i < 16648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16640) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16648_16656 : ∀ i, 16648 ≤ i → i < 16656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16648) (count := 8) (by decide +kernel)

private theorem checked16640_16656 : ∀ i, 16640 ≤ i → i < 16656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16640_16648 checked16648_16656

set_option maxHeartbeats 2000000 in
private theorem checked16656_16664 : ∀ i, 16656 ≤ i → i < 16664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16656) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16664_16672 : ∀ i, 16664 ≤ i → i < 16672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16664) (count := 8) (by decide +kernel)

private theorem checked16656_16672 : ∀ i, 16656 ≤ i → i < 16672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16656_16664 checked16664_16672

private theorem checked16640_16672 : ∀ i, 16640 ≤ i → i < 16672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16640_16656 checked16656_16672

set_option maxHeartbeats 2000000 in
private theorem checked16672_16680 : ∀ i, 16672 ≤ i → i < 16680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16672) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16680_16688 : ∀ i, 16680 ≤ i → i < 16688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16680) (count := 8) (by decide +kernel)

private theorem checked16672_16688 : ∀ i, 16672 ≤ i → i < 16688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16672_16680 checked16680_16688

set_option maxHeartbeats 2000000 in
private theorem checked16688_16696 : ∀ i, 16688 ≤ i → i < 16696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16688) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16696_16704 : ∀ i, 16696 ≤ i → i < 16704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16696) (count := 8) (by decide +kernel)

private theorem checked16688_16704 : ∀ i, 16688 ≤ i → i < 16704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16688_16696 checked16696_16704

private theorem checked16672_16704 : ∀ i, 16672 ≤ i → i < 16704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16672_16688 checked16688_16704

private theorem checked16640_16704 : ∀ i, 16640 ≤ i → i < 16704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16640_16672 checked16672_16704

set_option maxHeartbeats 2000000 in
private theorem checked16704_16712 : ∀ i, 16704 ≤ i → i < 16712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16704) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16712_16720 : ∀ i, 16712 ≤ i → i < 16720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16712) (count := 8) (by decide +kernel)

private theorem checked16704_16720 : ∀ i, 16704 ≤ i → i < 16720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16704_16712 checked16712_16720

set_option maxHeartbeats 2000000 in
private theorem checked16720_16728 : ∀ i, 16720 ≤ i → i < 16728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16720) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16728_16736 : ∀ i, 16728 ≤ i → i < 16736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16728) (count := 8) (by decide +kernel)

private theorem checked16720_16736 : ∀ i, 16720 ≤ i → i < 16736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16720_16728 checked16728_16736

private theorem checked16704_16736 : ∀ i, 16704 ≤ i → i < 16736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16704_16720 checked16720_16736

set_option maxHeartbeats 2000000 in
private theorem checked16736_16744 : ∀ i, 16736 ≤ i → i < 16744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16736) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16744_16752 : ∀ i, 16744 ≤ i → i < 16752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16744) (count := 8) (by decide +kernel)

private theorem checked16736_16752 : ∀ i, 16736 ≤ i → i < 16752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16736_16744 checked16744_16752

set_option maxHeartbeats 2000000 in
private theorem checked16752_16760 : ∀ i, 16752 ≤ i → i < 16760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16752) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16760_16768 : ∀ i, 16760 ≤ i → i < 16768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16760) (count := 8) (by decide +kernel)

private theorem checked16752_16768 : ∀ i, 16752 ≤ i → i < 16768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16752_16760 checked16760_16768

private theorem checked16736_16768 : ∀ i, 16736 ≤ i → i < 16768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16736_16752 checked16752_16768

private theorem checked16704_16768 : ∀ i, 16704 ≤ i → i < 16768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16704_16736 checked16736_16768

private theorem checked16640_16768 : ∀ i, 16640 ≤ i → i < 16768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16640_16704 checked16704_16768

set_option maxHeartbeats 2000000 in
private theorem checked16768_16776 : ∀ i, 16768 ≤ i → i < 16776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16768) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16776_16784 : ∀ i, 16776 ≤ i → i < 16784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16776) (count := 8) (by decide +kernel)

private theorem checked16768_16784 : ∀ i, 16768 ≤ i → i < 16784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16768_16776 checked16776_16784

set_option maxHeartbeats 2000000 in
private theorem checked16784_16792 : ∀ i, 16784 ≤ i → i < 16792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16784) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16792_16800 : ∀ i, 16792 ≤ i → i < 16800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16792) (count := 8) (by decide +kernel)

private theorem checked16784_16800 : ∀ i, 16784 ≤ i → i < 16800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16784_16792 checked16792_16800

private theorem checked16768_16800 : ∀ i, 16768 ≤ i → i < 16800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16768_16784 checked16784_16800

set_option maxHeartbeats 2000000 in
private theorem checked16800_16808 : ∀ i, 16800 ≤ i → i < 16808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16800) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16808_16816 : ∀ i, 16808 ≤ i → i < 16816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16808) (count := 8) (by decide +kernel)

private theorem checked16800_16816 : ∀ i, 16800 ≤ i → i < 16816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16800_16808 checked16808_16816

set_option maxHeartbeats 2000000 in
private theorem checked16816_16824 : ∀ i, 16816 ≤ i → i < 16824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16816) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16824_16832 : ∀ i, 16824 ≤ i → i < 16832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16824) (count := 8) (by decide +kernel)

private theorem checked16816_16832 : ∀ i, 16816 ≤ i → i < 16832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16816_16824 checked16824_16832

private theorem checked16800_16832 : ∀ i, 16800 ≤ i → i < 16832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16800_16816 checked16816_16832

private theorem checked16768_16832 : ∀ i, 16768 ≤ i → i < 16832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16768_16800 checked16800_16832

set_option maxHeartbeats 2000000 in
private theorem checked16832_16840 : ∀ i, 16832 ≤ i → i < 16840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16832) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16840_16848 : ∀ i, 16840 ≤ i → i < 16848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16840) (count := 8) (by decide +kernel)

private theorem checked16832_16848 : ∀ i, 16832 ≤ i → i < 16848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16832_16840 checked16840_16848

set_option maxHeartbeats 2000000 in
private theorem checked16848_16856 : ∀ i, 16848 ≤ i → i < 16856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16848) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16856_16864 : ∀ i, 16856 ≤ i → i < 16864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16856) (count := 8) (by decide +kernel)

private theorem checked16848_16864 : ∀ i, 16848 ≤ i → i < 16864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16848_16856 checked16856_16864

private theorem checked16832_16864 : ∀ i, 16832 ≤ i → i < 16864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16832_16848 checked16848_16864

set_option maxHeartbeats 2000000 in
private theorem checked16864_16872 : ∀ i, 16864 ≤ i → i < 16872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16864) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16872_16880 : ∀ i, 16872 ≤ i → i < 16880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16872) (count := 8) (by decide +kernel)

private theorem checked16864_16880 : ∀ i, 16864 ≤ i → i < 16880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16864_16872 checked16872_16880

set_option maxHeartbeats 2000000 in
private theorem checked16880_16888 : ∀ i, 16880 ≤ i → i < 16888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16880) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16888_16896 : ∀ i, 16888 ≤ i → i < 16896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16888) (count := 8) (by decide +kernel)

private theorem checked16880_16896 : ∀ i, 16880 ≤ i → i < 16896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16880_16888 checked16888_16896

private theorem checked16864_16896 : ∀ i, 16864 ≤ i → i < 16896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16864_16880 checked16880_16896

private theorem checked16832_16896 : ∀ i, 16832 ≤ i → i < 16896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16832_16864 checked16864_16896

private theorem checked16768_16896 : ∀ i, 16768 ≤ i → i < 16896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16768_16832 checked16832_16896

private theorem checked16640_16896 : ∀ i, 16640 ≤ i → i < 16896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16640_16768 checked16768_16896

end Part16640

namespace Part16896

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked16896_16904 : ∀ i, 16896 ≤ i → i < 16904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16896) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16904_16912 : ∀ i, 16904 ≤ i → i < 16912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16904) (count := 8) (by decide +kernel)

private theorem checked16896_16912 : ∀ i, 16896 ≤ i → i < 16912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16896_16904 checked16904_16912

set_option maxHeartbeats 2000000 in
private theorem checked16912_16920 : ∀ i, 16912 ≤ i → i < 16920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16912) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16920_16928 : ∀ i, 16920 ≤ i → i < 16928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16920) (count := 8) (by decide +kernel)

private theorem checked16912_16928 : ∀ i, 16912 ≤ i → i < 16928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16912_16920 checked16920_16928

private theorem checked16896_16928 : ∀ i, 16896 ≤ i → i < 16928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16896_16912 checked16912_16928

set_option maxHeartbeats 2000000 in
private theorem checked16928_16936 : ∀ i, 16928 ≤ i → i < 16936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16928) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16936_16944 : ∀ i, 16936 ≤ i → i < 16944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16936) (count := 8) (by decide +kernel)

private theorem checked16928_16944 : ∀ i, 16928 ≤ i → i < 16944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16928_16936 checked16936_16944

set_option maxHeartbeats 2000000 in
private theorem checked16944_16952 : ∀ i, 16944 ≤ i → i < 16952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16944) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16952_16960 : ∀ i, 16952 ≤ i → i < 16960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16952) (count := 8) (by decide +kernel)

private theorem checked16944_16960 : ∀ i, 16944 ≤ i → i < 16960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16944_16952 checked16952_16960

private theorem checked16928_16960 : ∀ i, 16928 ≤ i → i < 16960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16928_16944 checked16944_16960

private theorem checked16896_16960 : ∀ i, 16896 ≤ i → i < 16960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16896_16928 checked16928_16960

set_option maxHeartbeats 2000000 in
private theorem checked16960_16968 : ∀ i, 16960 ≤ i → i < 16968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16960) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16968_16976 : ∀ i, 16968 ≤ i → i < 16976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16968) (count := 8) (by decide +kernel)

private theorem checked16960_16976 : ∀ i, 16960 ≤ i → i < 16976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16960_16968 checked16968_16976

set_option maxHeartbeats 2000000 in
private theorem checked16976_16984 : ∀ i, 16976 ≤ i → i < 16984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16976) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked16984_16992 : ∀ i, 16984 ≤ i → i < 16992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16984) (count := 8) (by decide +kernel)

private theorem checked16976_16992 : ∀ i, 16976 ≤ i → i < 16992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16976_16984 checked16984_16992

private theorem checked16960_16992 : ∀ i, 16960 ≤ i → i < 16992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16960_16976 checked16976_16992

set_option maxHeartbeats 2000000 in
private theorem checked16992_17000 : ∀ i, 16992 ≤ i → i < 17000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16992) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17000_17008 : ∀ i, 17000 ≤ i → i < 17008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17000) (count := 8) (by decide +kernel)

private theorem checked16992_17008 : ∀ i, 16992 ≤ i → i < 17008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16992_17000 checked17000_17008

set_option maxHeartbeats 2000000 in
private theorem checked17008_17016 : ∀ i, 17008 ≤ i → i < 17016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17008) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17016_17024 : ∀ i, 17016 ≤ i → i < 17024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17016) (count := 8) (by decide +kernel)

private theorem checked17008_17024 : ∀ i, 17008 ≤ i → i < 17024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17008_17016 checked17016_17024

private theorem checked16992_17024 : ∀ i, 16992 ≤ i → i < 17024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16992_17008 checked17008_17024

private theorem checked16960_17024 : ∀ i, 16960 ≤ i → i < 17024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16960_16992 checked16992_17024

private theorem checked16896_17024 : ∀ i, 16896 ≤ i → i < 17024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16896_16960 checked16960_17024

set_option maxHeartbeats 2000000 in
private theorem checked17024_17032 : ∀ i, 17024 ≤ i → i < 17032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17024) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17032_17040 : ∀ i, 17032 ≤ i → i < 17040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17032) (count := 8) (by decide +kernel)

private theorem checked17024_17040 : ∀ i, 17024 ≤ i → i < 17040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17024_17032 checked17032_17040

set_option maxHeartbeats 2000000 in
private theorem checked17040_17048 : ∀ i, 17040 ≤ i → i < 17048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17040) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17048_17056 : ∀ i, 17048 ≤ i → i < 17056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17048) (count := 8) (by decide +kernel)

private theorem checked17040_17056 : ∀ i, 17040 ≤ i → i < 17056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17040_17048 checked17048_17056

private theorem checked17024_17056 : ∀ i, 17024 ≤ i → i < 17056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17024_17040 checked17040_17056

set_option maxHeartbeats 2000000 in
private theorem checked17056_17064 : ∀ i, 17056 ≤ i → i < 17064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17056) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17064_17072 : ∀ i, 17064 ≤ i → i < 17072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17064) (count := 8) (by decide +kernel)

private theorem checked17056_17072 : ∀ i, 17056 ≤ i → i < 17072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17056_17064 checked17064_17072

set_option maxHeartbeats 2000000 in
private theorem checked17072_17080 : ∀ i, 17072 ≤ i → i < 17080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17072) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17080_17088 : ∀ i, 17080 ≤ i → i < 17088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17080) (count := 8) (by decide +kernel)

private theorem checked17072_17088 : ∀ i, 17072 ≤ i → i < 17088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17072_17080 checked17080_17088

private theorem checked17056_17088 : ∀ i, 17056 ≤ i → i < 17088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17056_17072 checked17072_17088

private theorem checked17024_17088 : ∀ i, 17024 ≤ i → i < 17088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17024_17056 checked17056_17088

set_option maxHeartbeats 2000000 in
private theorem checked17088_17096 : ∀ i, 17088 ≤ i → i < 17096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17088) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17096_17104 : ∀ i, 17096 ≤ i → i < 17104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17096) (count := 8) (by decide +kernel)

private theorem checked17088_17104 : ∀ i, 17088 ≤ i → i < 17104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17088_17096 checked17096_17104

set_option maxHeartbeats 2000000 in
private theorem checked17104_17112 : ∀ i, 17104 ≤ i → i < 17112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17104) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17112_17120 : ∀ i, 17112 ≤ i → i < 17120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17112) (count := 8) (by decide +kernel)

private theorem checked17104_17120 : ∀ i, 17104 ≤ i → i < 17120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17104_17112 checked17112_17120

private theorem checked17088_17120 : ∀ i, 17088 ≤ i → i < 17120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17088_17104 checked17104_17120

set_option maxHeartbeats 2000000 in
private theorem checked17120_17128 : ∀ i, 17120 ≤ i → i < 17128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17120) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17128_17136 : ∀ i, 17128 ≤ i → i < 17136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17128) (count := 8) (by decide +kernel)

private theorem checked17120_17136 : ∀ i, 17120 ≤ i → i < 17136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17120_17128 checked17128_17136

set_option maxHeartbeats 2000000 in
private theorem checked17136_17144 : ∀ i, 17136 ≤ i → i < 17144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17136) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17144_17152 : ∀ i, 17144 ≤ i → i < 17152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17144) (count := 8) (by decide +kernel)

private theorem checked17136_17152 : ∀ i, 17136 ≤ i → i < 17152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17136_17144 checked17144_17152

private theorem checked17120_17152 : ∀ i, 17120 ≤ i → i < 17152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17120_17136 checked17136_17152

private theorem checked17088_17152 : ∀ i, 17088 ≤ i → i < 17152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17088_17120 checked17120_17152

private theorem checked17024_17152 : ∀ i, 17024 ≤ i → i < 17152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17024_17088 checked17088_17152

private theorem checked16896_17152 : ∀ i, 16896 ≤ i → i < 17152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16896_17024 checked17024_17152

end Part16896

namespace Part17152

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked17152_17160 : ∀ i, 17152 ≤ i → i < 17160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17152) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17160_17168 : ∀ i, 17160 ≤ i → i < 17168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17160) (count := 8) (by decide +kernel)

private theorem checked17152_17168 : ∀ i, 17152 ≤ i → i < 17168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17152_17160 checked17160_17168

set_option maxHeartbeats 2000000 in
private theorem checked17168_17176 : ∀ i, 17168 ≤ i → i < 17176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17168) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17176_17184 : ∀ i, 17176 ≤ i → i < 17184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17176) (count := 8) (by decide +kernel)

private theorem checked17168_17184 : ∀ i, 17168 ≤ i → i < 17184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17168_17176 checked17176_17184

private theorem checked17152_17184 : ∀ i, 17152 ≤ i → i < 17184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17152_17168 checked17168_17184

set_option maxHeartbeats 2000000 in
private theorem checked17184_17192 : ∀ i, 17184 ≤ i → i < 17192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17184) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17192_17200 : ∀ i, 17192 ≤ i → i < 17200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17192) (count := 8) (by decide +kernel)

private theorem checked17184_17200 : ∀ i, 17184 ≤ i → i < 17200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17184_17192 checked17192_17200

set_option maxHeartbeats 2000000 in
private theorem checked17200_17208 : ∀ i, 17200 ≤ i → i < 17208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17200) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17208_17216 : ∀ i, 17208 ≤ i → i < 17216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17208) (count := 8) (by decide +kernel)

private theorem checked17200_17216 : ∀ i, 17200 ≤ i → i < 17216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17200_17208 checked17208_17216

private theorem checked17184_17216 : ∀ i, 17184 ≤ i → i < 17216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17184_17200 checked17200_17216

private theorem checked17152_17216 : ∀ i, 17152 ≤ i → i < 17216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17152_17184 checked17184_17216

set_option maxHeartbeats 2000000 in
private theorem checked17216_17224 : ∀ i, 17216 ≤ i → i < 17224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17224_17232 : ∀ i, 17224 ≤ i → i < 17232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17224) (count := 8) (by decide +kernel)

private theorem checked17216_17232 : ∀ i, 17216 ≤ i → i < 17232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17216_17224 checked17224_17232

set_option maxHeartbeats 2000000 in
private theorem checked17232_17240 : ∀ i, 17232 ≤ i → i < 17240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17240_17248 : ∀ i, 17240 ≤ i → i < 17248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17240) (count := 8) (by decide +kernel)

private theorem checked17232_17248 : ∀ i, 17232 ≤ i → i < 17248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17232_17240 checked17240_17248

private theorem checked17216_17248 : ∀ i, 17216 ≤ i → i < 17248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17216_17232 checked17232_17248

set_option maxHeartbeats 2000000 in
private theorem checked17248_17256 : ∀ i, 17248 ≤ i → i < 17256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17256_17264 : ∀ i, 17256 ≤ i → i < 17264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17256) (count := 8) (by decide +kernel)

private theorem checked17248_17264 : ∀ i, 17248 ≤ i → i < 17264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17248_17256 checked17256_17264

set_option maxHeartbeats 2000000 in
private theorem checked17264_17272 : ∀ i, 17264 ≤ i → i < 17272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17272_17280 : ∀ i, 17272 ≤ i → i < 17280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17272) (count := 8) (by decide +kernel)

private theorem checked17264_17280 : ∀ i, 17264 ≤ i → i < 17280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17264_17272 checked17272_17280

private theorem checked17248_17280 : ∀ i, 17248 ≤ i → i < 17280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17248_17264 checked17264_17280

private theorem checked17216_17280 : ∀ i, 17216 ≤ i → i < 17280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17216_17248 checked17248_17280

private theorem checked17152_17280 : ∀ i, 17152 ≤ i → i < 17280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17152_17216 checked17216_17280

set_option maxHeartbeats 2000000 in
private theorem checked17280_17288 : ∀ i, 17280 ≤ i → i < 17288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17288_17296 : ∀ i, 17288 ≤ i → i < 17296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17288) (count := 8) (by decide +kernel)

private theorem checked17280_17296 : ∀ i, 17280 ≤ i → i < 17296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17280_17288 checked17288_17296

set_option maxHeartbeats 2000000 in
private theorem checked17296_17304 : ∀ i, 17296 ≤ i → i < 17304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17304_17312 : ∀ i, 17304 ≤ i → i < 17312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17304) (count := 8) (by decide +kernel)

private theorem checked17296_17312 : ∀ i, 17296 ≤ i → i < 17312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17296_17304 checked17304_17312

private theorem checked17280_17312 : ∀ i, 17280 ≤ i → i < 17312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17280_17296 checked17296_17312

set_option maxHeartbeats 2000000 in
private theorem checked17312_17320 : ∀ i, 17312 ≤ i → i < 17320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17320_17328 : ∀ i, 17320 ≤ i → i < 17328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17320) (count := 8) (by decide +kernel)

private theorem checked17312_17328 : ∀ i, 17312 ≤ i → i < 17328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17312_17320 checked17320_17328

set_option maxHeartbeats 2000000 in
private theorem checked17328_17336 : ∀ i, 17328 ≤ i → i < 17336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17336_17344 : ∀ i, 17336 ≤ i → i < 17344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17336) (count := 8) (by decide +kernel)

private theorem checked17328_17344 : ∀ i, 17328 ≤ i → i < 17344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17328_17336 checked17336_17344

private theorem checked17312_17344 : ∀ i, 17312 ≤ i → i < 17344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17312_17328 checked17328_17344

private theorem checked17280_17344 : ∀ i, 17280 ≤ i → i < 17344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17280_17312 checked17312_17344

set_option maxHeartbeats 2000000 in
private theorem checked17344_17352 : ∀ i, 17344 ≤ i → i < 17352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17352_17360 : ∀ i, 17352 ≤ i → i < 17360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17352) (count := 8) (by decide +kernel)

private theorem checked17344_17360 : ∀ i, 17344 ≤ i → i < 17360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17344_17352 checked17352_17360

set_option maxHeartbeats 2000000 in
private theorem checked17360_17368 : ∀ i, 17360 ≤ i → i < 17368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17368_17376 : ∀ i, 17368 ≤ i → i < 17376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17368) (count := 8) (by decide +kernel)

private theorem checked17360_17376 : ∀ i, 17360 ≤ i → i < 17376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17360_17368 checked17368_17376

private theorem checked17344_17376 : ∀ i, 17344 ≤ i → i < 17376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17344_17360 checked17360_17376

set_option maxHeartbeats 2000000 in
private theorem checked17376_17384 : ∀ i, 17376 ≤ i → i < 17384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17384_17392 : ∀ i, 17384 ≤ i → i < 17392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17384) (count := 8) (by decide +kernel)

private theorem checked17376_17392 : ∀ i, 17376 ≤ i → i < 17392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17376_17384 checked17384_17392

set_option maxHeartbeats 2000000 in
private theorem checked17392_17400 : ∀ i, 17392 ≤ i → i < 17400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17400_17408 : ∀ i, 17400 ≤ i → i < 17408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17400) (count := 8) (by decide +kernel)

private theorem checked17392_17408 : ∀ i, 17392 ≤ i → i < 17408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17392_17400 checked17400_17408

private theorem checked17376_17408 : ∀ i, 17376 ≤ i → i < 17408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17376_17392 checked17392_17408

private theorem checked17344_17408 : ∀ i, 17344 ≤ i → i < 17408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17344_17376 checked17376_17408

private theorem checked17280_17408 : ∀ i, 17280 ≤ i → i < 17408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17280_17344 checked17344_17408

private theorem checked17152_17408 : ∀ i, 17152 ≤ i → i < 17408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17152_17280 checked17280_17408

end Part17152

theorem checked (i : Nat) (lo : 16384 ≤ i) (hi : i < 17408) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split Part16384.checked16384_16640
  Part16640.checked16640_16896)
  (replay_split Part16896.checked16896_17152
  Part17152.checked17152_17408)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From16384
