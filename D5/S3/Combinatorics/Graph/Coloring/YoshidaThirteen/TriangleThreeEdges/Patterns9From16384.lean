/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns9From16384
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 16384 through 18431. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From16384

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part16384

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked16384_16392 : ∀ i, 16384 ≤ i → i < 16392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16392_16400 : ∀ i, 16392 ≤ i → i < 16400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16392) (count := 8) rfl

private theorem checked16384_16400 : ∀ i, 16384 ≤ i → i < 16400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16384_16392 checked16392_16400

set_option maxHeartbeats 2000000 in
private theorem checked16400_16408 : ∀ i, 16400 ≤ i → i < 16408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16408_16416 : ∀ i, 16408 ≤ i → i < 16416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16408) (count := 8) rfl

private theorem checked16400_16416 : ∀ i, 16400 ≤ i → i < 16416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16400_16408 checked16408_16416

private theorem checked16384_16416 : ∀ i, 16384 ≤ i → i < 16416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16384_16400 checked16400_16416

set_option maxHeartbeats 2000000 in
private theorem checked16416_16424 : ∀ i, 16416 ≤ i → i < 16424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16424_16432 : ∀ i, 16424 ≤ i → i < 16432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16424) (count := 8) rfl

private theorem checked16416_16432 : ∀ i, 16416 ≤ i → i < 16432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16416_16424 checked16424_16432

set_option maxHeartbeats 2000000 in
private theorem checked16432_16440 : ∀ i, 16432 ≤ i → i < 16440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16440_16448 : ∀ i, 16440 ≤ i → i < 16448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16440) (count := 8) rfl

private theorem checked16432_16448 : ∀ i, 16432 ≤ i → i < 16448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16432_16440 checked16440_16448

private theorem checked16416_16448 : ∀ i, 16416 ≤ i → i < 16448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16416_16432 checked16432_16448

private theorem checked16384_16448 : ∀ i, 16384 ≤ i → i < 16448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16384_16416 checked16416_16448

set_option maxHeartbeats 2000000 in
private theorem checked16448_16456 : ∀ i, 16448 ≤ i → i < 16456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16456_16464 : ∀ i, 16456 ≤ i → i < 16464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16456) (count := 8) rfl

private theorem checked16448_16464 : ∀ i, 16448 ≤ i → i < 16464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16448_16456 checked16456_16464

set_option maxHeartbeats 2000000 in
private theorem checked16464_16472 : ∀ i, 16464 ≤ i → i < 16472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16472_16480 : ∀ i, 16472 ≤ i → i < 16480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16472) (count := 8) rfl

private theorem checked16464_16480 : ∀ i, 16464 ≤ i → i < 16480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16464_16472 checked16472_16480

private theorem checked16448_16480 : ∀ i, 16448 ≤ i → i < 16480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16448_16464 checked16464_16480

set_option maxHeartbeats 2000000 in
private theorem checked16480_16488 : ∀ i, 16480 ≤ i → i < 16488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16488_16496 : ∀ i, 16488 ≤ i → i < 16496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16488) (count := 8) rfl

private theorem checked16480_16496 : ∀ i, 16480 ≤ i → i < 16496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16480_16488 checked16488_16496

set_option maxHeartbeats 2000000 in
private theorem checked16496_16504 : ∀ i, 16496 ≤ i → i < 16504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16504_16512 : ∀ i, 16504 ≤ i → i < 16512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16504) (count := 8) rfl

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
  checkBlock_sound (start := 16512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16520_16528 : ∀ i, 16520 ≤ i → i < 16528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16520) (count := 8) rfl

private theorem checked16512_16528 : ∀ i, 16512 ≤ i → i < 16528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16512_16520 checked16520_16528

set_option maxHeartbeats 2000000 in
private theorem checked16528_16536 : ∀ i, 16528 ≤ i → i < 16536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16536_16544 : ∀ i, 16536 ≤ i → i < 16544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16536) (count := 8) rfl

private theorem checked16528_16544 : ∀ i, 16528 ≤ i → i < 16544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16528_16536 checked16536_16544

private theorem checked16512_16544 : ∀ i, 16512 ≤ i → i < 16544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16512_16528 checked16528_16544

set_option maxHeartbeats 2000000 in
private theorem checked16544_16552 : ∀ i, 16544 ≤ i → i < 16552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16552_16560 : ∀ i, 16552 ≤ i → i < 16560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16552) (count := 8) rfl

private theorem checked16544_16560 : ∀ i, 16544 ≤ i → i < 16560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16544_16552 checked16552_16560

set_option maxHeartbeats 2000000 in
private theorem checked16560_16568 : ∀ i, 16560 ≤ i → i < 16568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16568_16576 : ∀ i, 16568 ≤ i → i < 16576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16568) (count := 8) rfl

private theorem checked16560_16576 : ∀ i, 16560 ≤ i → i < 16576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16560_16568 checked16568_16576

private theorem checked16544_16576 : ∀ i, 16544 ≤ i → i < 16576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16544_16560 checked16560_16576

private theorem checked16512_16576 : ∀ i, 16512 ≤ i → i < 16576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16512_16544 checked16544_16576

set_option maxHeartbeats 2000000 in
private theorem checked16576_16584 : ∀ i, 16576 ≤ i → i < 16584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16584_16592 : ∀ i, 16584 ≤ i → i < 16592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16584) (count := 8) rfl

private theorem checked16576_16592 : ∀ i, 16576 ≤ i → i < 16592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16576_16584 checked16584_16592

set_option maxHeartbeats 2000000 in
private theorem checked16592_16600 : ∀ i, 16592 ≤ i → i < 16600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16600_16608 : ∀ i, 16600 ≤ i → i < 16608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16600) (count := 8) rfl

private theorem checked16592_16608 : ∀ i, 16592 ≤ i → i < 16608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16592_16600 checked16600_16608

private theorem checked16576_16608 : ∀ i, 16576 ≤ i → i < 16608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16576_16592 checked16592_16608

set_option maxHeartbeats 2000000 in
private theorem checked16608_16616 : ∀ i, 16608 ≤ i → i < 16616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16616_16624 : ∀ i, 16616 ≤ i → i < 16624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16616) (count := 8) rfl

private theorem checked16608_16624 : ∀ i, 16608 ≤ i → i < 16624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16608_16616 checked16616_16624

set_option maxHeartbeats 2000000 in
private theorem checked16624_16632 : ∀ i, 16624 ≤ i → i < 16632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16632_16640 : ∀ i, 16632 ≤ i → i < 16640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16632) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked16640_16648 : ∀ i, 16640 ≤ i → i < 16648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16648_16656 : ∀ i, 16648 ≤ i → i < 16656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16648) (count := 8) rfl

private theorem checked16640_16656 : ∀ i, 16640 ≤ i → i < 16656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16640_16648 checked16648_16656

set_option maxHeartbeats 2000000 in
private theorem checked16656_16664 : ∀ i, 16656 ≤ i → i < 16664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16664_16672 : ∀ i, 16664 ≤ i → i < 16672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16664) (count := 8) rfl

private theorem checked16656_16672 : ∀ i, 16656 ≤ i → i < 16672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16656_16664 checked16664_16672

private theorem checked16640_16672 : ∀ i, 16640 ≤ i → i < 16672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16640_16656 checked16656_16672

set_option maxHeartbeats 2000000 in
private theorem checked16672_16680 : ∀ i, 16672 ≤ i → i < 16680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16680_16688 : ∀ i, 16680 ≤ i → i < 16688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16680) (count := 8) rfl

private theorem checked16672_16688 : ∀ i, 16672 ≤ i → i < 16688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16672_16680 checked16680_16688

set_option maxHeartbeats 2000000 in
private theorem checked16688_16696 : ∀ i, 16688 ≤ i → i < 16696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16696_16704 : ∀ i, 16696 ≤ i → i < 16704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16696) (count := 8) rfl

private theorem checked16688_16704 : ∀ i, 16688 ≤ i → i < 16704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16688_16696 checked16696_16704

private theorem checked16672_16704 : ∀ i, 16672 ≤ i → i < 16704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16672_16688 checked16688_16704

private theorem checked16640_16704 : ∀ i, 16640 ≤ i → i < 16704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16640_16672 checked16672_16704

set_option maxHeartbeats 2000000 in
private theorem checked16704_16712 : ∀ i, 16704 ≤ i → i < 16712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16712_16720 : ∀ i, 16712 ≤ i → i < 16720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16712) (count := 8) rfl

private theorem checked16704_16720 : ∀ i, 16704 ≤ i → i < 16720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16704_16712 checked16712_16720

set_option maxHeartbeats 2000000 in
private theorem checked16720_16728 : ∀ i, 16720 ≤ i → i < 16728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16728_16736 : ∀ i, 16728 ≤ i → i < 16736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16728) (count := 8) rfl

private theorem checked16720_16736 : ∀ i, 16720 ≤ i → i < 16736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16720_16728 checked16728_16736

private theorem checked16704_16736 : ∀ i, 16704 ≤ i → i < 16736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16704_16720 checked16720_16736

set_option maxHeartbeats 2000000 in
private theorem checked16736_16744 : ∀ i, 16736 ≤ i → i < 16744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16744_16752 : ∀ i, 16744 ≤ i → i < 16752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16744) (count := 8) rfl

private theorem checked16736_16752 : ∀ i, 16736 ≤ i → i < 16752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16736_16744 checked16744_16752

set_option maxHeartbeats 2000000 in
private theorem checked16752_16760 : ∀ i, 16752 ≤ i → i < 16760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16760_16768 : ∀ i, 16760 ≤ i → i < 16768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16760) (count := 8) rfl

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
  checkBlock_sound (start := 16768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16776_16784 : ∀ i, 16776 ≤ i → i < 16784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16776) (count := 8) rfl

private theorem checked16768_16784 : ∀ i, 16768 ≤ i → i < 16784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16768_16776 checked16776_16784

set_option maxHeartbeats 2000000 in
private theorem checked16784_16792 : ∀ i, 16784 ≤ i → i < 16792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16792_16800 : ∀ i, 16792 ≤ i → i < 16800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16792) (count := 8) rfl

private theorem checked16784_16800 : ∀ i, 16784 ≤ i → i < 16800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16784_16792 checked16792_16800

private theorem checked16768_16800 : ∀ i, 16768 ≤ i → i < 16800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16768_16784 checked16784_16800

set_option maxHeartbeats 2000000 in
private theorem checked16800_16808 : ∀ i, 16800 ≤ i → i < 16808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16808_16816 : ∀ i, 16808 ≤ i → i < 16816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16808) (count := 8) rfl

private theorem checked16800_16816 : ∀ i, 16800 ≤ i → i < 16816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16800_16808 checked16808_16816

set_option maxHeartbeats 2000000 in
private theorem checked16816_16824 : ∀ i, 16816 ≤ i → i < 16824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16824_16832 : ∀ i, 16824 ≤ i → i < 16832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16824) (count := 8) rfl

private theorem checked16816_16832 : ∀ i, 16816 ≤ i → i < 16832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16816_16824 checked16824_16832

private theorem checked16800_16832 : ∀ i, 16800 ≤ i → i < 16832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16800_16816 checked16816_16832

private theorem checked16768_16832 : ∀ i, 16768 ≤ i → i < 16832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16768_16800 checked16800_16832

set_option maxHeartbeats 2000000 in
private theorem checked16832_16840 : ∀ i, 16832 ≤ i → i < 16840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16840_16848 : ∀ i, 16840 ≤ i → i < 16848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16840) (count := 8) rfl

private theorem checked16832_16848 : ∀ i, 16832 ≤ i → i < 16848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16832_16840 checked16840_16848

set_option maxHeartbeats 2000000 in
private theorem checked16848_16856 : ∀ i, 16848 ≤ i → i < 16856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16856_16864 : ∀ i, 16856 ≤ i → i < 16864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16856) (count := 8) rfl

private theorem checked16848_16864 : ∀ i, 16848 ≤ i → i < 16864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16848_16856 checked16856_16864

private theorem checked16832_16864 : ∀ i, 16832 ≤ i → i < 16864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16832_16848 checked16848_16864

set_option maxHeartbeats 2000000 in
private theorem checked16864_16872 : ∀ i, 16864 ≤ i → i < 16872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16872_16880 : ∀ i, 16872 ≤ i → i < 16880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16872) (count := 8) rfl

private theorem checked16864_16880 : ∀ i, 16864 ≤ i → i < 16880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16864_16872 checked16872_16880

set_option maxHeartbeats 2000000 in
private theorem checked16880_16888 : ∀ i, 16880 ≤ i → i < 16888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16888_16896 : ∀ i, 16888 ≤ i → i < 16896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16888) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked16896_16904 : ∀ i, 16896 ≤ i → i < 16904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16904_16912 : ∀ i, 16904 ≤ i → i < 16912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16904) (count := 8) rfl

private theorem checked16896_16912 : ∀ i, 16896 ≤ i → i < 16912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16896_16904 checked16904_16912

set_option maxHeartbeats 2000000 in
private theorem checked16912_16920 : ∀ i, 16912 ≤ i → i < 16920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16920_16928 : ∀ i, 16920 ≤ i → i < 16928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16920) (count := 8) rfl

private theorem checked16912_16928 : ∀ i, 16912 ≤ i → i < 16928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16912_16920 checked16920_16928

private theorem checked16896_16928 : ∀ i, 16896 ≤ i → i < 16928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16896_16912 checked16912_16928

set_option maxHeartbeats 2000000 in
private theorem checked16928_16936 : ∀ i, 16928 ≤ i → i < 16936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16936_16944 : ∀ i, 16936 ≤ i → i < 16944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16936) (count := 8) rfl

private theorem checked16928_16944 : ∀ i, 16928 ≤ i → i < 16944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16928_16936 checked16936_16944

set_option maxHeartbeats 2000000 in
private theorem checked16944_16952 : ∀ i, 16944 ≤ i → i < 16952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16952_16960 : ∀ i, 16952 ≤ i → i < 16960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16952) (count := 8) rfl

private theorem checked16944_16960 : ∀ i, 16944 ≤ i → i < 16960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16944_16952 checked16952_16960

private theorem checked16928_16960 : ∀ i, 16928 ≤ i → i < 16960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16928_16944 checked16944_16960

private theorem checked16896_16960 : ∀ i, 16896 ≤ i → i < 16960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16896_16928 checked16928_16960

set_option maxHeartbeats 2000000 in
private theorem checked16960_16968 : ∀ i, 16960 ≤ i → i < 16968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16968_16976 : ∀ i, 16968 ≤ i → i < 16976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16968) (count := 8) rfl

private theorem checked16960_16976 : ∀ i, 16960 ≤ i → i < 16976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16960_16968 checked16968_16976

set_option maxHeartbeats 2000000 in
private theorem checked16976_16984 : ∀ i, 16976 ≤ i → i < 16984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16984_16992 : ∀ i, 16984 ≤ i → i < 16992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16984) (count := 8) rfl

private theorem checked16976_16992 : ∀ i, 16976 ≤ i → i < 16992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16976_16984 checked16984_16992

private theorem checked16960_16992 : ∀ i, 16960 ≤ i → i < 16992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16960_16976 checked16976_16992

set_option maxHeartbeats 2000000 in
private theorem checked16992_17000 : ∀ i, 16992 ≤ i → i < 17000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 16992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17000_17008 : ∀ i, 17000 ≤ i → i < 17008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17000) (count := 8) rfl

private theorem checked16992_17008 : ∀ i, 16992 ≤ i → i < 17008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked16992_17000 checked17000_17008

set_option maxHeartbeats 2000000 in
private theorem checked17008_17016 : ∀ i, 17008 ≤ i → i < 17016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17016_17024 : ∀ i, 17016 ≤ i → i < 17024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17016) (count := 8) rfl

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
  checkBlock_sound (start := 17024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17032_17040 : ∀ i, 17032 ≤ i → i < 17040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17032) (count := 8) rfl

private theorem checked17024_17040 : ∀ i, 17024 ≤ i → i < 17040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17024_17032 checked17032_17040

set_option maxHeartbeats 2000000 in
private theorem checked17040_17048 : ∀ i, 17040 ≤ i → i < 17048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17048_17056 : ∀ i, 17048 ≤ i → i < 17056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17048) (count := 8) rfl

private theorem checked17040_17056 : ∀ i, 17040 ≤ i → i < 17056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17040_17048 checked17048_17056

private theorem checked17024_17056 : ∀ i, 17024 ≤ i → i < 17056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17024_17040 checked17040_17056

set_option maxHeartbeats 2000000 in
private theorem checked17056_17064 : ∀ i, 17056 ≤ i → i < 17064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17064_17072 : ∀ i, 17064 ≤ i → i < 17072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17064) (count := 8) rfl

private theorem checked17056_17072 : ∀ i, 17056 ≤ i → i < 17072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17056_17064 checked17064_17072

set_option maxHeartbeats 2000000 in
private theorem checked17072_17080 : ∀ i, 17072 ≤ i → i < 17080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17080_17088 : ∀ i, 17080 ≤ i → i < 17088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17080) (count := 8) rfl

private theorem checked17072_17088 : ∀ i, 17072 ≤ i → i < 17088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17072_17080 checked17080_17088

private theorem checked17056_17088 : ∀ i, 17056 ≤ i → i < 17088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17056_17072 checked17072_17088

private theorem checked17024_17088 : ∀ i, 17024 ≤ i → i < 17088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17024_17056 checked17056_17088

set_option maxHeartbeats 2000000 in
private theorem checked17088_17096 : ∀ i, 17088 ≤ i → i < 17096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17096_17104 : ∀ i, 17096 ≤ i → i < 17104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17096) (count := 8) rfl

private theorem checked17088_17104 : ∀ i, 17088 ≤ i → i < 17104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17088_17096 checked17096_17104

set_option maxHeartbeats 2000000 in
private theorem checked17104_17112 : ∀ i, 17104 ≤ i → i < 17112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17112_17120 : ∀ i, 17112 ≤ i → i < 17120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17112) (count := 8) rfl

private theorem checked17104_17120 : ∀ i, 17104 ≤ i → i < 17120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17104_17112 checked17112_17120

private theorem checked17088_17120 : ∀ i, 17088 ≤ i → i < 17120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17088_17104 checked17104_17120

set_option maxHeartbeats 2000000 in
private theorem checked17120_17128 : ∀ i, 17120 ≤ i → i < 17128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17128_17136 : ∀ i, 17128 ≤ i → i < 17136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17128) (count := 8) rfl

private theorem checked17120_17136 : ∀ i, 17120 ≤ i → i < 17136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17120_17128 checked17128_17136

set_option maxHeartbeats 2000000 in
private theorem checked17136_17144 : ∀ i, 17136 ≤ i → i < 17144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17144_17152 : ∀ i, 17144 ≤ i → i < 17152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17144) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked17152_17160 : ∀ i, 17152 ≤ i → i < 17160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17160_17168 : ∀ i, 17160 ≤ i → i < 17168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17160) (count := 8) rfl

private theorem checked17152_17168 : ∀ i, 17152 ≤ i → i < 17168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17152_17160 checked17160_17168

set_option maxHeartbeats 2000000 in
private theorem checked17168_17176 : ∀ i, 17168 ≤ i → i < 17176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17176_17184 : ∀ i, 17176 ≤ i → i < 17184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17176) (count := 8) rfl

private theorem checked17168_17184 : ∀ i, 17168 ≤ i → i < 17184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17168_17176 checked17176_17184

private theorem checked17152_17184 : ∀ i, 17152 ≤ i → i < 17184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17152_17168 checked17168_17184

set_option maxHeartbeats 2000000 in
private theorem checked17184_17192 : ∀ i, 17184 ≤ i → i < 17192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17192_17200 : ∀ i, 17192 ≤ i → i < 17200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17192) (count := 8) rfl

private theorem checked17184_17200 : ∀ i, 17184 ≤ i → i < 17200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17184_17192 checked17192_17200

set_option maxHeartbeats 2000000 in
private theorem checked17200_17208 : ∀ i, 17200 ≤ i → i < 17208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17208_17216 : ∀ i, 17208 ≤ i → i < 17216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17208) (count := 8) rfl

private theorem checked17200_17216 : ∀ i, 17200 ≤ i → i < 17216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17200_17208 checked17208_17216

private theorem checked17184_17216 : ∀ i, 17184 ≤ i → i < 17216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17184_17200 checked17200_17216

private theorem checked17152_17216 : ∀ i, 17152 ≤ i → i < 17216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17152_17184 checked17184_17216

set_option maxHeartbeats 2000000 in
private theorem checked17216_17224 : ∀ i, 17216 ≤ i → i < 17224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17224_17232 : ∀ i, 17224 ≤ i → i < 17232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17224) (count := 8) rfl

private theorem checked17216_17232 : ∀ i, 17216 ≤ i → i < 17232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17216_17224 checked17224_17232

set_option maxHeartbeats 2000000 in
private theorem checked17232_17240 : ∀ i, 17232 ≤ i → i < 17240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17240_17248 : ∀ i, 17240 ≤ i → i < 17248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17240) (count := 8) rfl

private theorem checked17232_17248 : ∀ i, 17232 ≤ i → i < 17248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17232_17240 checked17240_17248

private theorem checked17216_17248 : ∀ i, 17216 ≤ i → i < 17248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17216_17232 checked17232_17248

set_option maxHeartbeats 2000000 in
private theorem checked17248_17256 : ∀ i, 17248 ≤ i → i < 17256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17256_17264 : ∀ i, 17256 ≤ i → i < 17264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17256) (count := 8) rfl

private theorem checked17248_17264 : ∀ i, 17248 ≤ i → i < 17264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17248_17256 checked17256_17264

set_option maxHeartbeats 2000000 in
private theorem checked17264_17272 : ∀ i, 17264 ≤ i → i < 17272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17272_17280 : ∀ i, 17272 ≤ i → i < 17280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17272) (count := 8) rfl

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
  checkBlock_sound (start := 17280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17288_17296 : ∀ i, 17288 ≤ i → i < 17296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17288) (count := 8) rfl

private theorem checked17280_17296 : ∀ i, 17280 ≤ i → i < 17296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17280_17288 checked17288_17296

set_option maxHeartbeats 2000000 in
private theorem checked17296_17304 : ∀ i, 17296 ≤ i → i < 17304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17304_17312 : ∀ i, 17304 ≤ i → i < 17312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17304) (count := 8) rfl

private theorem checked17296_17312 : ∀ i, 17296 ≤ i → i < 17312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17296_17304 checked17304_17312

private theorem checked17280_17312 : ∀ i, 17280 ≤ i → i < 17312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17280_17296 checked17296_17312

set_option maxHeartbeats 2000000 in
private theorem checked17312_17320 : ∀ i, 17312 ≤ i → i < 17320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17320_17328 : ∀ i, 17320 ≤ i → i < 17328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17320) (count := 8) rfl

private theorem checked17312_17328 : ∀ i, 17312 ≤ i → i < 17328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17312_17320 checked17320_17328

set_option maxHeartbeats 2000000 in
private theorem checked17328_17336 : ∀ i, 17328 ≤ i → i < 17336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17336_17344 : ∀ i, 17336 ≤ i → i < 17344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17336) (count := 8) rfl

private theorem checked17328_17344 : ∀ i, 17328 ≤ i → i < 17344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17328_17336 checked17336_17344

private theorem checked17312_17344 : ∀ i, 17312 ≤ i → i < 17344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17312_17328 checked17328_17344

private theorem checked17280_17344 : ∀ i, 17280 ≤ i → i < 17344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17280_17312 checked17312_17344

set_option maxHeartbeats 2000000 in
private theorem checked17344_17352 : ∀ i, 17344 ≤ i → i < 17352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17352_17360 : ∀ i, 17352 ≤ i → i < 17360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17352) (count := 8) rfl

private theorem checked17344_17360 : ∀ i, 17344 ≤ i → i < 17360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17344_17352 checked17352_17360

set_option maxHeartbeats 2000000 in
private theorem checked17360_17368 : ∀ i, 17360 ≤ i → i < 17368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17368_17376 : ∀ i, 17368 ≤ i → i < 17376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17368) (count := 8) rfl

private theorem checked17360_17376 : ∀ i, 17360 ≤ i → i < 17376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17360_17368 checked17368_17376

private theorem checked17344_17376 : ∀ i, 17344 ≤ i → i < 17376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17344_17360 checked17360_17376

set_option maxHeartbeats 2000000 in
private theorem checked17376_17384 : ∀ i, 17376 ≤ i → i < 17384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17384_17392 : ∀ i, 17384 ≤ i → i < 17392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17384) (count := 8) rfl

private theorem checked17376_17392 : ∀ i, 17376 ≤ i → i < 17392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17376_17384 checked17384_17392

set_option maxHeartbeats 2000000 in
private theorem checked17392_17400 : ∀ i, 17392 ≤ i → i < 17400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17400_17408 : ∀ i, 17400 ≤ i → i < 17408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17400) (count := 8) rfl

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

namespace Part17408

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked17408_17416 : ∀ i, 17408 ≤ i → i < 17416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17416_17424 : ∀ i, 17416 ≤ i → i < 17424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17416) (count := 8) rfl

private theorem checked17408_17424 : ∀ i, 17408 ≤ i → i < 17424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17408_17416 checked17416_17424

set_option maxHeartbeats 2000000 in
private theorem checked17424_17432 : ∀ i, 17424 ≤ i → i < 17432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17432_17440 : ∀ i, 17432 ≤ i → i < 17440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17432) (count := 8) rfl

private theorem checked17424_17440 : ∀ i, 17424 ≤ i → i < 17440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17424_17432 checked17432_17440

private theorem checked17408_17440 : ∀ i, 17408 ≤ i → i < 17440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17408_17424 checked17424_17440

set_option maxHeartbeats 2000000 in
private theorem checked17440_17448 : ∀ i, 17440 ≤ i → i < 17448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17448_17456 : ∀ i, 17448 ≤ i → i < 17456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17448) (count := 8) rfl

private theorem checked17440_17456 : ∀ i, 17440 ≤ i → i < 17456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17440_17448 checked17448_17456

set_option maxHeartbeats 2000000 in
private theorem checked17456_17464 : ∀ i, 17456 ≤ i → i < 17464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17464_17472 : ∀ i, 17464 ≤ i → i < 17472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17464) (count := 8) rfl

private theorem checked17456_17472 : ∀ i, 17456 ≤ i → i < 17472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17456_17464 checked17464_17472

private theorem checked17440_17472 : ∀ i, 17440 ≤ i → i < 17472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17440_17456 checked17456_17472

private theorem checked17408_17472 : ∀ i, 17408 ≤ i → i < 17472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17408_17440 checked17440_17472

set_option maxHeartbeats 2000000 in
private theorem checked17472_17480 : ∀ i, 17472 ≤ i → i < 17480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17480_17488 : ∀ i, 17480 ≤ i → i < 17488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17480) (count := 8) rfl

private theorem checked17472_17488 : ∀ i, 17472 ≤ i → i < 17488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17472_17480 checked17480_17488

set_option maxHeartbeats 2000000 in
private theorem checked17488_17496 : ∀ i, 17488 ≤ i → i < 17496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17496_17504 : ∀ i, 17496 ≤ i → i < 17504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17496) (count := 8) rfl

private theorem checked17488_17504 : ∀ i, 17488 ≤ i → i < 17504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17488_17496 checked17496_17504

private theorem checked17472_17504 : ∀ i, 17472 ≤ i → i < 17504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17472_17488 checked17488_17504

set_option maxHeartbeats 2000000 in
private theorem checked17504_17512 : ∀ i, 17504 ≤ i → i < 17512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17512_17520 : ∀ i, 17512 ≤ i → i < 17520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17512) (count := 8) rfl

private theorem checked17504_17520 : ∀ i, 17504 ≤ i → i < 17520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17504_17512 checked17512_17520

set_option maxHeartbeats 2000000 in
private theorem checked17520_17528 : ∀ i, 17520 ≤ i → i < 17528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17528_17536 : ∀ i, 17528 ≤ i → i < 17536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17528) (count := 8) rfl

private theorem checked17520_17536 : ∀ i, 17520 ≤ i → i < 17536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17520_17528 checked17528_17536

private theorem checked17504_17536 : ∀ i, 17504 ≤ i → i < 17536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17504_17520 checked17520_17536

private theorem checked17472_17536 : ∀ i, 17472 ≤ i → i < 17536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17472_17504 checked17504_17536

private theorem checked17408_17536 : ∀ i, 17408 ≤ i → i < 17536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17408_17472 checked17472_17536

set_option maxHeartbeats 2000000 in
private theorem checked17536_17544 : ∀ i, 17536 ≤ i → i < 17544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17544_17552 : ∀ i, 17544 ≤ i → i < 17552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17544) (count := 8) rfl

private theorem checked17536_17552 : ∀ i, 17536 ≤ i → i < 17552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17536_17544 checked17544_17552

set_option maxHeartbeats 2000000 in
private theorem checked17552_17560 : ∀ i, 17552 ≤ i → i < 17560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17560_17568 : ∀ i, 17560 ≤ i → i < 17568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17560) (count := 8) rfl

private theorem checked17552_17568 : ∀ i, 17552 ≤ i → i < 17568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17552_17560 checked17560_17568

private theorem checked17536_17568 : ∀ i, 17536 ≤ i → i < 17568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17536_17552 checked17552_17568

set_option maxHeartbeats 2000000 in
private theorem checked17568_17576 : ∀ i, 17568 ≤ i → i < 17576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17576_17584 : ∀ i, 17576 ≤ i → i < 17584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17576) (count := 8) rfl

private theorem checked17568_17584 : ∀ i, 17568 ≤ i → i < 17584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17568_17576 checked17576_17584

set_option maxHeartbeats 2000000 in
private theorem checked17584_17592 : ∀ i, 17584 ≤ i → i < 17592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17592_17600 : ∀ i, 17592 ≤ i → i < 17600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17592) (count := 8) rfl

private theorem checked17584_17600 : ∀ i, 17584 ≤ i → i < 17600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17584_17592 checked17592_17600

private theorem checked17568_17600 : ∀ i, 17568 ≤ i → i < 17600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17568_17584 checked17584_17600

private theorem checked17536_17600 : ∀ i, 17536 ≤ i → i < 17600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17536_17568 checked17568_17600

set_option maxHeartbeats 2000000 in
private theorem checked17600_17608 : ∀ i, 17600 ≤ i → i < 17608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17608_17616 : ∀ i, 17608 ≤ i → i < 17616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17608) (count := 8) rfl

private theorem checked17600_17616 : ∀ i, 17600 ≤ i → i < 17616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17600_17608 checked17608_17616

set_option maxHeartbeats 2000000 in
private theorem checked17616_17624 : ∀ i, 17616 ≤ i → i < 17624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17624_17632 : ∀ i, 17624 ≤ i → i < 17632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17624) (count := 8) rfl

private theorem checked17616_17632 : ∀ i, 17616 ≤ i → i < 17632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17616_17624 checked17624_17632

private theorem checked17600_17632 : ∀ i, 17600 ≤ i → i < 17632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17600_17616 checked17616_17632

set_option maxHeartbeats 2000000 in
private theorem checked17632_17640 : ∀ i, 17632 ≤ i → i < 17640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17640_17648 : ∀ i, 17640 ≤ i → i < 17648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17640) (count := 8) rfl

private theorem checked17632_17648 : ∀ i, 17632 ≤ i → i < 17648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17632_17640 checked17640_17648

set_option maxHeartbeats 2000000 in
private theorem checked17648_17656 : ∀ i, 17648 ≤ i → i < 17656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17656_17664 : ∀ i, 17656 ≤ i → i < 17664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17656) (count := 8) rfl

private theorem checked17648_17664 : ∀ i, 17648 ≤ i → i < 17664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17648_17656 checked17656_17664

private theorem checked17632_17664 : ∀ i, 17632 ≤ i → i < 17664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17632_17648 checked17648_17664

private theorem checked17600_17664 : ∀ i, 17600 ≤ i → i < 17664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17600_17632 checked17632_17664

private theorem checked17536_17664 : ∀ i, 17536 ≤ i → i < 17664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17536_17600 checked17600_17664

private theorem checked17408_17664 : ∀ i, 17408 ≤ i → i < 17664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17408_17536 checked17536_17664

end Part17408

namespace Part17664

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked17664_17672 : ∀ i, 17664 ≤ i → i < 17672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17672_17680 : ∀ i, 17672 ≤ i → i < 17680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17672) (count := 8) rfl

private theorem checked17664_17680 : ∀ i, 17664 ≤ i → i < 17680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17664_17672 checked17672_17680

set_option maxHeartbeats 2000000 in
private theorem checked17680_17688 : ∀ i, 17680 ≤ i → i < 17688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17688_17696 : ∀ i, 17688 ≤ i → i < 17696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17688) (count := 8) rfl

private theorem checked17680_17696 : ∀ i, 17680 ≤ i → i < 17696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17680_17688 checked17688_17696

private theorem checked17664_17696 : ∀ i, 17664 ≤ i → i < 17696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17664_17680 checked17680_17696

set_option maxHeartbeats 2000000 in
private theorem checked17696_17704 : ∀ i, 17696 ≤ i → i < 17704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17704_17712 : ∀ i, 17704 ≤ i → i < 17712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17704) (count := 8) rfl

private theorem checked17696_17712 : ∀ i, 17696 ≤ i → i < 17712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17696_17704 checked17704_17712

set_option maxHeartbeats 2000000 in
private theorem checked17712_17720 : ∀ i, 17712 ≤ i → i < 17720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17720_17728 : ∀ i, 17720 ≤ i → i < 17728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17720) (count := 8) rfl

private theorem checked17712_17728 : ∀ i, 17712 ≤ i → i < 17728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17712_17720 checked17720_17728

private theorem checked17696_17728 : ∀ i, 17696 ≤ i → i < 17728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17696_17712 checked17712_17728

private theorem checked17664_17728 : ∀ i, 17664 ≤ i → i < 17728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17664_17696 checked17696_17728

set_option maxHeartbeats 2000000 in
private theorem checked17728_17736 : ∀ i, 17728 ≤ i → i < 17736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17736_17744 : ∀ i, 17736 ≤ i → i < 17744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17736) (count := 8) rfl

private theorem checked17728_17744 : ∀ i, 17728 ≤ i → i < 17744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17728_17736 checked17736_17744

set_option maxHeartbeats 2000000 in
private theorem checked17744_17752 : ∀ i, 17744 ≤ i → i < 17752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17752_17760 : ∀ i, 17752 ≤ i → i < 17760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17752) (count := 8) rfl

private theorem checked17744_17760 : ∀ i, 17744 ≤ i → i < 17760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17744_17752 checked17752_17760

private theorem checked17728_17760 : ∀ i, 17728 ≤ i → i < 17760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17728_17744 checked17744_17760

set_option maxHeartbeats 2000000 in
private theorem checked17760_17768 : ∀ i, 17760 ≤ i → i < 17768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17768_17776 : ∀ i, 17768 ≤ i → i < 17776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17768) (count := 8) rfl

private theorem checked17760_17776 : ∀ i, 17760 ≤ i → i < 17776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17760_17768 checked17768_17776

set_option maxHeartbeats 2000000 in
private theorem checked17776_17784 : ∀ i, 17776 ≤ i → i < 17784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17784_17792 : ∀ i, 17784 ≤ i → i < 17792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17784) (count := 8) rfl

private theorem checked17776_17792 : ∀ i, 17776 ≤ i → i < 17792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17776_17784 checked17784_17792

private theorem checked17760_17792 : ∀ i, 17760 ≤ i → i < 17792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17760_17776 checked17776_17792

private theorem checked17728_17792 : ∀ i, 17728 ≤ i → i < 17792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17728_17760 checked17760_17792

private theorem checked17664_17792 : ∀ i, 17664 ≤ i → i < 17792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17664_17728 checked17728_17792

set_option maxHeartbeats 2000000 in
private theorem checked17792_17800 : ∀ i, 17792 ≤ i → i < 17800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17800_17808 : ∀ i, 17800 ≤ i → i < 17808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17800) (count := 8) rfl

private theorem checked17792_17808 : ∀ i, 17792 ≤ i → i < 17808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17792_17800 checked17800_17808

set_option maxHeartbeats 2000000 in
private theorem checked17808_17816 : ∀ i, 17808 ≤ i → i < 17816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17816_17824 : ∀ i, 17816 ≤ i → i < 17824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17816) (count := 8) rfl

private theorem checked17808_17824 : ∀ i, 17808 ≤ i → i < 17824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17808_17816 checked17816_17824

private theorem checked17792_17824 : ∀ i, 17792 ≤ i → i < 17824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17792_17808 checked17808_17824

set_option maxHeartbeats 2000000 in
private theorem checked17824_17832 : ∀ i, 17824 ≤ i → i < 17832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17832_17840 : ∀ i, 17832 ≤ i → i < 17840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17832) (count := 8) rfl

private theorem checked17824_17840 : ∀ i, 17824 ≤ i → i < 17840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17824_17832 checked17832_17840

set_option maxHeartbeats 2000000 in
private theorem checked17840_17848 : ∀ i, 17840 ≤ i → i < 17848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17848_17856 : ∀ i, 17848 ≤ i → i < 17856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17848) (count := 8) rfl

private theorem checked17840_17856 : ∀ i, 17840 ≤ i → i < 17856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17840_17848 checked17848_17856

private theorem checked17824_17856 : ∀ i, 17824 ≤ i → i < 17856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17824_17840 checked17840_17856

private theorem checked17792_17856 : ∀ i, 17792 ≤ i → i < 17856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17792_17824 checked17824_17856

set_option maxHeartbeats 2000000 in
private theorem checked17856_17864 : ∀ i, 17856 ≤ i → i < 17864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17864_17872 : ∀ i, 17864 ≤ i → i < 17872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17864) (count := 8) rfl

private theorem checked17856_17872 : ∀ i, 17856 ≤ i → i < 17872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17856_17864 checked17864_17872

set_option maxHeartbeats 2000000 in
private theorem checked17872_17880 : ∀ i, 17872 ≤ i → i < 17880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17880_17888 : ∀ i, 17880 ≤ i → i < 17888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17880) (count := 8) rfl

private theorem checked17872_17888 : ∀ i, 17872 ≤ i → i < 17888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17872_17880 checked17880_17888

private theorem checked17856_17888 : ∀ i, 17856 ≤ i → i < 17888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17856_17872 checked17872_17888

set_option maxHeartbeats 2000000 in
private theorem checked17888_17896 : ∀ i, 17888 ≤ i → i < 17896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17896_17904 : ∀ i, 17896 ≤ i → i < 17904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17896) (count := 8) rfl

private theorem checked17888_17904 : ∀ i, 17888 ≤ i → i < 17904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17888_17896 checked17896_17904

set_option maxHeartbeats 2000000 in
private theorem checked17904_17912 : ∀ i, 17904 ≤ i → i < 17912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17912_17920 : ∀ i, 17912 ≤ i → i < 17920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17912) (count := 8) rfl

private theorem checked17904_17920 : ∀ i, 17904 ≤ i → i < 17920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17904_17912 checked17912_17920

private theorem checked17888_17920 : ∀ i, 17888 ≤ i → i < 17920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17888_17904 checked17904_17920

private theorem checked17856_17920 : ∀ i, 17856 ≤ i → i < 17920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17856_17888 checked17888_17920

private theorem checked17792_17920 : ∀ i, 17792 ≤ i → i < 17920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17792_17856 checked17856_17920

private theorem checked17664_17920 : ∀ i, 17664 ≤ i → i < 17920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17664_17792 checked17792_17920

end Part17664

namespace Part17920

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked17920_17928 : ∀ i, 17920 ≤ i → i < 17928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17928_17936 : ∀ i, 17928 ≤ i → i < 17936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17928) (count := 8) rfl

private theorem checked17920_17936 : ∀ i, 17920 ≤ i → i < 17936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17920_17928 checked17928_17936

set_option maxHeartbeats 2000000 in
private theorem checked17936_17944 : ∀ i, 17936 ≤ i → i < 17944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17944_17952 : ∀ i, 17944 ≤ i → i < 17952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17944) (count := 8) rfl

private theorem checked17936_17952 : ∀ i, 17936 ≤ i → i < 17952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17936_17944 checked17944_17952

private theorem checked17920_17952 : ∀ i, 17920 ≤ i → i < 17952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17920_17936 checked17936_17952

set_option maxHeartbeats 2000000 in
private theorem checked17952_17960 : ∀ i, 17952 ≤ i → i < 17960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17960_17968 : ∀ i, 17960 ≤ i → i < 17968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17960) (count := 8) rfl

private theorem checked17952_17968 : ∀ i, 17952 ≤ i → i < 17968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17952_17960 checked17960_17968

set_option maxHeartbeats 2000000 in
private theorem checked17968_17976 : ∀ i, 17968 ≤ i → i < 17976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17976_17984 : ∀ i, 17976 ≤ i → i < 17984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17976) (count := 8) rfl

private theorem checked17968_17984 : ∀ i, 17968 ≤ i → i < 17984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17968_17976 checked17976_17984

private theorem checked17952_17984 : ∀ i, 17952 ≤ i → i < 17984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17952_17968 checked17968_17984

private theorem checked17920_17984 : ∀ i, 17920 ≤ i → i < 17984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17920_17952 checked17952_17984

set_option maxHeartbeats 2000000 in
private theorem checked17984_17992 : ∀ i, 17984 ≤ i → i < 17992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked17992_18000 : ∀ i, 17992 ≤ i → i < 18000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17992) (count := 8) rfl

private theorem checked17984_18000 : ∀ i, 17984 ≤ i → i < 18000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17984_17992 checked17992_18000

set_option maxHeartbeats 2000000 in
private theorem checked18000_18008 : ∀ i, 18000 ≤ i → i < 18008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18008_18016 : ∀ i, 18008 ≤ i → i < 18016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18008) (count := 8) rfl

private theorem checked18000_18016 : ∀ i, 18000 ≤ i → i < 18016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18000_18008 checked18008_18016

private theorem checked17984_18016 : ∀ i, 17984 ≤ i → i < 18016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17984_18000 checked18000_18016

set_option maxHeartbeats 2000000 in
private theorem checked18016_18024 : ∀ i, 18016 ≤ i → i < 18024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18024_18032 : ∀ i, 18024 ≤ i → i < 18032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18024) (count := 8) rfl

private theorem checked18016_18032 : ∀ i, 18016 ≤ i → i < 18032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18016_18024 checked18024_18032

set_option maxHeartbeats 2000000 in
private theorem checked18032_18040 : ∀ i, 18032 ≤ i → i < 18040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18040_18048 : ∀ i, 18040 ≤ i → i < 18048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18040) (count := 8) rfl

private theorem checked18032_18048 : ∀ i, 18032 ≤ i → i < 18048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18032_18040 checked18040_18048

private theorem checked18016_18048 : ∀ i, 18016 ≤ i → i < 18048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18016_18032 checked18032_18048

private theorem checked17984_18048 : ∀ i, 17984 ≤ i → i < 18048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17984_18016 checked18016_18048

private theorem checked17920_18048 : ∀ i, 17920 ≤ i → i < 18048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17920_17984 checked17984_18048

set_option maxHeartbeats 2000000 in
private theorem checked18048_18056 : ∀ i, 18048 ≤ i → i < 18056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18056_18064 : ∀ i, 18056 ≤ i → i < 18064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18056) (count := 8) rfl

private theorem checked18048_18064 : ∀ i, 18048 ≤ i → i < 18064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18048_18056 checked18056_18064

set_option maxHeartbeats 2000000 in
private theorem checked18064_18072 : ∀ i, 18064 ≤ i → i < 18072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18072_18080 : ∀ i, 18072 ≤ i → i < 18080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18072) (count := 8) rfl

private theorem checked18064_18080 : ∀ i, 18064 ≤ i → i < 18080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18064_18072 checked18072_18080

private theorem checked18048_18080 : ∀ i, 18048 ≤ i → i < 18080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18048_18064 checked18064_18080

set_option maxHeartbeats 2000000 in
private theorem checked18080_18088 : ∀ i, 18080 ≤ i → i < 18088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18088_18096 : ∀ i, 18088 ≤ i → i < 18096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18088) (count := 8) rfl

private theorem checked18080_18096 : ∀ i, 18080 ≤ i → i < 18096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18080_18088 checked18088_18096

set_option maxHeartbeats 2000000 in
private theorem checked18096_18104 : ∀ i, 18096 ≤ i → i < 18104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18104_18112 : ∀ i, 18104 ≤ i → i < 18112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18104) (count := 8) rfl

private theorem checked18096_18112 : ∀ i, 18096 ≤ i → i < 18112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18096_18104 checked18104_18112

private theorem checked18080_18112 : ∀ i, 18080 ≤ i → i < 18112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18080_18096 checked18096_18112

private theorem checked18048_18112 : ∀ i, 18048 ≤ i → i < 18112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18048_18080 checked18080_18112

set_option maxHeartbeats 2000000 in
private theorem checked18112_18120 : ∀ i, 18112 ≤ i → i < 18120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18120_18128 : ∀ i, 18120 ≤ i → i < 18128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18120) (count := 8) rfl

private theorem checked18112_18128 : ∀ i, 18112 ≤ i → i < 18128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18112_18120 checked18120_18128

set_option maxHeartbeats 2000000 in
private theorem checked18128_18136 : ∀ i, 18128 ≤ i → i < 18136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18136_18144 : ∀ i, 18136 ≤ i → i < 18144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18136) (count := 8) rfl

private theorem checked18128_18144 : ∀ i, 18128 ≤ i → i < 18144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18128_18136 checked18136_18144

private theorem checked18112_18144 : ∀ i, 18112 ≤ i → i < 18144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18112_18128 checked18128_18144

set_option maxHeartbeats 2000000 in
private theorem checked18144_18152 : ∀ i, 18144 ≤ i → i < 18152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18152_18160 : ∀ i, 18152 ≤ i → i < 18160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18152) (count := 8) rfl

private theorem checked18144_18160 : ∀ i, 18144 ≤ i → i < 18160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18144_18152 checked18152_18160

set_option maxHeartbeats 2000000 in
private theorem checked18160_18168 : ∀ i, 18160 ≤ i → i < 18168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18168_18176 : ∀ i, 18168 ≤ i → i < 18176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18168) (count := 8) rfl

private theorem checked18160_18176 : ∀ i, 18160 ≤ i → i < 18176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18160_18168 checked18168_18176

private theorem checked18144_18176 : ∀ i, 18144 ≤ i → i < 18176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18144_18160 checked18160_18176

private theorem checked18112_18176 : ∀ i, 18112 ≤ i → i < 18176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18112_18144 checked18144_18176

private theorem checked18048_18176 : ∀ i, 18048 ≤ i → i < 18176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18048_18112 checked18112_18176

private theorem checked17920_18176 : ∀ i, 17920 ≤ i → i < 18176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17920_18048 checked18048_18176

end Part17920

namespace Part18176

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked18176_18184 : ∀ i, 18176 ≤ i → i < 18184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18184_18192 : ∀ i, 18184 ≤ i → i < 18192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18184) (count := 8) rfl

private theorem checked18176_18192 : ∀ i, 18176 ≤ i → i < 18192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18176_18184 checked18184_18192

set_option maxHeartbeats 2000000 in
private theorem checked18192_18200 : ∀ i, 18192 ≤ i → i < 18200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18200_18208 : ∀ i, 18200 ≤ i → i < 18208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18200) (count := 8) rfl

private theorem checked18192_18208 : ∀ i, 18192 ≤ i → i < 18208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18192_18200 checked18200_18208

private theorem checked18176_18208 : ∀ i, 18176 ≤ i → i < 18208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18176_18192 checked18192_18208

set_option maxHeartbeats 2000000 in
private theorem checked18208_18216 : ∀ i, 18208 ≤ i → i < 18216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18216_18224 : ∀ i, 18216 ≤ i → i < 18224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18216) (count := 8) rfl

private theorem checked18208_18224 : ∀ i, 18208 ≤ i → i < 18224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18208_18216 checked18216_18224

set_option maxHeartbeats 2000000 in
private theorem checked18224_18232 : ∀ i, 18224 ≤ i → i < 18232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18232_18240 : ∀ i, 18232 ≤ i → i < 18240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18232) (count := 8) rfl

private theorem checked18224_18240 : ∀ i, 18224 ≤ i → i < 18240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18224_18232 checked18232_18240

private theorem checked18208_18240 : ∀ i, 18208 ≤ i → i < 18240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18208_18224 checked18224_18240

private theorem checked18176_18240 : ∀ i, 18176 ≤ i → i < 18240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18176_18208 checked18208_18240

set_option maxHeartbeats 2000000 in
private theorem checked18240_18248 : ∀ i, 18240 ≤ i → i < 18248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18248_18256 : ∀ i, 18248 ≤ i → i < 18256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18248) (count := 8) rfl

private theorem checked18240_18256 : ∀ i, 18240 ≤ i → i < 18256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18240_18248 checked18248_18256

set_option maxHeartbeats 2000000 in
private theorem checked18256_18264 : ∀ i, 18256 ≤ i → i < 18264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18264_18272 : ∀ i, 18264 ≤ i → i < 18272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18264) (count := 8) rfl

private theorem checked18256_18272 : ∀ i, 18256 ≤ i → i < 18272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18256_18264 checked18264_18272

private theorem checked18240_18272 : ∀ i, 18240 ≤ i → i < 18272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18240_18256 checked18256_18272

set_option maxHeartbeats 2000000 in
private theorem checked18272_18280 : ∀ i, 18272 ≤ i → i < 18280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18280_18288 : ∀ i, 18280 ≤ i → i < 18288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18280) (count := 8) rfl

private theorem checked18272_18288 : ∀ i, 18272 ≤ i → i < 18288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18272_18280 checked18280_18288

set_option maxHeartbeats 2000000 in
private theorem checked18288_18296 : ∀ i, 18288 ≤ i → i < 18296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18296_18304 : ∀ i, 18296 ≤ i → i < 18304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18296) (count := 8) rfl

private theorem checked18288_18304 : ∀ i, 18288 ≤ i → i < 18304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18288_18296 checked18296_18304

private theorem checked18272_18304 : ∀ i, 18272 ≤ i → i < 18304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18272_18288 checked18288_18304

private theorem checked18240_18304 : ∀ i, 18240 ≤ i → i < 18304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18240_18272 checked18272_18304

private theorem checked18176_18304 : ∀ i, 18176 ≤ i → i < 18304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18176_18240 checked18240_18304

set_option maxHeartbeats 2000000 in
private theorem checked18304_18312 : ∀ i, 18304 ≤ i → i < 18312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18312_18320 : ∀ i, 18312 ≤ i → i < 18320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18312) (count := 8) rfl

private theorem checked18304_18320 : ∀ i, 18304 ≤ i → i < 18320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18304_18312 checked18312_18320

set_option maxHeartbeats 2000000 in
private theorem checked18320_18328 : ∀ i, 18320 ≤ i → i < 18328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18328_18336 : ∀ i, 18328 ≤ i → i < 18336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18328) (count := 8) rfl

private theorem checked18320_18336 : ∀ i, 18320 ≤ i → i < 18336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18320_18328 checked18328_18336

private theorem checked18304_18336 : ∀ i, 18304 ≤ i → i < 18336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18304_18320 checked18320_18336

set_option maxHeartbeats 2000000 in
private theorem checked18336_18344 : ∀ i, 18336 ≤ i → i < 18344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18344_18352 : ∀ i, 18344 ≤ i → i < 18352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18344) (count := 8) rfl

private theorem checked18336_18352 : ∀ i, 18336 ≤ i → i < 18352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18336_18344 checked18344_18352

set_option maxHeartbeats 2000000 in
private theorem checked18352_18360 : ∀ i, 18352 ≤ i → i < 18360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18360_18368 : ∀ i, 18360 ≤ i → i < 18368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18360) (count := 8) rfl

private theorem checked18352_18368 : ∀ i, 18352 ≤ i → i < 18368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18352_18360 checked18360_18368

private theorem checked18336_18368 : ∀ i, 18336 ≤ i → i < 18368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18336_18352 checked18352_18368

private theorem checked18304_18368 : ∀ i, 18304 ≤ i → i < 18368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18304_18336 checked18336_18368

set_option maxHeartbeats 2000000 in
private theorem checked18368_18376 : ∀ i, 18368 ≤ i → i < 18376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18376_18384 : ∀ i, 18376 ≤ i → i < 18384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18376) (count := 8) rfl

private theorem checked18368_18384 : ∀ i, 18368 ≤ i → i < 18384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18368_18376 checked18376_18384

set_option maxHeartbeats 2000000 in
private theorem checked18384_18392 : ∀ i, 18384 ≤ i → i < 18392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18392_18400 : ∀ i, 18392 ≤ i → i < 18400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18392) (count := 8) rfl

private theorem checked18384_18400 : ∀ i, 18384 ≤ i → i < 18400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18384_18392 checked18392_18400

private theorem checked18368_18400 : ∀ i, 18368 ≤ i → i < 18400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18368_18384 checked18384_18400

set_option maxHeartbeats 2000000 in
private theorem checked18400_18408 : ∀ i, 18400 ≤ i → i < 18408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18408_18416 : ∀ i, 18408 ≤ i → i < 18416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18408) (count := 8) rfl

private theorem checked18400_18416 : ∀ i, 18400 ≤ i → i < 18416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18400_18408 checked18408_18416

set_option maxHeartbeats 2000000 in
private theorem checked18416_18424 : ∀ i, 18416 ≤ i → i < 18424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked18424_18432 : ∀ i, 18424 ≤ i → i < 18432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18424) (count := 8) rfl

private theorem checked18416_18432 : ∀ i, 18416 ≤ i → i < 18432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18416_18424 checked18424_18432

private theorem checked18400_18432 : ∀ i, 18400 ≤ i → i < 18432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18400_18416 checked18416_18432

private theorem checked18368_18432 : ∀ i, 18368 ≤ i → i < 18432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18368_18400 checked18400_18432

private theorem checked18304_18432 : ∀ i, 18304 ≤ i → i < 18432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18304_18368 checked18368_18432

private theorem checked18176_18432 : ∀ i, 18176 ≤ i → i < 18432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18176_18304 checked18304_18432

end Part18176

theorem checked (i : Nat) (lo : 16384 ≤ i) (hi : i < 18432) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split (replay_split Part16384.checked16384_16640
  Part16640.checked16640_16896)
  (replay_split Part16896.checked16896_17152
  Part17152.checked17152_17408))
  (replay_split (replay_split Part17408.checked17408_17664
  Part17664.checked17664_17920)
  (replay_split Part17920.checked17920_18176
  Part18176.checked18176_18432))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From16384
