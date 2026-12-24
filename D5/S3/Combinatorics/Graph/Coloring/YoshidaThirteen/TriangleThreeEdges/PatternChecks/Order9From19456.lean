/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order9From19456
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 19456 through 20479. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From19456

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part19456

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked19456_19464 : ∀ i, 19456 ≤ i → i < 19464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19464_19472 : ∀ i, 19464 ≤ i → i < 19472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19464) (count := 8) (by decide +kernel)

private theorem checked19456_19472 : ∀ i, 19456 ≤ i → i < 19472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19456_19464 checked19464_19472

set_option maxHeartbeats 2000000 in
private theorem checked19472_19480 : ∀ i, 19472 ≤ i → i < 19480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19480_19488 : ∀ i, 19480 ≤ i → i < 19488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19480) (count := 8) (by decide +kernel)

private theorem checked19472_19488 : ∀ i, 19472 ≤ i → i < 19488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19472_19480 checked19480_19488

private theorem checked19456_19488 : ∀ i, 19456 ≤ i → i < 19488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19456_19472 checked19472_19488

set_option maxHeartbeats 2000000 in
private theorem checked19488_19496 : ∀ i, 19488 ≤ i → i < 19496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19496_19504 : ∀ i, 19496 ≤ i → i < 19504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19496) (count := 8) (by decide +kernel)

private theorem checked19488_19504 : ∀ i, 19488 ≤ i → i < 19504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19488_19496 checked19496_19504

set_option maxHeartbeats 2000000 in
private theorem checked19504_19512 : ∀ i, 19504 ≤ i → i < 19512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19512_19520 : ∀ i, 19512 ≤ i → i < 19520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19512) (count := 8) (by decide +kernel)

private theorem checked19504_19520 : ∀ i, 19504 ≤ i → i < 19520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19504_19512 checked19512_19520

private theorem checked19488_19520 : ∀ i, 19488 ≤ i → i < 19520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19488_19504 checked19504_19520

private theorem checked19456_19520 : ∀ i, 19456 ≤ i → i < 19520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19456_19488 checked19488_19520

set_option maxHeartbeats 2000000 in
private theorem checked19520_19528 : ∀ i, 19520 ≤ i → i < 19528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19528_19536 : ∀ i, 19528 ≤ i → i < 19536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19528) (count := 8) (by decide +kernel)

private theorem checked19520_19536 : ∀ i, 19520 ≤ i → i < 19536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19520_19528 checked19528_19536

set_option maxHeartbeats 2000000 in
private theorem checked19536_19544 : ∀ i, 19536 ≤ i → i < 19544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19544_19552 : ∀ i, 19544 ≤ i → i < 19552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19544) (count := 8) (by decide +kernel)

private theorem checked19536_19552 : ∀ i, 19536 ≤ i → i < 19552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19536_19544 checked19544_19552

private theorem checked19520_19552 : ∀ i, 19520 ≤ i → i < 19552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19520_19536 checked19536_19552

set_option maxHeartbeats 2000000 in
private theorem checked19552_19560 : ∀ i, 19552 ≤ i → i < 19560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19560_19568 : ∀ i, 19560 ≤ i → i < 19568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19560) (count := 8) (by decide +kernel)

private theorem checked19552_19568 : ∀ i, 19552 ≤ i → i < 19568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19552_19560 checked19560_19568

set_option maxHeartbeats 2000000 in
private theorem checked19568_19576 : ∀ i, 19568 ≤ i → i < 19576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19576_19584 : ∀ i, 19576 ≤ i → i < 19584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19576) (count := 8) (by decide +kernel)

private theorem checked19568_19584 : ∀ i, 19568 ≤ i → i < 19584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19568_19576 checked19576_19584

private theorem checked19552_19584 : ∀ i, 19552 ≤ i → i < 19584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19552_19568 checked19568_19584

private theorem checked19520_19584 : ∀ i, 19520 ≤ i → i < 19584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19520_19552 checked19552_19584

private theorem checked19456_19584 : ∀ i, 19456 ≤ i → i < 19584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19456_19520 checked19520_19584

set_option maxHeartbeats 2000000 in
private theorem checked19584_19592 : ∀ i, 19584 ≤ i → i < 19592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19592_19600 : ∀ i, 19592 ≤ i → i < 19600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19592) (count := 8) (by decide +kernel)

private theorem checked19584_19600 : ∀ i, 19584 ≤ i → i < 19600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19584_19592 checked19592_19600

set_option maxHeartbeats 2000000 in
private theorem checked19600_19608 : ∀ i, 19600 ≤ i → i < 19608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19608_19616 : ∀ i, 19608 ≤ i → i < 19616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19608) (count := 8) (by decide +kernel)

private theorem checked19600_19616 : ∀ i, 19600 ≤ i → i < 19616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19600_19608 checked19608_19616

private theorem checked19584_19616 : ∀ i, 19584 ≤ i → i < 19616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19584_19600 checked19600_19616

set_option maxHeartbeats 2000000 in
private theorem checked19616_19624 : ∀ i, 19616 ≤ i → i < 19624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19624_19632 : ∀ i, 19624 ≤ i → i < 19632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19624) (count := 8) (by decide +kernel)

private theorem checked19616_19632 : ∀ i, 19616 ≤ i → i < 19632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19616_19624 checked19624_19632

set_option maxHeartbeats 2000000 in
private theorem checked19632_19640 : ∀ i, 19632 ≤ i → i < 19640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19640_19648 : ∀ i, 19640 ≤ i → i < 19648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19640) (count := 8) (by decide +kernel)

private theorem checked19632_19648 : ∀ i, 19632 ≤ i → i < 19648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19632_19640 checked19640_19648

private theorem checked19616_19648 : ∀ i, 19616 ≤ i → i < 19648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19616_19632 checked19632_19648

private theorem checked19584_19648 : ∀ i, 19584 ≤ i → i < 19648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19584_19616 checked19616_19648

set_option maxHeartbeats 2000000 in
private theorem checked19648_19656 : ∀ i, 19648 ≤ i → i < 19656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19656_19664 : ∀ i, 19656 ≤ i → i < 19664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19656) (count := 8) (by decide +kernel)

private theorem checked19648_19664 : ∀ i, 19648 ≤ i → i < 19664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19648_19656 checked19656_19664

set_option maxHeartbeats 2000000 in
private theorem checked19664_19672 : ∀ i, 19664 ≤ i → i < 19672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19672_19680 : ∀ i, 19672 ≤ i → i < 19680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19672) (count := 8) (by decide +kernel)

private theorem checked19664_19680 : ∀ i, 19664 ≤ i → i < 19680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19664_19672 checked19672_19680

private theorem checked19648_19680 : ∀ i, 19648 ≤ i → i < 19680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19648_19664 checked19664_19680

set_option maxHeartbeats 2000000 in
private theorem checked19680_19688 : ∀ i, 19680 ≤ i → i < 19688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19688_19696 : ∀ i, 19688 ≤ i → i < 19696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19688) (count := 8) (by decide +kernel)

private theorem checked19680_19696 : ∀ i, 19680 ≤ i → i < 19696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19680_19688 checked19688_19696

set_option maxHeartbeats 2000000 in
private theorem checked19696_19704 : ∀ i, 19696 ≤ i → i < 19704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19704_19712 : ∀ i, 19704 ≤ i → i < 19712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19704) (count := 8) (by decide +kernel)

private theorem checked19696_19712 : ∀ i, 19696 ≤ i → i < 19712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19696_19704 checked19704_19712

private theorem checked19680_19712 : ∀ i, 19680 ≤ i → i < 19712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19680_19696 checked19696_19712

private theorem checked19648_19712 : ∀ i, 19648 ≤ i → i < 19712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19648_19680 checked19680_19712

private theorem checked19584_19712 : ∀ i, 19584 ≤ i → i < 19712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19584_19648 checked19648_19712

private theorem checked19456_19712 : ∀ i, 19456 ≤ i → i < 19712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19456_19584 checked19584_19712

end Part19456

namespace Part19712

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked19712_19720 : ∀ i, 19712 ≤ i → i < 19720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19720_19728 : ∀ i, 19720 ≤ i → i < 19728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19720) (count := 8) (by decide +kernel)

private theorem checked19712_19728 : ∀ i, 19712 ≤ i → i < 19728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19712_19720 checked19720_19728

set_option maxHeartbeats 2000000 in
private theorem checked19728_19736 : ∀ i, 19728 ≤ i → i < 19736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19736_19744 : ∀ i, 19736 ≤ i → i < 19744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19736) (count := 8) (by decide +kernel)

private theorem checked19728_19744 : ∀ i, 19728 ≤ i → i < 19744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19728_19736 checked19736_19744

private theorem checked19712_19744 : ∀ i, 19712 ≤ i → i < 19744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19712_19728 checked19728_19744

set_option maxHeartbeats 2000000 in
private theorem checked19744_19752 : ∀ i, 19744 ≤ i → i < 19752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19752_19760 : ∀ i, 19752 ≤ i → i < 19760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19752) (count := 8) (by decide +kernel)

private theorem checked19744_19760 : ∀ i, 19744 ≤ i → i < 19760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19744_19752 checked19752_19760

set_option maxHeartbeats 2000000 in
private theorem checked19760_19768 : ∀ i, 19760 ≤ i → i < 19768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19768_19776 : ∀ i, 19768 ≤ i → i < 19776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19768) (count := 8) (by decide +kernel)

private theorem checked19760_19776 : ∀ i, 19760 ≤ i → i < 19776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19760_19768 checked19768_19776

private theorem checked19744_19776 : ∀ i, 19744 ≤ i → i < 19776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19744_19760 checked19760_19776

private theorem checked19712_19776 : ∀ i, 19712 ≤ i → i < 19776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19712_19744 checked19744_19776

set_option maxHeartbeats 2000000 in
private theorem checked19776_19784 : ∀ i, 19776 ≤ i → i < 19784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19784_19792 : ∀ i, 19784 ≤ i → i < 19792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19784) (count := 8) (by decide +kernel)

private theorem checked19776_19792 : ∀ i, 19776 ≤ i → i < 19792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19776_19784 checked19784_19792

set_option maxHeartbeats 2000000 in
private theorem checked19792_19800 : ∀ i, 19792 ≤ i → i < 19800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19800_19808 : ∀ i, 19800 ≤ i → i < 19808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19800) (count := 8) (by decide +kernel)

private theorem checked19792_19808 : ∀ i, 19792 ≤ i → i < 19808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19792_19800 checked19800_19808

private theorem checked19776_19808 : ∀ i, 19776 ≤ i → i < 19808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19776_19792 checked19792_19808

set_option maxHeartbeats 2000000 in
private theorem checked19808_19816 : ∀ i, 19808 ≤ i → i < 19816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19816_19824 : ∀ i, 19816 ≤ i → i < 19824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19816) (count := 8) (by decide +kernel)

private theorem checked19808_19824 : ∀ i, 19808 ≤ i → i < 19824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19808_19816 checked19816_19824

set_option maxHeartbeats 2000000 in
private theorem checked19824_19832 : ∀ i, 19824 ≤ i → i < 19832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19832_19840 : ∀ i, 19832 ≤ i → i < 19840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19832) (count := 8) (by decide +kernel)

private theorem checked19824_19840 : ∀ i, 19824 ≤ i → i < 19840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19824_19832 checked19832_19840

private theorem checked19808_19840 : ∀ i, 19808 ≤ i → i < 19840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19808_19824 checked19824_19840

private theorem checked19776_19840 : ∀ i, 19776 ≤ i → i < 19840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19776_19808 checked19808_19840

private theorem checked19712_19840 : ∀ i, 19712 ≤ i → i < 19840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19712_19776 checked19776_19840

set_option maxHeartbeats 2000000 in
private theorem checked19840_19848 : ∀ i, 19840 ≤ i → i < 19848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19848_19856 : ∀ i, 19848 ≤ i → i < 19856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19848) (count := 8) (by decide +kernel)

private theorem checked19840_19856 : ∀ i, 19840 ≤ i → i < 19856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19840_19848 checked19848_19856

set_option maxHeartbeats 2000000 in
private theorem checked19856_19864 : ∀ i, 19856 ≤ i → i < 19864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19864_19872 : ∀ i, 19864 ≤ i → i < 19872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19864) (count := 8) (by decide +kernel)

private theorem checked19856_19872 : ∀ i, 19856 ≤ i → i < 19872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19856_19864 checked19864_19872

private theorem checked19840_19872 : ∀ i, 19840 ≤ i → i < 19872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19840_19856 checked19856_19872

set_option maxHeartbeats 2000000 in
private theorem checked19872_19880 : ∀ i, 19872 ≤ i → i < 19880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19880_19888 : ∀ i, 19880 ≤ i → i < 19888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19880) (count := 8) (by decide +kernel)

private theorem checked19872_19888 : ∀ i, 19872 ≤ i → i < 19888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19872_19880 checked19880_19888

set_option maxHeartbeats 2000000 in
private theorem checked19888_19896 : ∀ i, 19888 ≤ i → i < 19896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19896_19904 : ∀ i, 19896 ≤ i → i < 19904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19896) (count := 8) (by decide +kernel)

private theorem checked19888_19904 : ∀ i, 19888 ≤ i → i < 19904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19888_19896 checked19896_19904

private theorem checked19872_19904 : ∀ i, 19872 ≤ i → i < 19904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19872_19888 checked19888_19904

private theorem checked19840_19904 : ∀ i, 19840 ≤ i → i < 19904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19840_19872 checked19872_19904

set_option maxHeartbeats 2000000 in
private theorem checked19904_19912 : ∀ i, 19904 ≤ i → i < 19912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19912_19920 : ∀ i, 19912 ≤ i → i < 19920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19912) (count := 8) (by decide +kernel)

private theorem checked19904_19920 : ∀ i, 19904 ≤ i → i < 19920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19904_19912 checked19912_19920

set_option maxHeartbeats 2000000 in
private theorem checked19920_19928 : ∀ i, 19920 ≤ i → i < 19928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19928_19936 : ∀ i, 19928 ≤ i → i < 19936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19928) (count := 8) (by decide +kernel)

private theorem checked19920_19936 : ∀ i, 19920 ≤ i → i < 19936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19920_19928 checked19928_19936

private theorem checked19904_19936 : ∀ i, 19904 ≤ i → i < 19936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19904_19920 checked19920_19936

set_option maxHeartbeats 2000000 in
private theorem checked19936_19944 : ∀ i, 19936 ≤ i → i < 19944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19944_19952 : ∀ i, 19944 ≤ i → i < 19952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19944) (count := 8) (by decide +kernel)

private theorem checked19936_19952 : ∀ i, 19936 ≤ i → i < 19952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19936_19944 checked19944_19952

set_option maxHeartbeats 2000000 in
private theorem checked19952_19960 : ∀ i, 19952 ≤ i → i < 19960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19960_19968 : ∀ i, 19960 ≤ i → i < 19968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19960) (count := 8) (by decide +kernel)

private theorem checked19952_19968 : ∀ i, 19952 ≤ i → i < 19968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19952_19960 checked19960_19968

private theorem checked19936_19968 : ∀ i, 19936 ≤ i → i < 19968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19936_19952 checked19952_19968

private theorem checked19904_19968 : ∀ i, 19904 ≤ i → i < 19968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19904_19936 checked19936_19968

private theorem checked19840_19968 : ∀ i, 19840 ≤ i → i < 19968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19840_19904 checked19904_19968

private theorem checked19712_19968 : ∀ i, 19712 ≤ i → i < 19968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19712_19840 checked19840_19968

end Part19712

namespace Part19968

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked19968_19976 : ∀ i, 19968 ≤ i → i < 19976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19976_19984 : ∀ i, 19976 ≤ i → i < 19984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19976) (count := 8) (by decide +kernel)

private theorem checked19968_19984 : ∀ i, 19968 ≤ i → i < 19984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19968_19976 checked19976_19984

set_option maxHeartbeats 2000000 in
private theorem checked19984_19992 : ∀ i, 19984 ≤ i → i < 19992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19992_20000 : ∀ i, 19992 ≤ i → i < 20000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19992) (count := 8) (by decide +kernel)

private theorem checked19984_20000 : ∀ i, 19984 ≤ i → i < 20000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19984_19992 checked19992_20000

private theorem checked19968_20000 : ∀ i, 19968 ≤ i → i < 20000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19968_19984 checked19984_20000

set_option maxHeartbeats 2000000 in
private theorem checked20000_20008 : ∀ i, 20000 ≤ i → i < 20008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20008_20016 : ∀ i, 20008 ≤ i → i < 20016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20008) (count := 8) (by decide +kernel)

private theorem checked20000_20016 : ∀ i, 20000 ≤ i → i < 20016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20000_20008 checked20008_20016

set_option maxHeartbeats 2000000 in
private theorem checked20016_20024 : ∀ i, 20016 ≤ i → i < 20024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20024_20032 : ∀ i, 20024 ≤ i → i < 20032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20024) (count := 8) (by decide +kernel)

private theorem checked20016_20032 : ∀ i, 20016 ≤ i → i < 20032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20016_20024 checked20024_20032

private theorem checked20000_20032 : ∀ i, 20000 ≤ i → i < 20032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20000_20016 checked20016_20032

private theorem checked19968_20032 : ∀ i, 19968 ≤ i → i < 20032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19968_20000 checked20000_20032

set_option maxHeartbeats 2000000 in
private theorem checked20032_20040 : ∀ i, 20032 ≤ i → i < 20040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20040_20048 : ∀ i, 20040 ≤ i → i < 20048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20040) (count := 8) (by decide +kernel)

private theorem checked20032_20048 : ∀ i, 20032 ≤ i → i < 20048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20032_20040 checked20040_20048

set_option maxHeartbeats 2000000 in
private theorem checked20048_20056 : ∀ i, 20048 ≤ i → i < 20056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20056_20064 : ∀ i, 20056 ≤ i → i < 20064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20056) (count := 8) (by decide +kernel)

private theorem checked20048_20064 : ∀ i, 20048 ≤ i → i < 20064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20048_20056 checked20056_20064

private theorem checked20032_20064 : ∀ i, 20032 ≤ i → i < 20064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20032_20048 checked20048_20064

set_option maxHeartbeats 2000000 in
private theorem checked20064_20072 : ∀ i, 20064 ≤ i → i < 20072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20072_20080 : ∀ i, 20072 ≤ i → i < 20080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20072) (count := 8) (by decide +kernel)

private theorem checked20064_20080 : ∀ i, 20064 ≤ i → i < 20080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20064_20072 checked20072_20080

set_option maxHeartbeats 2000000 in
private theorem checked20080_20088 : ∀ i, 20080 ≤ i → i < 20088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20088_20096 : ∀ i, 20088 ≤ i → i < 20096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20088) (count := 8) (by decide +kernel)

private theorem checked20080_20096 : ∀ i, 20080 ≤ i → i < 20096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20080_20088 checked20088_20096

private theorem checked20064_20096 : ∀ i, 20064 ≤ i → i < 20096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20064_20080 checked20080_20096

private theorem checked20032_20096 : ∀ i, 20032 ≤ i → i < 20096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20032_20064 checked20064_20096

private theorem checked19968_20096 : ∀ i, 19968 ≤ i → i < 20096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19968_20032 checked20032_20096

set_option maxHeartbeats 2000000 in
private theorem checked20096_20104 : ∀ i, 20096 ≤ i → i < 20104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20104_20112 : ∀ i, 20104 ≤ i → i < 20112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20104) (count := 8) (by decide +kernel)

private theorem checked20096_20112 : ∀ i, 20096 ≤ i → i < 20112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20096_20104 checked20104_20112

set_option maxHeartbeats 2000000 in
private theorem checked20112_20120 : ∀ i, 20112 ≤ i → i < 20120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20120_20128 : ∀ i, 20120 ≤ i → i < 20128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20120) (count := 8) (by decide +kernel)

private theorem checked20112_20128 : ∀ i, 20112 ≤ i → i < 20128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20112_20120 checked20120_20128

private theorem checked20096_20128 : ∀ i, 20096 ≤ i → i < 20128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20096_20112 checked20112_20128

set_option maxHeartbeats 2000000 in
private theorem checked20128_20136 : ∀ i, 20128 ≤ i → i < 20136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20136_20144 : ∀ i, 20136 ≤ i → i < 20144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20136) (count := 8) (by decide +kernel)

private theorem checked20128_20144 : ∀ i, 20128 ≤ i → i < 20144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20128_20136 checked20136_20144

set_option maxHeartbeats 2000000 in
private theorem checked20144_20152 : ∀ i, 20144 ≤ i → i < 20152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20152_20160 : ∀ i, 20152 ≤ i → i < 20160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20152) (count := 8) (by decide +kernel)

private theorem checked20144_20160 : ∀ i, 20144 ≤ i → i < 20160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20144_20152 checked20152_20160

private theorem checked20128_20160 : ∀ i, 20128 ≤ i → i < 20160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20128_20144 checked20144_20160

private theorem checked20096_20160 : ∀ i, 20096 ≤ i → i < 20160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20096_20128 checked20128_20160

set_option maxHeartbeats 2000000 in
private theorem checked20160_20168 : ∀ i, 20160 ≤ i → i < 20168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20168_20176 : ∀ i, 20168 ≤ i → i < 20176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20168) (count := 8) (by decide +kernel)

private theorem checked20160_20176 : ∀ i, 20160 ≤ i → i < 20176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20160_20168 checked20168_20176

set_option maxHeartbeats 2000000 in
private theorem checked20176_20184 : ∀ i, 20176 ≤ i → i < 20184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20184_20192 : ∀ i, 20184 ≤ i → i < 20192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20184) (count := 8) (by decide +kernel)

private theorem checked20176_20192 : ∀ i, 20176 ≤ i → i < 20192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20176_20184 checked20184_20192

private theorem checked20160_20192 : ∀ i, 20160 ≤ i → i < 20192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20160_20176 checked20176_20192

set_option maxHeartbeats 2000000 in
private theorem checked20192_20200 : ∀ i, 20192 ≤ i → i < 20200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20192) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20200_20208 : ∀ i, 20200 ≤ i → i < 20208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20200) (count := 8) (by decide +kernel)

private theorem checked20192_20208 : ∀ i, 20192 ≤ i → i < 20208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20192_20200 checked20200_20208

set_option maxHeartbeats 2000000 in
private theorem checked20208_20216 : ∀ i, 20208 ≤ i → i < 20216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20208) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20216_20224 : ∀ i, 20216 ≤ i → i < 20224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20216) (count := 8) (by decide +kernel)

private theorem checked20208_20224 : ∀ i, 20208 ≤ i → i < 20224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20208_20216 checked20216_20224

private theorem checked20192_20224 : ∀ i, 20192 ≤ i → i < 20224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20192_20208 checked20208_20224

private theorem checked20160_20224 : ∀ i, 20160 ≤ i → i < 20224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20160_20192 checked20192_20224

private theorem checked20096_20224 : ∀ i, 20096 ≤ i → i < 20224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20096_20160 checked20160_20224

private theorem checked19968_20224 : ∀ i, 19968 ≤ i → i < 20224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19968_20096 checked20096_20224

end Part19968

namespace Part20224

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked20224_20232 : ∀ i, 20224 ≤ i → i < 20232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20224) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20232_20240 : ∀ i, 20232 ≤ i → i < 20240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20232) (count := 8) (by decide +kernel)

private theorem checked20224_20240 : ∀ i, 20224 ≤ i → i < 20240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20224_20232 checked20232_20240

set_option maxHeartbeats 2000000 in
private theorem checked20240_20248 : ∀ i, 20240 ≤ i → i < 20248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20240) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20248_20256 : ∀ i, 20248 ≤ i → i < 20256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20248) (count := 8) (by decide +kernel)

private theorem checked20240_20256 : ∀ i, 20240 ≤ i → i < 20256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20240_20248 checked20248_20256

private theorem checked20224_20256 : ∀ i, 20224 ≤ i → i < 20256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20224_20240 checked20240_20256

set_option maxHeartbeats 2000000 in
private theorem checked20256_20264 : ∀ i, 20256 ≤ i → i < 20264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20256) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20264_20272 : ∀ i, 20264 ≤ i → i < 20272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20264) (count := 8) (by decide +kernel)

private theorem checked20256_20272 : ∀ i, 20256 ≤ i → i < 20272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20256_20264 checked20264_20272

set_option maxHeartbeats 2000000 in
private theorem checked20272_20280 : ∀ i, 20272 ≤ i → i < 20280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20272) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20280_20288 : ∀ i, 20280 ≤ i → i < 20288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20280) (count := 8) (by decide +kernel)

private theorem checked20272_20288 : ∀ i, 20272 ≤ i → i < 20288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20272_20280 checked20280_20288

private theorem checked20256_20288 : ∀ i, 20256 ≤ i → i < 20288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20256_20272 checked20272_20288

private theorem checked20224_20288 : ∀ i, 20224 ≤ i → i < 20288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20224_20256 checked20256_20288

set_option maxHeartbeats 2000000 in
private theorem checked20288_20296 : ∀ i, 20288 ≤ i → i < 20296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20288) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20296_20304 : ∀ i, 20296 ≤ i → i < 20304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20296) (count := 8) (by decide +kernel)

private theorem checked20288_20304 : ∀ i, 20288 ≤ i → i < 20304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20288_20296 checked20296_20304

set_option maxHeartbeats 2000000 in
private theorem checked20304_20312 : ∀ i, 20304 ≤ i → i < 20312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20304) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20312_20320 : ∀ i, 20312 ≤ i → i < 20320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20312) (count := 8) (by decide +kernel)

private theorem checked20304_20320 : ∀ i, 20304 ≤ i → i < 20320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20304_20312 checked20312_20320

private theorem checked20288_20320 : ∀ i, 20288 ≤ i → i < 20320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20288_20304 checked20304_20320

set_option maxHeartbeats 2000000 in
private theorem checked20320_20328 : ∀ i, 20320 ≤ i → i < 20328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20320) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20328_20336 : ∀ i, 20328 ≤ i → i < 20336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20328) (count := 8) (by decide +kernel)

private theorem checked20320_20336 : ∀ i, 20320 ≤ i → i < 20336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20320_20328 checked20328_20336

set_option maxHeartbeats 2000000 in
private theorem checked20336_20344 : ∀ i, 20336 ≤ i → i < 20344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20336) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20344_20352 : ∀ i, 20344 ≤ i → i < 20352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20344) (count := 8) (by decide +kernel)

private theorem checked20336_20352 : ∀ i, 20336 ≤ i → i < 20352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20336_20344 checked20344_20352

private theorem checked20320_20352 : ∀ i, 20320 ≤ i → i < 20352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20320_20336 checked20336_20352

private theorem checked20288_20352 : ∀ i, 20288 ≤ i → i < 20352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20288_20320 checked20320_20352

private theorem checked20224_20352 : ∀ i, 20224 ≤ i → i < 20352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20224_20288 checked20288_20352

set_option maxHeartbeats 2000000 in
private theorem checked20352_20360 : ∀ i, 20352 ≤ i → i < 20360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20352) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20360_20368 : ∀ i, 20360 ≤ i → i < 20368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20360) (count := 8) (by decide +kernel)

private theorem checked20352_20368 : ∀ i, 20352 ≤ i → i < 20368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20352_20360 checked20360_20368

set_option maxHeartbeats 2000000 in
private theorem checked20368_20376 : ∀ i, 20368 ≤ i → i < 20376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20368) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20376_20384 : ∀ i, 20376 ≤ i → i < 20384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20376) (count := 8) (by decide +kernel)

private theorem checked20368_20384 : ∀ i, 20368 ≤ i → i < 20384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20368_20376 checked20376_20384

private theorem checked20352_20384 : ∀ i, 20352 ≤ i → i < 20384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20352_20368 checked20368_20384

set_option maxHeartbeats 2000000 in
private theorem checked20384_20392 : ∀ i, 20384 ≤ i → i < 20392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20384) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20392_20400 : ∀ i, 20392 ≤ i → i < 20400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20392) (count := 8) (by decide +kernel)

private theorem checked20384_20400 : ∀ i, 20384 ≤ i → i < 20400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20384_20392 checked20392_20400

set_option maxHeartbeats 2000000 in
private theorem checked20400_20408 : ∀ i, 20400 ≤ i → i < 20408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20400) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20408_20416 : ∀ i, 20408 ≤ i → i < 20416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20408) (count := 8) (by decide +kernel)

private theorem checked20400_20416 : ∀ i, 20400 ≤ i → i < 20416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20400_20408 checked20408_20416

private theorem checked20384_20416 : ∀ i, 20384 ≤ i → i < 20416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20384_20400 checked20400_20416

private theorem checked20352_20416 : ∀ i, 20352 ≤ i → i < 20416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20352_20384 checked20384_20416

set_option maxHeartbeats 2000000 in
private theorem checked20416_20424 : ∀ i, 20416 ≤ i → i < 20424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20416) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20424_20432 : ∀ i, 20424 ≤ i → i < 20432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20424) (count := 8) (by decide +kernel)

private theorem checked20416_20432 : ∀ i, 20416 ≤ i → i < 20432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20416_20424 checked20424_20432

set_option maxHeartbeats 2000000 in
private theorem checked20432_20440 : ∀ i, 20432 ≤ i → i < 20440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20432) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20440_20448 : ∀ i, 20440 ≤ i → i < 20448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20440) (count := 8) (by decide +kernel)

private theorem checked20432_20448 : ∀ i, 20432 ≤ i → i < 20448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20432_20440 checked20440_20448

private theorem checked20416_20448 : ∀ i, 20416 ≤ i → i < 20448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20416_20432 checked20432_20448

set_option maxHeartbeats 2000000 in
private theorem checked20448_20456 : ∀ i, 20448 ≤ i → i < 20456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20448) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20456_20464 : ∀ i, 20456 ≤ i → i < 20464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20456) (count := 8) (by decide +kernel)

private theorem checked20448_20464 : ∀ i, 20448 ≤ i → i < 20464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20448_20456 checked20456_20464

set_option maxHeartbeats 2000000 in
private theorem checked20464_20472 : ∀ i, 20464 ≤ i → i < 20472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20464) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20472_20480 : ∀ i, 20472 ≤ i → i < 20480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20472) (count := 8) (by decide +kernel)

private theorem checked20464_20480 : ∀ i, 20464 ≤ i → i < 20480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20464_20472 checked20472_20480

private theorem checked20448_20480 : ∀ i, 20448 ≤ i → i < 20480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20448_20464 checked20464_20480

private theorem checked20416_20480 : ∀ i, 20416 ≤ i → i < 20480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20416_20448 checked20448_20480

private theorem checked20352_20480 : ∀ i, 20352 ≤ i → i < 20480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20352_20416 checked20416_20480

private theorem checked20224_20480 : ∀ i, 20224 ≤ i → i < 20480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20224_20352 checked20352_20480

end Part20224

theorem checked (i : Nat) (lo : 19456 ≤ i) (hi : i < 20480) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split Part19456.checked19456_19712
  Part19712.checked19712_19968)
  (replay_split Part19968.checked19968_20224
  Part20224.checked20224_20480)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From19456
