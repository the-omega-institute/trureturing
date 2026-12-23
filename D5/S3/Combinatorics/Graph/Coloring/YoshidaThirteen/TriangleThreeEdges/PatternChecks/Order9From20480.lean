/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order9From20480
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 20480 through 21503. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From20480

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part20480

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked20480_20488 : ∀ i, 20480 ≤ i → i < 20488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20480) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20488_20496 : ∀ i, 20488 ≤ i → i < 20496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20488) (count := 8) (by decide +kernel)

private theorem checked20480_20496 : ∀ i, 20480 ≤ i → i < 20496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20480_20488 checked20488_20496

set_option maxHeartbeats 2000000 in
private theorem checked20496_20504 : ∀ i, 20496 ≤ i → i < 20504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20496) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20504_20512 : ∀ i, 20504 ≤ i → i < 20512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20504) (count := 8) (by decide +kernel)

private theorem checked20496_20512 : ∀ i, 20496 ≤ i → i < 20512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20496_20504 checked20504_20512

private theorem checked20480_20512 : ∀ i, 20480 ≤ i → i < 20512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20480_20496 checked20496_20512

set_option maxHeartbeats 2000000 in
private theorem checked20512_20520 : ∀ i, 20512 ≤ i → i < 20520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20512) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20520_20528 : ∀ i, 20520 ≤ i → i < 20528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20520) (count := 8) (by decide +kernel)

private theorem checked20512_20528 : ∀ i, 20512 ≤ i → i < 20528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20512_20520 checked20520_20528

set_option maxHeartbeats 2000000 in
private theorem checked20528_20536 : ∀ i, 20528 ≤ i → i < 20536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20528) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20536_20544 : ∀ i, 20536 ≤ i → i < 20544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20536) (count := 8) (by decide +kernel)

private theorem checked20528_20544 : ∀ i, 20528 ≤ i → i < 20544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20528_20536 checked20536_20544

private theorem checked20512_20544 : ∀ i, 20512 ≤ i → i < 20544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20512_20528 checked20528_20544

private theorem checked20480_20544 : ∀ i, 20480 ≤ i → i < 20544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20480_20512 checked20512_20544

set_option maxHeartbeats 2000000 in
private theorem checked20544_20552 : ∀ i, 20544 ≤ i → i < 20552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20544) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20552_20560 : ∀ i, 20552 ≤ i → i < 20560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20552) (count := 8) (by decide +kernel)

private theorem checked20544_20560 : ∀ i, 20544 ≤ i → i < 20560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20544_20552 checked20552_20560

set_option maxHeartbeats 2000000 in
private theorem checked20560_20568 : ∀ i, 20560 ≤ i → i < 20568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20560) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20568_20576 : ∀ i, 20568 ≤ i → i < 20576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20568) (count := 8) (by decide +kernel)

private theorem checked20560_20576 : ∀ i, 20560 ≤ i → i < 20576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20560_20568 checked20568_20576

private theorem checked20544_20576 : ∀ i, 20544 ≤ i → i < 20576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20544_20560 checked20560_20576

set_option maxHeartbeats 2000000 in
private theorem checked20576_20584 : ∀ i, 20576 ≤ i → i < 20584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20576) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20584_20592 : ∀ i, 20584 ≤ i → i < 20592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20584) (count := 8) (by decide +kernel)

private theorem checked20576_20592 : ∀ i, 20576 ≤ i → i < 20592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20576_20584 checked20584_20592

set_option maxHeartbeats 2000000 in
private theorem checked20592_20600 : ∀ i, 20592 ≤ i → i < 20600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20592) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20600_20608 : ∀ i, 20600 ≤ i → i < 20608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20600) (count := 8) (by decide +kernel)

private theorem checked20592_20608 : ∀ i, 20592 ≤ i → i < 20608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20592_20600 checked20600_20608

private theorem checked20576_20608 : ∀ i, 20576 ≤ i → i < 20608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20576_20592 checked20592_20608

private theorem checked20544_20608 : ∀ i, 20544 ≤ i → i < 20608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20544_20576 checked20576_20608

private theorem checked20480_20608 : ∀ i, 20480 ≤ i → i < 20608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20480_20544 checked20544_20608

set_option maxHeartbeats 2000000 in
private theorem checked20608_20616 : ∀ i, 20608 ≤ i → i < 20616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20608) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20616_20624 : ∀ i, 20616 ≤ i → i < 20624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20616) (count := 8) (by decide +kernel)

private theorem checked20608_20624 : ∀ i, 20608 ≤ i → i < 20624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20608_20616 checked20616_20624

set_option maxHeartbeats 2000000 in
private theorem checked20624_20632 : ∀ i, 20624 ≤ i → i < 20632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20624) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20632_20640 : ∀ i, 20632 ≤ i → i < 20640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20632) (count := 8) (by decide +kernel)

private theorem checked20624_20640 : ∀ i, 20624 ≤ i → i < 20640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20624_20632 checked20632_20640

private theorem checked20608_20640 : ∀ i, 20608 ≤ i → i < 20640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20608_20624 checked20624_20640

set_option maxHeartbeats 2000000 in
private theorem checked20640_20648 : ∀ i, 20640 ≤ i → i < 20648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20640) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20648_20656 : ∀ i, 20648 ≤ i → i < 20656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20648) (count := 8) (by decide +kernel)

private theorem checked20640_20656 : ∀ i, 20640 ≤ i → i < 20656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20640_20648 checked20648_20656

set_option maxHeartbeats 2000000 in
private theorem checked20656_20664 : ∀ i, 20656 ≤ i → i < 20664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20656) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20664_20672 : ∀ i, 20664 ≤ i → i < 20672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20664) (count := 8) (by decide +kernel)

private theorem checked20656_20672 : ∀ i, 20656 ≤ i → i < 20672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20656_20664 checked20664_20672

private theorem checked20640_20672 : ∀ i, 20640 ≤ i → i < 20672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20640_20656 checked20656_20672

private theorem checked20608_20672 : ∀ i, 20608 ≤ i → i < 20672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20608_20640 checked20640_20672

set_option maxHeartbeats 2000000 in
private theorem checked20672_20680 : ∀ i, 20672 ≤ i → i < 20680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20672) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20680_20688 : ∀ i, 20680 ≤ i → i < 20688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20680) (count := 8) (by decide +kernel)

private theorem checked20672_20688 : ∀ i, 20672 ≤ i → i < 20688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20672_20680 checked20680_20688

set_option maxHeartbeats 2000000 in
private theorem checked20688_20696 : ∀ i, 20688 ≤ i → i < 20696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20688) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20696_20704 : ∀ i, 20696 ≤ i → i < 20704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20696) (count := 8) (by decide +kernel)

private theorem checked20688_20704 : ∀ i, 20688 ≤ i → i < 20704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20688_20696 checked20696_20704

private theorem checked20672_20704 : ∀ i, 20672 ≤ i → i < 20704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20672_20688 checked20688_20704

set_option maxHeartbeats 2000000 in
private theorem checked20704_20712 : ∀ i, 20704 ≤ i → i < 20712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20704) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20712_20720 : ∀ i, 20712 ≤ i → i < 20720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20712) (count := 8) (by decide +kernel)

private theorem checked20704_20720 : ∀ i, 20704 ≤ i → i < 20720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20704_20712 checked20712_20720

set_option maxHeartbeats 2000000 in
private theorem checked20720_20728 : ∀ i, 20720 ≤ i → i < 20728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20720) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20728_20736 : ∀ i, 20728 ≤ i → i < 20736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20728) (count := 8) (by decide +kernel)

private theorem checked20720_20736 : ∀ i, 20720 ≤ i → i < 20736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20720_20728 checked20728_20736

private theorem checked20704_20736 : ∀ i, 20704 ≤ i → i < 20736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20704_20720 checked20720_20736

private theorem checked20672_20736 : ∀ i, 20672 ≤ i → i < 20736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20672_20704 checked20704_20736

private theorem checked20608_20736 : ∀ i, 20608 ≤ i → i < 20736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20608_20672 checked20672_20736

private theorem checked20480_20736 : ∀ i, 20480 ≤ i → i < 20736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20480_20608 checked20608_20736

end Part20480

namespace Part20736

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked20736_20744 : ∀ i, 20736 ≤ i → i < 20744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20736) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20744_20752 : ∀ i, 20744 ≤ i → i < 20752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20744) (count := 8) (by decide +kernel)

private theorem checked20736_20752 : ∀ i, 20736 ≤ i → i < 20752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20736_20744 checked20744_20752

set_option maxHeartbeats 2000000 in
private theorem checked20752_20760 : ∀ i, 20752 ≤ i → i < 20760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20752) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20760_20768 : ∀ i, 20760 ≤ i → i < 20768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20760) (count := 8) (by decide +kernel)

private theorem checked20752_20768 : ∀ i, 20752 ≤ i → i < 20768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20752_20760 checked20760_20768

private theorem checked20736_20768 : ∀ i, 20736 ≤ i → i < 20768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20736_20752 checked20752_20768

set_option maxHeartbeats 2000000 in
private theorem checked20768_20776 : ∀ i, 20768 ≤ i → i < 20776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20768) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20776_20784 : ∀ i, 20776 ≤ i → i < 20784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20776) (count := 8) (by decide +kernel)

private theorem checked20768_20784 : ∀ i, 20768 ≤ i → i < 20784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20768_20776 checked20776_20784

set_option maxHeartbeats 2000000 in
private theorem checked20784_20792 : ∀ i, 20784 ≤ i → i < 20792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20784) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20792_20800 : ∀ i, 20792 ≤ i → i < 20800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20792) (count := 8) (by decide +kernel)

private theorem checked20784_20800 : ∀ i, 20784 ≤ i → i < 20800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20784_20792 checked20792_20800

private theorem checked20768_20800 : ∀ i, 20768 ≤ i → i < 20800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20768_20784 checked20784_20800

private theorem checked20736_20800 : ∀ i, 20736 ≤ i → i < 20800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20736_20768 checked20768_20800

set_option maxHeartbeats 2000000 in
private theorem checked20800_20808 : ∀ i, 20800 ≤ i → i < 20808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20800) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20808_20816 : ∀ i, 20808 ≤ i → i < 20816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20808) (count := 8) (by decide +kernel)

private theorem checked20800_20816 : ∀ i, 20800 ≤ i → i < 20816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20800_20808 checked20808_20816

set_option maxHeartbeats 2000000 in
private theorem checked20816_20824 : ∀ i, 20816 ≤ i → i < 20824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20816) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20824_20832 : ∀ i, 20824 ≤ i → i < 20832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20824) (count := 8) (by decide +kernel)

private theorem checked20816_20832 : ∀ i, 20816 ≤ i → i < 20832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20816_20824 checked20824_20832

private theorem checked20800_20832 : ∀ i, 20800 ≤ i → i < 20832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20800_20816 checked20816_20832

set_option maxHeartbeats 2000000 in
private theorem checked20832_20840 : ∀ i, 20832 ≤ i → i < 20840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20832) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20840_20848 : ∀ i, 20840 ≤ i → i < 20848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20840) (count := 8) (by decide +kernel)

private theorem checked20832_20848 : ∀ i, 20832 ≤ i → i < 20848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20832_20840 checked20840_20848

set_option maxHeartbeats 2000000 in
private theorem checked20848_20856 : ∀ i, 20848 ≤ i → i < 20856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20848) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20856_20864 : ∀ i, 20856 ≤ i → i < 20864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20856) (count := 8) (by decide +kernel)

private theorem checked20848_20864 : ∀ i, 20848 ≤ i → i < 20864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20848_20856 checked20856_20864

private theorem checked20832_20864 : ∀ i, 20832 ≤ i → i < 20864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20832_20848 checked20848_20864

private theorem checked20800_20864 : ∀ i, 20800 ≤ i → i < 20864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20800_20832 checked20832_20864

private theorem checked20736_20864 : ∀ i, 20736 ≤ i → i < 20864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20736_20800 checked20800_20864

set_option maxHeartbeats 2000000 in
private theorem checked20864_20872 : ∀ i, 20864 ≤ i → i < 20872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20864) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20872_20880 : ∀ i, 20872 ≤ i → i < 20880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20872) (count := 8) (by decide +kernel)

private theorem checked20864_20880 : ∀ i, 20864 ≤ i → i < 20880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20864_20872 checked20872_20880

set_option maxHeartbeats 2000000 in
private theorem checked20880_20888 : ∀ i, 20880 ≤ i → i < 20888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20880) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20888_20896 : ∀ i, 20888 ≤ i → i < 20896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20888) (count := 8) (by decide +kernel)

private theorem checked20880_20896 : ∀ i, 20880 ≤ i → i < 20896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20880_20888 checked20888_20896

private theorem checked20864_20896 : ∀ i, 20864 ≤ i → i < 20896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20864_20880 checked20880_20896

set_option maxHeartbeats 2000000 in
private theorem checked20896_20904 : ∀ i, 20896 ≤ i → i < 20904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20896) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20904_20912 : ∀ i, 20904 ≤ i → i < 20912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20904) (count := 8) (by decide +kernel)

private theorem checked20896_20912 : ∀ i, 20896 ≤ i → i < 20912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20896_20904 checked20904_20912

set_option maxHeartbeats 2000000 in
private theorem checked20912_20920 : ∀ i, 20912 ≤ i → i < 20920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20912) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20920_20928 : ∀ i, 20920 ≤ i → i < 20928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20920) (count := 8) (by decide +kernel)

private theorem checked20912_20928 : ∀ i, 20912 ≤ i → i < 20928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20912_20920 checked20920_20928

private theorem checked20896_20928 : ∀ i, 20896 ≤ i → i < 20928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20896_20912 checked20912_20928

private theorem checked20864_20928 : ∀ i, 20864 ≤ i → i < 20928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20864_20896 checked20896_20928

set_option maxHeartbeats 2000000 in
private theorem checked20928_20936 : ∀ i, 20928 ≤ i → i < 20936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20928) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20936_20944 : ∀ i, 20936 ≤ i → i < 20944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20936) (count := 8) (by decide +kernel)

private theorem checked20928_20944 : ∀ i, 20928 ≤ i → i < 20944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20928_20936 checked20936_20944

set_option maxHeartbeats 2000000 in
private theorem checked20944_20952 : ∀ i, 20944 ≤ i → i < 20952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20944) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20952_20960 : ∀ i, 20952 ≤ i → i < 20960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20952) (count := 8) (by decide +kernel)

private theorem checked20944_20960 : ∀ i, 20944 ≤ i → i < 20960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20944_20952 checked20952_20960

private theorem checked20928_20960 : ∀ i, 20928 ≤ i → i < 20960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20928_20944 checked20944_20960

set_option maxHeartbeats 2000000 in
private theorem checked20960_20968 : ∀ i, 20960 ≤ i → i < 20968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20960) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20968_20976 : ∀ i, 20968 ≤ i → i < 20976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20968) (count := 8) (by decide +kernel)

private theorem checked20960_20976 : ∀ i, 20960 ≤ i → i < 20976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20960_20968 checked20968_20976

set_option maxHeartbeats 2000000 in
private theorem checked20976_20984 : ∀ i, 20976 ≤ i → i < 20984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20976) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked20984_20992 : ∀ i, 20984 ≤ i → i < 20992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20984) (count := 8) (by decide +kernel)

private theorem checked20976_20992 : ∀ i, 20976 ≤ i → i < 20992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20976_20984 checked20984_20992

private theorem checked20960_20992 : ∀ i, 20960 ≤ i → i < 20992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20960_20976 checked20976_20992

private theorem checked20928_20992 : ∀ i, 20928 ≤ i → i < 20992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20928_20960 checked20960_20992

private theorem checked20864_20992 : ∀ i, 20864 ≤ i → i < 20992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20864_20928 checked20928_20992

private theorem checked20736_20992 : ∀ i, 20736 ≤ i → i < 20992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20736_20864 checked20864_20992

end Part20736

namespace Part20992

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked20992_21000 : ∀ i, 20992 ≤ i → i < 21000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20992) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21000_21008 : ∀ i, 21000 ≤ i → i < 21008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21000) (count := 8) (by decide +kernel)

private theorem checked20992_21008 : ∀ i, 20992 ≤ i → i < 21008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20992_21000 checked21000_21008

set_option maxHeartbeats 2000000 in
private theorem checked21008_21016 : ∀ i, 21008 ≤ i → i < 21016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21008) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21016_21024 : ∀ i, 21016 ≤ i → i < 21024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21016) (count := 8) (by decide +kernel)

private theorem checked21008_21024 : ∀ i, 21008 ≤ i → i < 21024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21008_21016 checked21016_21024

private theorem checked20992_21024 : ∀ i, 20992 ≤ i → i < 21024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20992_21008 checked21008_21024

set_option maxHeartbeats 2000000 in
private theorem checked21024_21032 : ∀ i, 21024 ≤ i → i < 21032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21024) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21032_21040 : ∀ i, 21032 ≤ i → i < 21040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21032) (count := 8) (by decide +kernel)

private theorem checked21024_21040 : ∀ i, 21024 ≤ i → i < 21040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21024_21032 checked21032_21040

set_option maxHeartbeats 2000000 in
private theorem checked21040_21048 : ∀ i, 21040 ≤ i → i < 21048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21040) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21048_21056 : ∀ i, 21048 ≤ i → i < 21056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21048) (count := 8) (by decide +kernel)

private theorem checked21040_21056 : ∀ i, 21040 ≤ i → i < 21056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21040_21048 checked21048_21056

private theorem checked21024_21056 : ∀ i, 21024 ≤ i → i < 21056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21024_21040 checked21040_21056

private theorem checked20992_21056 : ∀ i, 20992 ≤ i → i < 21056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20992_21024 checked21024_21056

set_option maxHeartbeats 2000000 in
private theorem checked21056_21064 : ∀ i, 21056 ≤ i → i < 21064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21056) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21064_21072 : ∀ i, 21064 ≤ i → i < 21072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21064) (count := 8) (by decide +kernel)

private theorem checked21056_21072 : ∀ i, 21056 ≤ i → i < 21072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21056_21064 checked21064_21072

set_option maxHeartbeats 2000000 in
private theorem checked21072_21080 : ∀ i, 21072 ≤ i → i < 21080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21072) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21080_21088 : ∀ i, 21080 ≤ i → i < 21088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21080) (count := 8) (by decide +kernel)

private theorem checked21072_21088 : ∀ i, 21072 ≤ i → i < 21088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21072_21080 checked21080_21088

private theorem checked21056_21088 : ∀ i, 21056 ≤ i → i < 21088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21056_21072 checked21072_21088

set_option maxHeartbeats 2000000 in
private theorem checked21088_21096 : ∀ i, 21088 ≤ i → i < 21096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21088) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21096_21104 : ∀ i, 21096 ≤ i → i < 21104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21096) (count := 8) (by decide +kernel)

private theorem checked21088_21104 : ∀ i, 21088 ≤ i → i < 21104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21088_21096 checked21096_21104

set_option maxHeartbeats 2000000 in
private theorem checked21104_21112 : ∀ i, 21104 ≤ i → i < 21112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21104) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21112_21120 : ∀ i, 21112 ≤ i → i < 21120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21112) (count := 8) (by decide +kernel)

private theorem checked21104_21120 : ∀ i, 21104 ≤ i → i < 21120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21104_21112 checked21112_21120

private theorem checked21088_21120 : ∀ i, 21088 ≤ i → i < 21120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21088_21104 checked21104_21120

private theorem checked21056_21120 : ∀ i, 21056 ≤ i → i < 21120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21056_21088 checked21088_21120

private theorem checked20992_21120 : ∀ i, 20992 ≤ i → i < 21120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20992_21056 checked21056_21120

set_option maxHeartbeats 2000000 in
private theorem checked21120_21128 : ∀ i, 21120 ≤ i → i < 21128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21120) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21128_21136 : ∀ i, 21128 ≤ i → i < 21136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21128) (count := 8) (by decide +kernel)

private theorem checked21120_21136 : ∀ i, 21120 ≤ i → i < 21136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21120_21128 checked21128_21136

set_option maxHeartbeats 2000000 in
private theorem checked21136_21144 : ∀ i, 21136 ≤ i → i < 21144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21136) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21144_21152 : ∀ i, 21144 ≤ i → i < 21152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21144) (count := 8) (by decide +kernel)

private theorem checked21136_21152 : ∀ i, 21136 ≤ i → i < 21152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21136_21144 checked21144_21152

private theorem checked21120_21152 : ∀ i, 21120 ≤ i → i < 21152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21120_21136 checked21136_21152

set_option maxHeartbeats 2000000 in
private theorem checked21152_21160 : ∀ i, 21152 ≤ i → i < 21160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21152) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21160_21168 : ∀ i, 21160 ≤ i → i < 21168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21160) (count := 8) (by decide +kernel)

private theorem checked21152_21168 : ∀ i, 21152 ≤ i → i < 21168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21152_21160 checked21160_21168

set_option maxHeartbeats 2000000 in
private theorem checked21168_21176 : ∀ i, 21168 ≤ i → i < 21176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21168) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21176_21184 : ∀ i, 21176 ≤ i → i < 21184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21176) (count := 8) (by decide +kernel)

private theorem checked21168_21184 : ∀ i, 21168 ≤ i → i < 21184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21168_21176 checked21176_21184

private theorem checked21152_21184 : ∀ i, 21152 ≤ i → i < 21184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21152_21168 checked21168_21184

private theorem checked21120_21184 : ∀ i, 21120 ≤ i → i < 21184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21120_21152 checked21152_21184

set_option maxHeartbeats 2000000 in
private theorem checked21184_21192 : ∀ i, 21184 ≤ i → i < 21192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21184) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21192_21200 : ∀ i, 21192 ≤ i → i < 21200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21192) (count := 8) (by decide +kernel)

private theorem checked21184_21200 : ∀ i, 21184 ≤ i → i < 21200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21184_21192 checked21192_21200

set_option maxHeartbeats 2000000 in
private theorem checked21200_21208 : ∀ i, 21200 ≤ i → i < 21208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21200) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21208_21216 : ∀ i, 21208 ≤ i → i < 21216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21208) (count := 8) (by decide +kernel)

private theorem checked21200_21216 : ∀ i, 21200 ≤ i → i < 21216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21200_21208 checked21208_21216

private theorem checked21184_21216 : ∀ i, 21184 ≤ i → i < 21216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21184_21200 checked21200_21216

set_option maxHeartbeats 2000000 in
private theorem checked21216_21224 : ∀ i, 21216 ≤ i → i < 21224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21224_21232 : ∀ i, 21224 ≤ i → i < 21232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21224) (count := 8) (by decide +kernel)

private theorem checked21216_21232 : ∀ i, 21216 ≤ i → i < 21232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21216_21224 checked21224_21232

set_option maxHeartbeats 2000000 in
private theorem checked21232_21240 : ∀ i, 21232 ≤ i → i < 21240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21240_21248 : ∀ i, 21240 ≤ i → i < 21248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21240) (count := 8) (by decide +kernel)

private theorem checked21232_21248 : ∀ i, 21232 ≤ i → i < 21248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21232_21240 checked21240_21248

private theorem checked21216_21248 : ∀ i, 21216 ≤ i → i < 21248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21216_21232 checked21232_21248

private theorem checked21184_21248 : ∀ i, 21184 ≤ i → i < 21248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21184_21216 checked21216_21248

private theorem checked21120_21248 : ∀ i, 21120 ≤ i → i < 21248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21120_21184 checked21184_21248

private theorem checked20992_21248 : ∀ i, 20992 ≤ i → i < 21248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20992_21120 checked21120_21248

end Part20992

namespace Part21248

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked21248_21256 : ∀ i, 21248 ≤ i → i < 21256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21256_21264 : ∀ i, 21256 ≤ i → i < 21264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21256) (count := 8) (by decide +kernel)

private theorem checked21248_21264 : ∀ i, 21248 ≤ i → i < 21264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21248_21256 checked21256_21264

set_option maxHeartbeats 2000000 in
private theorem checked21264_21272 : ∀ i, 21264 ≤ i → i < 21272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21272_21280 : ∀ i, 21272 ≤ i → i < 21280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21272) (count := 8) (by decide +kernel)

private theorem checked21264_21280 : ∀ i, 21264 ≤ i → i < 21280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21264_21272 checked21272_21280

private theorem checked21248_21280 : ∀ i, 21248 ≤ i → i < 21280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21248_21264 checked21264_21280

set_option maxHeartbeats 2000000 in
private theorem checked21280_21288 : ∀ i, 21280 ≤ i → i < 21288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21288_21296 : ∀ i, 21288 ≤ i → i < 21296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21288) (count := 8) (by decide +kernel)

private theorem checked21280_21296 : ∀ i, 21280 ≤ i → i < 21296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21280_21288 checked21288_21296

set_option maxHeartbeats 2000000 in
private theorem checked21296_21304 : ∀ i, 21296 ≤ i → i < 21304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21304_21312 : ∀ i, 21304 ≤ i → i < 21312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21304) (count := 8) (by decide +kernel)

private theorem checked21296_21312 : ∀ i, 21296 ≤ i → i < 21312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21296_21304 checked21304_21312

private theorem checked21280_21312 : ∀ i, 21280 ≤ i → i < 21312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21280_21296 checked21296_21312

private theorem checked21248_21312 : ∀ i, 21248 ≤ i → i < 21312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21248_21280 checked21280_21312

set_option maxHeartbeats 2000000 in
private theorem checked21312_21320 : ∀ i, 21312 ≤ i → i < 21320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21320_21328 : ∀ i, 21320 ≤ i → i < 21328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21320) (count := 8) (by decide +kernel)

private theorem checked21312_21328 : ∀ i, 21312 ≤ i → i < 21328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21312_21320 checked21320_21328

set_option maxHeartbeats 2000000 in
private theorem checked21328_21336 : ∀ i, 21328 ≤ i → i < 21336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21336_21344 : ∀ i, 21336 ≤ i → i < 21344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21336) (count := 8) (by decide +kernel)

private theorem checked21328_21344 : ∀ i, 21328 ≤ i → i < 21344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21328_21336 checked21336_21344

private theorem checked21312_21344 : ∀ i, 21312 ≤ i → i < 21344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21312_21328 checked21328_21344

set_option maxHeartbeats 2000000 in
private theorem checked21344_21352 : ∀ i, 21344 ≤ i → i < 21352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21352_21360 : ∀ i, 21352 ≤ i → i < 21360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21352) (count := 8) (by decide +kernel)

private theorem checked21344_21360 : ∀ i, 21344 ≤ i → i < 21360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21344_21352 checked21352_21360

set_option maxHeartbeats 2000000 in
private theorem checked21360_21368 : ∀ i, 21360 ≤ i → i < 21368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21368_21376 : ∀ i, 21368 ≤ i → i < 21376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21368) (count := 8) (by decide +kernel)

private theorem checked21360_21376 : ∀ i, 21360 ≤ i → i < 21376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21360_21368 checked21368_21376

private theorem checked21344_21376 : ∀ i, 21344 ≤ i → i < 21376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21344_21360 checked21360_21376

private theorem checked21312_21376 : ∀ i, 21312 ≤ i → i < 21376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21312_21344 checked21344_21376

private theorem checked21248_21376 : ∀ i, 21248 ≤ i → i < 21376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21248_21312 checked21312_21376

set_option maxHeartbeats 2000000 in
private theorem checked21376_21384 : ∀ i, 21376 ≤ i → i < 21384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21384_21392 : ∀ i, 21384 ≤ i → i < 21392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21384) (count := 8) (by decide +kernel)

private theorem checked21376_21392 : ∀ i, 21376 ≤ i → i < 21392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21376_21384 checked21384_21392

set_option maxHeartbeats 2000000 in
private theorem checked21392_21400 : ∀ i, 21392 ≤ i → i < 21400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21400_21408 : ∀ i, 21400 ≤ i → i < 21408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21400) (count := 8) (by decide +kernel)

private theorem checked21392_21408 : ∀ i, 21392 ≤ i → i < 21408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21392_21400 checked21400_21408

private theorem checked21376_21408 : ∀ i, 21376 ≤ i → i < 21408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21376_21392 checked21392_21408

set_option maxHeartbeats 2000000 in
private theorem checked21408_21416 : ∀ i, 21408 ≤ i → i < 21416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21416_21424 : ∀ i, 21416 ≤ i → i < 21424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21416) (count := 8) (by decide +kernel)

private theorem checked21408_21424 : ∀ i, 21408 ≤ i → i < 21424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21408_21416 checked21416_21424

set_option maxHeartbeats 2000000 in
private theorem checked21424_21432 : ∀ i, 21424 ≤ i → i < 21432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21432_21440 : ∀ i, 21432 ≤ i → i < 21440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21432) (count := 8) (by decide +kernel)

private theorem checked21424_21440 : ∀ i, 21424 ≤ i → i < 21440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21424_21432 checked21432_21440

private theorem checked21408_21440 : ∀ i, 21408 ≤ i → i < 21440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21408_21424 checked21424_21440

private theorem checked21376_21440 : ∀ i, 21376 ≤ i → i < 21440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21376_21408 checked21408_21440

set_option maxHeartbeats 2000000 in
private theorem checked21440_21448 : ∀ i, 21440 ≤ i → i < 21448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21448_21456 : ∀ i, 21448 ≤ i → i < 21456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21448) (count := 8) (by decide +kernel)

private theorem checked21440_21456 : ∀ i, 21440 ≤ i → i < 21456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21440_21448 checked21448_21456

set_option maxHeartbeats 2000000 in
private theorem checked21456_21464 : ∀ i, 21456 ≤ i → i < 21464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21464_21472 : ∀ i, 21464 ≤ i → i < 21472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21464) (count := 8) (by decide +kernel)

private theorem checked21456_21472 : ∀ i, 21456 ≤ i → i < 21472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21456_21464 checked21464_21472

private theorem checked21440_21472 : ∀ i, 21440 ≤ i → i < 21472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21440_21456 checked21456_21472

set_option maxHeartbeats 2000000 in
private theorem checked21472_21480 : ∀ i, 21472 ≤ i → i < 21480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21480_21488 : ∀ i, 21480 ≤ i → i < 21488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21480) (count := 8) (by decide +kernel)

private theorem checked21472_21488 : ∀ i, 21472 ≤ i → i < 21488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21472_21480 checked21480_21488

set_option maxHeartbeats 2000000 in
private theorem checked21488_21496 : ∀ i, 21488 ≤ i → i < 21496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21496_21504 : ∀ i, 21496 ≤ i → i < 21504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21496) (count := 8) (by decide +kernel)

private theorem checked21488_21504 : ∀ i, 21488 ≤ i → i < 21504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21488_21496 checked21496_21504

private theorem checked21472_21504 : ∀ i, 21472 ≤ i → i < 21504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21472_21488 checked21488_21504

private theorem checked21440_21504 : ∀ i, 21440 ≤ i → i < 21504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21440_21472 checked21472_21504

private theorem checked21376_21504 : ∀ i, 21376 ≤ i → i < 21504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21376_21440 checked21440_21504

private theorem checked21248_21504 : ∀ i, 21248 ≤ i → i < 21504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21248_21376 checked21376_21504

end Part21248

theorem checked (i : Nat) (lo : 20480 ≤ i) (hi : i < 21504) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split Part20480.checked20480_20736
  Part20736.checked20736_20992)
  (replay_split Part20992.checked20992_21248
  Part21248.checked21248_21504)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From20480
