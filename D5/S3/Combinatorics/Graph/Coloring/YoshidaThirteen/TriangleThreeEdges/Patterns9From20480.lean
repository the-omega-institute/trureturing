/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns9From20480
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 20480 through 22527. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From20480

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part20480

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked20480_20488 : ∀ i, 20480 ≤ i → i < 20488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20488_20496 : ∀ i, 20488 ≤ i → i < 20496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20488) (count := 8) rfl

private theorem checked20480_20496 : ∀ i, 20480 ≤ i → i < 20496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20480_20488 checked20488_20496

set_option maxHeartbeats 2000000 in
private theorem checked20496_20504 : ∀ i, 20496 ≤ i → i < 20504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20504_20512 : ∀ i, 20504 ≤ i → i < 20512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20504) (count := 8) rfl

private theorem checked20496_20512 : ∀ i, 20496 ≤ i → i < 20512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20496_20504 checked20504_20512

private theorem checked20480_20512 : ∀ i, 20480 ≤ i → i < 20512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20480_20496 checked20496_20512

set_option maxHeartbeats 2000000 in
private theorem checked20512_20520 : ∀ i, 20512 ≤ i → i < 20520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20520_20528 : ∀ i, 20520 ≤ i → i < 20528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20520) (count := 8) rfl

private theorem checked20512_20528 : ∀ i, 20512 ≤ i → i < 20528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20512_20520 checked20520_20528

set_option maxHeartbeats 2000000 in
private theorem checked20528_20536 : ∀ i, 20528 ≤ i → i < 20536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20536_20544 : ∀ i, 20536 ≤ i → i < 20544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20536) (count := 8) rfl

private theorem checked20528_20544 : ∀ i, 20528 ≤ i → i < 20544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20528_20536 checked20536_20544

private theorem checked20512_20544 : ∀ i, 20512 ≤ i → i < 20544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20512_20528 checked20528_20544

private theorem checked20480_20544 : ∀ i, 20480 ≤ i → i < 20544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20480_20512 checked20512_20544

set_option maxHeartbeats 2000000 in
private theorem checked20544_20552 : ∀ i, 20544 ≤ i → i < 20552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20552_20560 : ∀ i, 20552 ≤ i → i < 20560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20552) (count := 8) rfl

private theorem checked20544_20560 : ∀ i, 20544 ≤ i → i < 20560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20544_20552 checked20552_20560

set_option maxHeartbeats 2000000 in
private theorem checked20560_20568 : ∀ i, 20560 ≤ i → i < 20568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20568_20576 : ∀ i, 20568 ≤ i → i < 20576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20568) (count := 8) rfl

private theorem checked20560_20576 : ∀ i, 20560 ≤ i → i < 20576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20560_20568 checked20568_20576

private theorem checked20544_20576 : ∀ i, 20544 ≤ i → i < 20576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20544_20560 checked20560_20576

set_option maxHeartbeats 2000000 in
private theorem checked20576_20584 : ∀ i, 20576 ≤ i → i < 20584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20584_20592 : ∀ i, 20584 ≤ i → i < 20592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20584) (count := 8) rfl

private theorem checked20576_20592 : ∀ i, 20576 ≤ i → i < 20592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20576_20584 checked20584_20592

set_option maxHeartbeats 2000000 in
private theorem checked20592_20600 : ∀ i, 20592 ≤ i → i < 20600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20600_20608 : ∀ i, 20600 ≤ i → i < 20608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20600) (count := 8) rfl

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
  checkBlock_sound (start := 20608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20616_20624 : ∀ i, 20616 ≤ i → i < 20624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20616) (count := 8) rfl

private theorem checked20608_20624 : ∀ i, 20608 ≤ i → i < 20624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20608_20616 checked20616_20624

set_option maxHeartbeats 2000000 in
private theorem checked20624_20632 : ∀ i, 20624 ≤ i → i < 20632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20632_20640 : ∀ i, 20632 ≤ i → i < 20640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20632) (count := 8) rfl

private theorem checked20624_20640 : ∀ i, 20624 ≤ i → i < 20640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20624_20632 checked20632_20640

private theorem checked20608_20640 : ∀ i, 20608 ≤ i → i < 20640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20608_20624 checked20624_20640

set_option maxHeartbeats 2000000 in
private theorem checked20640_20648 : ∀ i, 20640 ≤ i → i < 20648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20648_20656 : ∀ i, 20648 ≤ i → i < 20656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20648) (count := 8) rfl

private theorem checked20640_20656 : ∀ i, 20640 ≤ i → i < 20656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20640_20648 checked20648_20656

set_option maxHeartbeats 2000000 in
private theorem checked20656_20664 : ∀ i, 20656 ≤ i → i < 20664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20664_20672 : ∀ i, 20664 ≤ i → i < 20672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20664) (count := 8) rfl

private theorem checked20656_20672 : ∀ i, 20656 ≤ i → i < 20672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20656_20664 checked20664_20672

private theorem checked20640_20672 : ∀ i, 20640 ≤ i → i < 20672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20640_20656 checked20656_20672

private theorem checked20608_20672 : ∀ i, 20608 ≤ i → i < 20672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20608_20640 checked20640_20672

set_option maxHeartbeats 2000000 in
private theorem checked20672_20680 : ∀ i, 20672 ≤ i → i < 20680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20680_20688 : ∀ i, 20680 ≤ i → i < 20688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20680) (count := 8) rfl

private theorem checked20672_20688 : ∀ i, 20672 ≤ i → i < 20688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20672_20680 checked20680_20688

set_option maxHeartbeats 2000000 in
private theorem checked20688_20696 : ∀ i, 20688 ≤ i → i < 20696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20696_20704 : ∀ i, 20696 ≤ i → i < 20704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20696) (count := 8) rfl

private theorem checked20688_20704 : ∀ i, 20688 ≤ i → i < 20704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20688_20696 checked20696_20704

private theorem checked20672_20704 : ∀ i, 20672 ≤ i → i < 20704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20672_20688 checked20688_20704

set_option maxHeartbeats 2000000 in
private theorem checked20704_20712 : ∀ i, 20704 ≤ i → i < 20712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20712_20720 : ∀ i, 20712 ≤ i → i < 20720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20712) (count := 8) rfl

private theorem checked20704_20720 : ∀ i, 20704 ≤ i → i < 20720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20704_20712 checked20712_20720

set_option maxHeartbeats 2000000 in
private theorem checked20720_20728 : ∀ i, 20720 ≤ i → i < 20728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20728_20736 : ∀ i, 20728 ≤ i → i < 20736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20728) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked20736_20744 : ∀ i, 20736 ≤ i → i < 20744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20744_20752 : ∀ i, 20744 ≤ i → i < 20752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20744) (count := 8) rfl

private theorem checked20736_20752 : ∀ i, 20736 ≤ i → i < 20752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20736_20744 checked20744_20752

set_option maxHeartbeats 2000000 in
private theorem checked20752_20760 : ∀ i, 20752 ≤ i → i < 20760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20760_20768 : ∀ i, 20760 ≤ i → i < 20768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20760) (count := 8) rfl

private theorem checked20752_20768 : ∀ i, 20752 ≤ i → i < 20768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20752_20760 checked20760_20768

private theorem checked20736_20768 : ∀ i, 20736 ≤ i → i < 20768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20736_20752 checked20752_20768

set_option maxHeartbeats 2000000 in
private theorem checked20768_20776 : ∀ i, 20768 ≤ i → i < 20776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20776_20784 : ∀ i, 20776 ≤ i → i < 20784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20776) (count := 8) rfl

private theorem checked20768_20784 : ∀ i, 20768 ≤ i → i < 20784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20768_20776 checked20776_20784

set_option maxHeartbeats 2000000 in
private theorem checked20784_20792 : ∀ i, 20784 ≤ i → i < 20792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20792_20800 : ∀ i, 20792 ≤ i → i < 20800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20792) (count := 8) rfl

private theorem checked20784_20800 : ∀ i, 20784 ≤ i → i < 20800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20784_20792 checked20792_20800

private theorem checked20768_20800 : ∀ i, 20768 ≤ i → i < 20800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20768_20784 checked20784_20800

private theorem checked20736_20800 : ∀ i, 20736 ≤ i → i < 20800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20736_20768 checked20768_20800

set_option maxHeartbeats 2000000 in
private theorem checked20800_20808 : ∀ i, 20800 ≤ i → i < 20808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20808_20816 : ∀ i, 20808 ≤ i → i < 20816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20808) (count := 8) rfl

private theorem checked20800_20816 : ∀ i, 20800 ≤ i → i < 20816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20800_20808 checked20808_20816

set_option maxHeartbeats 2000000 in
private theorem checked20816_20824 : ∀ i, 20816 ≤ i → i < 20824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20824_20832 : ∀ i, 20824 ≤ i → i < 20832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20824) (count := 8) rfl

private theorem checked20816_20832 : ∀ i, 20816 ≤ i → i < 20832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20816_20824 checked20824_20832

private theorem checked20800_20832 : ∀ i, 20800 ≤ i → i < 20832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20800_20816 checked20816_20832

set_option maxHeartbeats 2000000 in
private theorem checked20832_20840 : ∀ i, 20832 ≤ i → i < 20840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20840_20848 : ∀ i, 20840 ≤ i → i < 20848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20840) (count := 8) rfl

private theorem checked20832_20848 : ∀ i, 20832 ≤ i → i < 20848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20832_20840 checked20840_20848

set_option maxHeartbeats 2000000 in
private theorem checked20848_20856 : ∀ i, 20848 ≤ i → i < 20856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20856_20864 : ∀ i, 20856 ≤ i → i < 20864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20856) (count := 8) rfl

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
  checkBlock_sound (start := 20864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20872_20880 : ∀ i, 20872 ≤ i → i < 20880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20872) (count := 8) rfl

private theorem checked20864_20880 : ∀ i, 20864 ≤ i → i < 20880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20864_20872 checked20872_20880

set_option maxHeartbeats 2000000 in
private theorem checked20880_20888 : ∀ i, 20880 ≤ i → i < 20888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20888_20896 : ∀ i, 20888 ≤ i → i < 20896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20888) (count := 8) rfl

private theorem checked20880_20896 : ∀ i, 20880 ≤ i → i < 20896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20880_20888 checked20888_20896

private theorem checked20864_20896 : ∀ i, 20864 ≤ i → i < 20896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20864_20880 checked20880_20896

set_option maxHeartbeats 2000000 in
private theorem checked20896_20904 : ∀ i, 20896 ≤ i → i < 20904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20904_20912 : ∀ i, 20904 ≤ i → i < 20912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20904) (count := 8) rfl

private theorem checked20896_20912 : ∀ i, 20896 ≤ i → i < 20912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20896_20904 checked20904_20912

set_option maxHeartbeats 2000000 in
private theorem checked20912_20920 : ∀ i, 20912 ≤ i → i < 20920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20920_20928 : ∀ i, 20920 ≤ i → i < 20928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20920) (count := 8) rfl

private theorem checked20912_20928 : ∀ i, 20912 ≤ i → i < 20928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20912_20920 checked20920_20928

private theorem checked20896_20928 : ∀ i, 20896 ≤ i → i < 20928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20896_20912 checked20912_20928

private theorem checked20864_20928 : ∀ i, 20864 ≤ i → i < 20928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20864_20896 checked20896_20928

set_option maxHeartbeats 2000000 in
private theorem checked20928_20936 : ∀ i, 20928 ≤ i → i < 20936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20936_20944 : ∀ i, 20936 ≤ i → i < 20944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20936) (count := 8) rfl

private theorem checked20928_20944 : ∀ i, 20928 ≤ i → i < 20944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20928_20936 checked20936_20944

set_option maxHeartbeats 2000000 in
private theorem checked20944_20952 : ∀ i, 20944 ≤ i → i < 20952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20952_20960 : ∀ i, 20952 ≤ i → i < 20960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20952) (count := 8) rfl

private theorem checked20944_20960 : ∀ i, 20944 ≤ i → i < 20960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20944_20952 checked20952_20960

private theorem checked20928_20960 : ∀ i, 20928 ≤ i → i < 20960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20928_20944 checked20944_20960

set_option maxHeartbeats 2000000 in
private theorem checked20960_20968 : ∀ i, 20960 ≤ i → i < 20968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20968_20976 : ∀ i, 20968 ≤ i → i < 20976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20968) (count := 8) rfl

private theorem checked20960_20976 : ∀ i, 20960 ≤ i → i < 20976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20960_20968 checked20968_20976

set_option maxHeartbeats 2000000 in
private theorem checked20976_20984 : ∀ i, 20976 ≤ i → i < 20984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked20984_20992 : ∀ i, 20984 ≤ i → i < 20992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20984) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked20992_21000 : ∀ i, 20992 ≤ i → i < 21000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 20992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21000_21008 : ∀ i, 21000 ≤ i → i < 21008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21000) (count := 8) rfl

private theorem checked20992_21008 : ∀ i, 20992 ≤ i → i < 21008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20992_21000 checked21000_21008

set_option maxHeartbeats 2000000 in
private theorem checked21008_21016 : ∀ i, 21008 ≤ i → i < 21016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21016_21024 : ∀ i, 21016 ≤ i → i < 21024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21016) (count := 8) rfl

private theorem checked21008_21024 : ∀ i, 21008 ≤ i → i < 21024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21008_21016 checked21016_21024

private theorem checked20992_21024 : ∀ i, 20992 ≤ i → i < 21024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20992_21008 checked21008_21024

set_option maxHeartbeats 2000000 in
private theorem checked21024_21032 : ∀ i, 21024 ≤ i → i < 21032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21032_21040 : ∀ i, 21032 ≤ i → i < 21040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21032) (count := 8) rfl

private theorem checked21024_21040 : ∀ i, 21024 ≤ i → i < 21040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21024_21032 checked21032_21040

set_option maxHeartbeats 2000000 in
private theorem checked21040_21048 : ∀ i, 21040 ≤ i → i < 21048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21048_21056 : ∀ i, 21048 ≤ i → i < 21056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21048) (count := 8) rfl

private theorem checked21040_21056 : ∀ i, 21040 ≤ i → i < 21056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21040_21048 checked21048_21056

private theorem checked21024_21056 : ∀ i, 21024 ≤ i → i < 21056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21024_21040 checked21040_21056

private theorem checked20992_21056 : ∀ i, 20992 ≤ i → i < 21056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked20992_21024 checked21024_21056

set_option maxHeartbeats 2000000 in
private theorem checked21056_21064 : ∀ i, 21056 ≤ i → i < 21064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21064_21072 : ∀ i, 21064 ≤ i → i < 21072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21064) (count := 8) rfl

private theorem checked21056_21072 : ∀ i, 21056 ≤ i → i < 21072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21056_21064 checked21064_21072

set_option maxHeartbeats 2000000 in
private theorem checked21072_21080 : ∀ i, 21072 ≤ i → i < 21080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21080_21088 : ∀ i, 21080 ≤ i → i < 21088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21080) (count := 8) rfl

private theorem checked21072_21088 : ∀ i, 21072 ≤ i → i < 21088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21072_21080 checked21080_21088

private theorem checked21056_21088 : ∀ i, 21056 ≤ i → i < 21088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21056_21072 checked21072_21088

set_option maxHeartbeats 2000000 in
private theorem checked21088_21096 : ∀ i, 21088 ≤ i → i < 21096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21096_21104 : ∀ i, 21096 ≤ i → i < 21104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21096) (count := 8) rfl

private theorem checked21088_21104 : ∀ i, 21088 ≤ i → i < 21104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21088_21096 checked21096_21104

set_option maxHeartbeats 2000000 in
private theorem checked21104_21112 : ∀ i, 21104 ≤ i → i < 21112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21112_21120 : ∀ i, 21112 ≤ i → i < 21120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21112) (count := 8) rfl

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
  checkBlock_sound (start := 21120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21128_21136 : ∀ i, 21128 ≤ i → i < 21136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21128) (count := 8) rfl

private theorem checked21120_21136 : ∀ i, 21120 ≤ i → i < 21136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21120_21128 checked21128_21136

set_option maxHeartbeats 2000000 in
private theorem checked21136_21144 : ∀ i, 21136 ≤ i → i < 21144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21144_21152 : ∀ i, 21144 ≤ i → i < 21152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21144) (count := 8) rfl

private theorem checked21136_21152 : ∀ i, 21136 ≤ i → i < 21152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21136_21144 checked21144_21152

private theorem checked21120_21152 : ∀ i, 21120 ≤ i → i < 21152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21120_21136 checked21136_21152

set_option maxHeartbeats 2000000 in
private theorem checked21152_21160 : ∀ i, 21152 ≤ i → i < 21160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21160_21168 : ∀ i, 21160 ≤ i → i < 21168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21160) (count := 8) rfl

private theorem checked21152_21168 : ∀ i, 21152 ≤ i → i < 21168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21152_21160 checked21160_21168

set_option maxHeartbeats 2000000 in
private theorem checked21168_21176 : ∀ i, 21168 ≤ i → i < 21176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21176_21184 : ∀ i, 21176 ≤ i → i < 21184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21176) (count := 8) rfl

private theorem checked21168_21184 : ∀ i, 21168 ≤ i → i < 21184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21168_21176 checked21176_21184

private theorem checked21152_21184 : ∀ i, 21152 ≤ i → i < 21184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21152_21168 checked21168_21184

private theorem checked21120_21184 : ∀ i, 21120 ≤ i → i < 21184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21120_21152 checked21152_21184

set_option maxHeartbeats 2000000 in
private theorem checked21184_21192 : ∀ i, 21184 ≤ i → i < 21192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21192_21200 : ∀ i, 21192 ≤ i → i < 21200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21192) (count := 8) rfl

private theorem checked21184_21200 : ∀ i, 21184 ≤ i → i < 21200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21184_21192 checked21192_21200

set_option maxHeartbeats 2000000 in
private theorem checked21200_21208 : ∀ i, 21200 ≤ i → i < 21208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21208_21216 : ∀ i, 21208 ≤ i → i < 21216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21208) (count := 8) rfl

private theorem checked21200_21216 : ∀ i, 21200 ≤ i → i < 21216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21200_21208 checked21208_21216

private theorem checked21184_21216 : ∀ i, 21184 ≤ i → i < 21216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21184_21200 checked21200_21216

set_option maxHeartbeats 2000000 in
private theorem checked21216_21224 : ∀ i, 21216 ≤ i → i < 21224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21224_21232 : ∀ i, 21224 ≤ i → i < 21232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21224) (count := 8) rfl

private theorem checked21216_21232 : ∀ i, 21216 ≤ i → i < 21232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21216_21224 checked21224_21232

set_option maxHeartbeats 2000000 in
private theorem checked21232_21240 : ∀ i, 21232 ≤ i → i < 21240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21240_21248 : ∀ i, 21240 ≤ i → i < 21248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21240) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked21248_21256 : ∀ i, 21248 ≤ i → i < 21256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21256_21264 : ∀ i, 21256 ≤ i → i < 21264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21256) (count := 8) rfl

private theorem checked21248_21264 : ∀ i, 21248 ≤ i → i < 21264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21248_21256 checked21256_21264

set_option maxHeartbeats 2000000 in
private theorem checked21264_21272 : ∀ i, 21264 ≤ i → i < 21272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21272_21280 : ∀ i, 21272 ≤ i → i < 21280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21272) (count := 8) rfl

private theorem checked21264_21280 : ∀ i, 21264 ≤ i → i < 21280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21264_21272 checked21272_21280

private theorem checked21248_21280 : ∀ i, 21248 ≤ i → i < 21280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21248_21264 checked21264_21280

set_option maxHeartbeats 2000000 in
private theorem checked21280_21288 : ∀ i, 21280 ≤ i → i < 21288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21288_21296 : ∀ i, 21288 ≤ i → i < 21296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21288) (count := 8) rfl

private theorem checked21280_21296 : ∀ i, 21280 ≤ i → i < 21296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21280_21288 checked21288_21296

set_option maxHeartbeats 2000000 in
private theorem checked21296_21304 : ∀ i, 21296 ≤ i → i < 21304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21304_21312 : ∀ i, 21304 ≤ i → i < 21312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21304) (count := 8) rfl

private theorem checked21296_21312 : ∀ i, 21296 ≤ i → i < 21312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21296_21304 checked21304_21312

private theorem checked21280_21312 : ∀ i, 21280 ≤ i → i < 21312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21280_21296 checked21296_21312

private theorem checked21248_21312 : ∀ i, 21248 ≤ i → i < 21312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21248_21280 checked21280_21312

set_option maxHeartbeats 2000000 in
private theorem checked21312_21320 : ∀ i, 21312 ≤ i → i < 21320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21320_21328 : ∀ i, 21320 ≤ i → i < 21328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21320) (count := 8) rfl

private theorem checked21312_21328 : ∀ i, 21312 ≤ i → i < 21328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21312_21320 checked21320_21328

set_option maxHeartbeats 2000000 in
private theorem checked21328_21336 : ∀ i, 21328 ≤ i → i < 21336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21336_21344 : ∀ i, 21336 ≤ i → i < 21344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21336) (count := 8) rfl

private theorem checked21328_21344 : ∀ i, 21328 ≤ i → i < 21344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21328_21336 checked21336_21344

private theorem checked21312_21344 : ∀ i, 21312 ≤ i → i < 21344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21312_21328 checked21328_21344

set_option maxHeartbeats 2000000 in
private theorem checked21344_21352 : ∀ i, 21344 ≤ i → i < 21352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21352_21360 : ∀ i, 21352 ≤ i → i < 21360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21352) (count := 8) rfl

private theorem checked21344_21360 : ∀ i, 21344 ≤ i → i < 21360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21344_21352 checked21352_21360

set_option maxHeartbeats 2000000 in
private theorem checked21360_21368 : ∀ i, 21360 ≤ i → i < 21368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21368_21376 : ∀ i, 21368 ≤ i → i < 21376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21368) (count := 8) rfl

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
  checkBlock_sound (start := 21376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21384_21392 : ∀ i, 21384 ≤ i → i < 21392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21384) (count := 8) rfl

private theorem checked21376_21392 : ∀ i, 21376 ≤ i → i < 21392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21376_21384 checked21384_21392

set_option maxHeartbeats 2000000 in
private theorem checked21392_21400 : ∀ i, 21392 ≤ i → i < 21400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21400_21408 : ∀ i, 21400 ≤ i → i < 21408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21400) (count := 8) rfl

private theorem checked21392_21408 : ∀ i, 21392 ≤ i → i < 21408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21392_21400 checked21400_21408

private theorem checked21376_21408 : ∀ i, 21376 ≤ i → i < 21408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21376_21392 checked21392_21408

set_option maxHeartbeats 2000000 in
private theorem checked21408_21416 : ∀ i, 21408 ≤ i → i < 21416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21416_21424 : ∀ i, 21416 ≤ i → i < 21424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21416) (count := 8) rfl

private theorem checked21408_21424 : ∀ i, 21408 ≤ i → i < 21424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21408_21416 checked21416_21424

set_option maxHeartbeats 2000000 in
private theorem checked21424_21432 : ∀ i, 21424 ≤ i → i < 21432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21432_21440 : ∀ i, 21432 ≤ i → i < 21440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21432) (count := 8) rfl

private theorem checked21424_21440 : ∀ i, 21424 ≤ i → i < 21440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21424_21432 checked21432_21440

private theorem checked21408_21440 : ∀ i, 21408 ≤ i → i < 21440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21408_21424 checked21424_21440

private theorem checked21376_21440 : ∀ i, 21376 ≤ i → i < 21440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21376_21408 checked21408_21440

set_option maxHeartbeats 2000000 in
private theorem checked21440_21448 : ∀ i, 21440 ≤ i → i < 21448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21448_21456 : ∀ i, 21448 ≤ i → i < 21456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21448) (count := 8) rfl

private theorem checked21440_21456 : ∀ i, 21440 ≤ i → i < 21456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21440_21448 checked21448_21456

set_option maxHeartbeats 2000000 in
private theorem checked21456_21464 : ∀ i, 21456 ≤ i → i < 21464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21464_21472 : ∀ i, 21464 ≤ i → i < 21472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21464) (count := 8) rfl

private theorem checked21456_21472 : ∀ i, 21456 ≤ i → i < 21472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21456_21464 checked21464_21472

private theorem checked21440_21472 : ∀ i, 21440 ≤ i → i < 21472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21440_21456 checked21456_21472

set_option maxHeartbeats 2000000 in
private theorem checked21472_21480 : ∀ i, 21472 ≤ i → i < 21480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21480_21488 : ∀ i, 21480 ≤ i → i < 21488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21480) (count := 8) rfl

private theorem checked21472_21488 : ∀ i, 21472 ≤ i → i < 21488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21472_21480 checked21480_21488

set_option maxHeartbeats 2000000 in
private theorem checked21488_21496 : ∀ i, 21488 ≤ i → i < 21496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21496_21504 : ∀ i, 21496 ≤ i → i < 21504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21496) (count := 8) rfl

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

namespace Part21504

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked21504_21512 : ∀ i, 21504 ≤ i → i < 21512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21512_21520 : ∀ i, 21512 ≤ i → i < 21520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21512) (count := 8) rfl

private theorem checked21504_21520 : ∀ i, 21504 ≤ i → i < 21520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21504_21512 checked21512_21520

set_option maxHeartbeats 2000000 in
private theorem checked21520_21528 : ∀ i, 21520 ≤ i → i < 21528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21528_21536 : ∀ i, 21528 ≤ i → i < 21536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21528) (count := 8) rfl

private theorem checked21520_21536 : ∀ i, 21520 ≤ i → i < 21536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21520_21528 checked21528_21536

private theorem checked21504_21536 : ∀ i, 21504 ≤ i → i < 21536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21504_21520 checked21520_21536

set_option maxHeartbeats 2000000 in
private theorem checked21536_21544 : ∀ i, 21536 ≤ i → i < 21544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21544_21552 : ∀ i, 21544 ≤ i → i < 21552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21544) (count := 8) rfl

private theorem checked21536_21552 : ∀ i, 21536 ≤ i → i < 21552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21536_21544 checked21544_21552

set_option maxHeartbeats 2000000 in
private theorem checked21552_21560 : ∀ i, 21552 ≤ i → i < 21560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21560_21568 : ∀ i, 21560 ≤ i → i < 21568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21560) (count := 8) rfl

private theorem checked21552_21568 : ∀ i, 21552 ≤ i → i < 21568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21552_21560 checked21560_21568

private theorem checked21536_21568 : ∀ i, 21536 ≤ i → i < 21568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21536_21552 checked21552_21568

private theorem checked21504_21568 : ∀ i, 21504 ≤ i → i < 21568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21504_21536 checked21536_21568

set_option maxHeartbeats 2000000 in
private theorem checked21568_21576 : ∀ i, 21568 ≤ i → i < 21576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21576_21584 : ∀ i, 21576 ≤ i → i < 21584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21576) (count := 8) rfl

private theorem checked21568_21584 : ∀ i, 21568 ≤ i → i < 21584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21568_21576 checked21576_21584

set_option maxHeartbeats 2000000 in
private theorem checked21584_21592 : ∀ i, 21584 ≤ i → i < 21592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21592_21600 : ∀ i, 21592 ≤ i → i < 21600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21592) (count := 8) rfl

private theorem checked21584_21600 : ∀ i, 21584 ≤ i → i < 21600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21584_21592 checked21592_21600

private theorem checked21568_21600 : ∀ i, 21568 ≤ i → i < 21600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21568_21584 checked21584_21600

set_option maxHeartbeats 2000000 in
private theorem checked21600_21608 : ∀ i, 21600 ≤ i → i < 21608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21608_21616 : ∀ i, 21608 ≤ i → i < 21616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21608) (count := 8) rfl

private theorem checked21600_21616 : ∀ i, 21600 ≤ i → i < 21616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21600_21608 checked21608_21616

set_option maxHeartbeats 2000000 in
private theorem checked21616_21624 : ∀ i, 21616 ≤ i → i < 21624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21624_21632 : ∀ i, 21624 ≤ i → i < 21632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21624) (count := 8) rfl

private theorem checked21616_21632 : ∀ i, 21616 ≤ i → i < 21632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21616_21624 checked21624_21632

private theorem checked21600_21632 : ∀ i, 21600 ≤ i → i < 21632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21600_21616 checked21616_21632

private theorem checked21568_21632 : ∀ i, 21568 ≤ i → i < 21632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21568_21600 checked21600_21632

private theorem checked21504_21632 : ∀ i, 21504 ≤ i → i < 21632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21504_21568 checked21568_21632

set_option maxHeartbeats 2000000 in
private theorem checked21632_21640 : ∀ i, 21632 ≤ i → i < 21640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21640_21648 : ∀ i, 21640 ≤ i → i < 21648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21640) (count := 8) rfl

private theorem checked21632_21648 : ∀ i, 21632 ≤ i → i < 21648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21632_21640 checked21640_21648

set_option maxHeartbeats 2000000 in
private theorem checked21648_21656 : ∀ i, 21648 ≤ i → i < 21656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21656_21664 : ∀ i, 21656 ≤ i → i < 21664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21656) (count := 8) rfl

private theorem checked21648_21664 : ∀ i, 21648 ≤ i → i < 21664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21648_21656 checked21656_21664

private theorem checked21632_21664 : ∀ i, 21632 ≤ i → i < 21664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21632_21648 checked21648_21664

set_option maxHeartbeats 2000000 in
private theorem checked21664_21672 : ∀ i, 21664 ≤ i → i < 21672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21672_21680 : ∀ i, 21672 ≤ i → i < 21680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21672) (count := 8) rfl

private theorem checked21664_21680 : ∀ i, 21664 ≤ i → i < 21680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21664_21672 checked21672_21680

set_option maxHeartbeats 2000000 in
private theorem checked21680_21688 : ∀ i, 21680 ≤ i → i < 21688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21688_21696 : ∀ i, 21688 ≤ i → i < 21696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21688) (count := 8) rfl

private theorem checked21680_21696 : ∀ i, 21680 ≤ i → i < 21696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21680_21688 checked21688_21696

private theorem checked21664_21696 : ∀ i, 21664 ≤ i → i < 21696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21664_21680 checked21680_21696

private theorem checked21632_21696 : ∀ i, 21632 ≤ i → i < 21696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21632_21664 checked21664_21696

set_option maxHeartbeats 2000000 in
private theorem checked21696_21704 : ∀ i, 21696 ≤ i → i < 21704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21704_21712 : ∀ i, 21704 ≤ i → i < 21712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21704) (count := 8) rfl

private theorem checked21696_21712 : ∀ i, 21696 ≤ i → i < 21712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21696_21704 checked21704_21712

set_option maxHeartbeats 2000000 in
private theorem checked21712_21720 : ∀ i, 21712 ≤ i → i < 21720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21720_21728 : ∀ i, 21720 ≤ i → i < 21728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21720) (count := 8) rfl

private theorem checked21712_21728 : ∀ i, 21712 ≤ i → i < 21728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21712_21720 checked21720_21728

private theorem checked21696_21728 : ∀ i, 21696 ≤ i → i < 21728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21696_21712 checked21712_21728

set_option maxHeartbeats 2000000 in
private theorem checked21728_21736 : ∀ i, 21728 ≤ i → i < 21736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21736_21744 : ∀ i, 21736 ≤ i → i < 21744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21736) (count := 8) rfl

private theorem checked21728_21744 : ∀ i, 21728 ≤ i → i < 21744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21728_21736 checked21736_21744

set_option maxHeartbeats 2000000 in
private theorem checked21744_21752 : ∀ i, 21744 ≤ i → i < 21752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21752_21760 : ∀ i, 21752 ≤ i → i < 21760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21752) (count := 8) rfl

private theorem checked21744_21760 : ∀ i, 21744 ≤ i → i < 21760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21744_21752 checked21752_21760

private theorem checked21728_21760 : ∀ i, 21728 ≤ i → i < 21760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21728_21744 checked21744_21760

private theorem checked21696_21760 : ∀ i, 21696 ≤ i → i < 21760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21696_21728 checked21728_21760

private theorem checked21632_21760 : ∀ i, 21632 ≤ i → i < 21760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21632_21696 checked21696_21760

private theorem checked21504_21760 : ∀ i, 21504 ≤ i → i < 21760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21504_21632 checked21632_21760

end Part21504

namespace Part21760

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked21760_21768 : ∀ i, 21760 ≤ i → i < 21768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21768_21776 : ∀ i, 21768 ≤ i → i < 21776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21768) (count := 8) rfl

private theorem checked21760_21776 : ∀ i, 21760 ≤ i → i < 21776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21760_21768 checked21768_21776

set_option maxHeartbeats 2000000 in
private theorem checked21776_21784 : ∀ i, 21776 ≤ i → i < 21784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21784_21792 : ∀ i, 21784 ≤ i → i < 21792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21784) (count := 8) rfl

private theorem checked21776_21792 : ∀ i, 21776 ≤ i → i < 21792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21776_21784 checked21784_21792

private theorem checked21760_21792 : ∀ i, 21760 ≤ i → i < 21792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21760_21776 checked21776_21792

set_option maxHeartbeats 2000000 in
private theorem checked21792_21800 : ∀ i, 21792 ≤ i → i < 21800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21800_21808 : ∀ i, 21800 ≤ i → i < 21808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21800) (count := 8) rfl

private theorem checked21792_21808 : ∀ i, 21792 ≤ i → i < 21808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21792_21800 checked21800_21808

set_option maxHeartbeats 2000000 in
private theorem checked21808_21816 : ∀ i, 21808 ≤ i → i < 21816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21816_21824 : ∀ i, 21816 ≤ i → i < 21824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21816) (count := 8) rfl

private theorem checked21808_21824 : ∀ i, 21808 ≤ i → i < 21824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21808_21816 checked21816_21824

private theorem checked21792_21824 : ∀ i, 21792 ≤ i → i < 21824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21792_21808 checked21808_21824

private theorem checked21760_21824 : ∀ i, 21760 ≤ i → i < 21824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21760_21792 checked21792_21824

set_option maxHeartbeats 2000000 in
private theorem checked21824_21832 : ∀ i, 21824 ≤ i → i < 21832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21832_21840 : ∀ i, 21832 ≤ i → i < 21840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21832) (count := 8) rfl

private theorem checked21824_21840 : ∀ i, 21824 ≤ i → i < 21840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21824_21832 checked21832_21840

set_option maxHeartbeats 2000000 in
private theorem checked21840_21848 : ∀ i, 21840 ≤ i → i < 21848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21848_21856 : ∀ i, 21848 ≤ i → i < 21856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21848) (count := 8) rfl

private theorem checked21840_21856 : ∀ i, 21840 ≤ i → i < 21856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21840_21848 checked21848_21856

private theorem checked21824_21856 : ∀ i, 21824 ≤ i → i < 21856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21824_21840 checked21840_21856

set_option maxHeartbeats 2000000 in
private theorem checked21856_21864 : ∀ i, 21856 ≤ i → i < 21864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21864_21872 : ∀ i, 21864 ≤ i → i < 21872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21864) (count := 8) rfl

private theorem checked21856_21872 : ∀ i, 21856 ≤ i → i < 21872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21856_21864 checked21864_21872

set_option maxHeartbeats 2000000 in
private theorem checked21872_21880 : ∀ i, 21872 ≤ i → i < 21880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21880_21888 : ∀ i, 21880 ≤ i → i < 21888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21880) (count := 8) rfl

private theorem checked21872_21888 : ∀ i, 21872 ≤ i → i < 21888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21872_21880 checked21880_21888

private theorem checked21856_21888 : ∀ i, 21856 ≤ i → i < 21888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21856_21872 checked21872_21888

private theorem checked21824_21888 : ∀ i, 21824 ≤ i → i < 21888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21824_21856 checked21856_21888

private theorem checked21760_21888 : ∀ i, 21760 ≤ i → i < 21888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21760_21824 checked21824_21888

set_option maxHeartbeats 2000000 in
private theorem checked21888_21896 : ∀ i, 21888 ≤ i → i < 21896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21896_21904 : ∀ i, 21896 ≤ i → i < 21904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21896) (count := 8) rfl

private theorem checked21888_21904 : ∀ i, 21888 ≤ i → i < 21904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21888_21896 checked21896_21904

set_option maxHeartbeats 2000000 in
private theorem checked21904_21912 : ∀ i, 21904 ≤ i → i < 21912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21912_21920 : ∀ i, 21912 ≤ i → i < 21920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21912) (count := 8) rfl

private theorem checked21904_21920 : ∀ i, 21904 ≤ i → i < 21920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21904_21912 checked21912_21920

private theorem checked21888_21920 : ∀ i, 21888 ≤ i → i < 21920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21888_21904 checked21904_21920

set_option maxHeartbeats 2000000 in
private theorem checked21920_21928 : ∀ i, 21920 ≤ i → i < 21928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21928_21936 : ∀ i, 21928 ≤ i → i < 21936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21928) (count := 8) rfl

private theorem checked21920_21936 : ∀ i, 21920 ≤ i → i < 21936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21920_21928 checked21928_21936

set_option maxHeartbeats 2000000 in
private theorem checked21936_21944 : ∀ i, 21936 ≤ i → i < 21944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21944_21952 : ∀ i, 21944 ≤ i → i < 21952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21944) (count := 8) rfl

private theorem checked21936_21952 : ∀ i, 21936 ≤ i → i < 21952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21936_21944 checked21944_21952

private theorem checked21920_21952 : ∀ i, 21920 ≤ i → i < 21952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21920_21936 checked21936_21952

private theorem checked21888_21952 : ∀ i, 21888 ≤ i → i < 21952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21888_21920 checked21920_21952

set_option maxHeartbeats 2000000 in
private theorem checked21952_21960 : ∀ i, 21952 ≤ i → i < 21960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21960_21968 : ∀ i, 21960 ≤ i → i < 21968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21960) (count := 8) rfl

private theorem checked21952_21968 : ∀ i, 21952 ≤ i → i < 21968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21952_21960 checked21960_21968

set_option maxHeartbeats 2000000 in
private theorem checked21968_21976 : ∀ i, 21968 ≤ i → i < 21976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21976_21984 : ∀ i, 21976 ≤ i → i < 21984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21976) (count := 8) rfl

private theorem checked21968_21984 : ∀ i, 21968 ≤ i → i < 21984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21968_21976 checked21976_21984

private theorem checked21952_21984 : ∀ i, 21952 ≤ i → i < 21984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21952_21968 checked21968_21984

set_option maxHeartbeats 2000000 in
private theorem checked21984_21992 : ∀ i, 21984 ≤ i → i < 21992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked21992_22000 : ∀ i, 21992 ≤ i → i < 22000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21992) (count := 8) rfl

private theorem checked21984_22000 : ∀ i, 21984 ≤ i → i < 22000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21984_21992 checked21992_22000

set_option maxHeartbeats 2000000 in
private theorem checked22000_22008 : ∀ i, 22000 ≤ i → i < 22008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22008_22016 : ∀ i, 22008 ≤ i → i < 22016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22008) (count := 8) rfl

private theorem checked22000_22016 : ∀ i, 22000 ≤ i → i < 22016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22000_22008 checked22008_22016

private theorem checked21984_22016 : ∀ i, 21984 ≤ i → i < 22016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21984_22000 checked22000_22016

private theorem checked21952_22016 : ∀ i, 21952 ≤ i → i < 22016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21952_21984 checked21984_22016

private theorem checked21888_22016 : ∀ i, 21888 ≤ i → i < 22016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21888_21952 checked21952_22016

private theorem checked21760_22016 : ∀ i, 21760 ≤ i → i < 22016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21760_21888 checked21888_22016

end Part21760

namespace Part22016

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked22016_22024 : ∀ i, 22016 ≤ i → i < 22024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22024_22032 : ∀ i, 22024 ≤ i → i < 22032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22024) (count := 8) rfl

private theorem checked22016_22032 : ∀ i, 22016 ≤ i → i < 22032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22016_22024 checked22024_22032

set_option maxHeartbeats 2000000 in
private theorem checked22032_22040 : ∀ i, 22032 ≤ i → i < 22040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22040_22048 : ∀ i, 22040 ≤ i → i < 22048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22040) (count := 8) rfl

private theorem checked22032_22048 : ∀ i, 22032 ≤ i → i < 22048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22032_22040 checked22040_22048

private theorem checked22016_22048 : ∀ i, 22016 ≤ i → i < 22048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22016_22032 checked22032_22048

set_option maxHeartbeats 2000000 in
private theorem checked22048_22056 : ∀ i, 22048 ≤ i → i < 22056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22056_22064 : ∀ i, 22056 ≤ i → i < 22064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22056) (count := 8) rfl

private theorem checked22048_22064 : ∀ i, 22048 ≤ i → i < 22064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22048_22056 checked22056_22064

set_option maxHeartbeats 2000000 in
private theorem checked22064_22072 : ∀ i, 22064 ≤ i → i < 22072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22072_22080 : ∀ i, 22072 ≤ i → i < 22080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22072) (count := 8) rfl

private theorem checked22064_22080 : ∀ i, 22064 ≤ i → i < 22080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22064_22072 checked22072_22080

private theorem checked22048_22080 : ∀ i, 22048 ≤ i → i < 22080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22048_22064 checked22064_22080

private theorem checked22016_22080 : ∀ i, 22016 ≤ i → i < 22080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22016_22048 checked22048_22080

set_option maxHeartbeats 2000000 in
private theorem checked22080_22088 : ∀ i, 22080 ≤ i → i < 22088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22088_22096 : ∀ i, 22088 ≤ i → i < 22096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22088) (count := 8) rfl

private theorem checked22080_22096 : ∀ i, 22080 ≤ i → i < 22096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22080_22088 checked22088_22096

set_option maxHeartbeats 2000000 in
private theorem checked22096_22104 : ∀ i, 22096 ≤ i → i < 22104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22104_22112 : ∀ i, 22104 ≤ i → i < 22112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22104) (count := 8) rfl

private theorem checked22096_22112 : ∀ i, 22096 ≤ i → i < 22112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22096_22104 checked22104_22112

private theorem checked22080_22112 : ∀ i, 22080 ≤ i → i < 22112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22080_22096 checked22096_22112

set_option maxHeartbeats 2000000 in
private theorem checked22112_22120 : ∀ i, 22112 ≤ i → i < 22120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22120_22128 : ∀ i, 22120 ≤ i → i < 22128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22120) (count := 8) rfl

private theorem checked22112_22128 : ∀ i, 22112 ≤ i → i < 22128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22112_22120 checked22120_22128

set_option maxHeartbeats 2000000 in
private theorem checked22128_22136 : ∀ i, 22128 ≤ i → i < 22136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22136_22144 : ∀ i, 22136 ≤ i → i < 22144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22136) (count := 8) rfl

private theorem checked22128_22144 : ∀ i, 22128 ≤ i → i < 22144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22128_22136 checked22136_22144

private theorem checked22112_22144 : ∀ i, 22112 ≤ i → i < 22144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22112_22128 checked22128_22144

private theorem checked22080_22144 : ∀ i, 22080 ≤ i → i < 22144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22080_22112 checked22112_22144

private theorem checked22016_22144 : ∀ i, 22016 ≤ i → i < 22144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22016_22080 checked22080_22144

set_option maxHeartbeats 2000000 in
private theorem checked22144_22152 : ∀ i, 22144 ≤ i → i < 22152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22152_22160 : ∀ i, 22152 ≤ i → i < 22160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22152) (count := 8) rfl

private theorem checked22144_22160 : ∀ i, 22144 ≤ i → i < 22160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22144_22152 checked22152_22160

set_option maxHeartbeats 2000000 in
private theorem checked22160_22168 : ∀ i, 22160 ≤ i → i < 22168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22168_22176 : ∀ i, 22168 ≤ i → i < 22176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22168) (count := 8) rfl

private theorem checked22160_22176 : ∀ i, 22160 ≤ i → i < 22176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22160_22168 checked22168_22176

private theorem checked22144_22176 : ∀ i, 22144 ≤ i → i < 22176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22144_22160 checked22160_22176

set_option maxHeartbeats 2000000 in
private theorem checked22176_22184 : ∀ i, 22176 ≤ i → i < 22184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22184_22192 : ∀ i, 22184 ≤ i → i < 22192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22184) (count := 8) rfl

private theorem checked22176_22192 : ∀ i, 22176 ≤ i → i < 22192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22176_22184 checked22184_22192

set_option maxHeartbeats 2000000 in
private theorem checked22192_22200 : ∀ i, 22192 ≤ i → i < 22200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22200_22208 : ∀ i, 22200 ≤ i → i < 22208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22200) (count := 8) rfl

private theorem checked22192_22208 : ∀ i, 22192 ≤ i → i < 22208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22192_22200 checked22200_22208

private theorem checked22176_22208 : ∀ i, 22176 ≤ i → i < 22208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22176_22192 checked22192_22208

private theorem checked22144_22208 : ∀ i, 22144 ≤ i → i < 22208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22144_22176 checked22176_22208

set_option maxHeartbeats 2000000 in
private theorem checked22208_22216 : ∀ i, 22208 ≤ i → i < 22216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22216_22224 : ∀ i, 22216 ≤ i → i < 22224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22216) (count := 8) rfl

private theorem checked22208_22224 : ∀ i, 22208 ≤ i → i < 22224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22208_22216 checked22216_22224

set_option maxHeartbeats 2000000 in
private theorem checked22224_22232 : ∀ i, 22224 ≤ i → i < 22232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22232_22240 : ∀ i, 22232 ≤ i → i < 22240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22232) (count := 8) rfl

private theorem checked22224_22240 : ∀ i, 22224 ≤ i → i < 22240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22224_22232 checked22232_22240

private theorem checked22208_22240 : ∀ i, 22208 ≤ i → i < 22240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22208_22224 checked22224_22240

set_option maxHeartbeats 2000000 in
private theorem checked22240_22248 : ∀ i, 22240 ≤ i → i < 22248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22248_22256 : ∀ i, 22248 ≤ i → i < 22256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22248) (count := 8) rfl

private theorem checked22240_22256 : ∀ i, 22240 ≤ i → i < 22256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22240_22248 checked22248_22256

set_option maxHeartbeats 2000000 in
private theorem checked22256_22264 : ∀ i, 22256 ≤ i → i < 22264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22264_22272 : ∀ i, 22264 ≤ i → i < 22272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22264) (count := 8) rfl

private theorem checked22256_22272 : ∀ i, 22256 ≤ i → i < 22272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22256_22264 checked22264_22272

private theorem checked22240_22272 : ∀ i, 22240 ≤ i → i < 22272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22240_22256 checked22256_22272

private theorem checked22208_22272 : ∀ i, 22208 ≤ i → i < 22272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22208_22240 checked22240_22272

private theorem checked22144_22272 : ∀ i, 22144 ≤ i → i < 22272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22144_22208 checked22208_22272

private theorem checked22016_22272 : ∀ i, 22016 ≤ i → i < 22272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22016_22144 checked22144_22272

end Part22016

namespace Part22272

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked22272_22280 : ∀ i, 22272 ≤ i → i < 22280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22280_22288 : ∀ i, 22280 ≤ i → i < 22288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22280) (count := 8) rfl

private theorem checked22272_22288 : ∀ i, 22272 ≤ i → i < 22288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22272_22280 checked22280_22288

set_option maxHeartbeats 2000000 in
private theorem checked22288_22296 : ∀ i, 22288 ≤ i → i < 22296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22296_22304 : ∀ i, 22296 ≤ i → i < 22304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22296) (count := 8) rfl

private theorem checked22288_22304 : ∀ i, 22288 ≤ i → i < 22304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22288_22296 checked22296_22304

private theorem checked22272_22304 : ∀ i, 22272 ≤ i → i < 22304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22272_22288 checked22288_22304

set_option maxHeartbeats 2000000 in
private theorem checked22304_22312 : ∀ i, 22304 ≤ i → i < 22312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22312_22320 : ∀ i, 22312 ≤ i → i < 22320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22312) (count := 8) rfl

private theorem checked22304_22320 : ∀ i, 22304 ≤ i → i < 22320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22304_22312 checked22312_22320

set_option maxHeartbeats 2000000 in
private theorem checked22320_22328 : ∀ i, 22320 ≤ i → i < 22328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22328_22336 : ∀ i, 22328 ≤ i → i < 22336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22328) (count := 8) rfl

private theorem checked22320_22336 : ∀ i, 22320 ≤ i → i < 22336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22320_22328 checked22328_22336

private theorem checked22304_22336 : ∀ i, 22304 ≤ i → i < 22336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22304_22320 checked22320_22336

private theorem checked22272_22336 : ∀ i, 22272 ≤ i → i < 22336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22272_22304 checked22304_22336

set_option maxHeartbeats 2000000 in
private theorem checked22336_22344 : ∀ i, 22336 ≤ i → i < 22344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22344_22352 : ∀ i, 22344 ≤ i → i < 22352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22344) (count := 8) rfl

private theorem checked22336_22352 : ∀ i, 22336 ≤ i → i < 22352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22336_22344 checked22344_22352

set_option maxHeartbeats 2000000 in
private theorem checked22352_22360 : ∀ i, 22352 ≤ i → i < 22360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22360_22368 : ∀ i, 22360 ≤ i → i < 22368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22360) (count := 8) rfl

private theorem checked22352_22368 : ∀ i, 22352 ≤ i → i < 22368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22352_22360 checked22360_22368

private theorem checked22336_22368 : ∀ i, 22336 ≤ i → i < 22368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22336_22352 checked22352_22368

set_option maxHeartbeats 2000000 in
private theorem checked22368_22376 : ∀ i, 22368 ≤ i → i < 22376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22376_22384 : ∀ i, 22376 ≤ i → i < 22384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22376) (count := 8) rfl

private theorem checked22368_22384 : ∀ i, 22368 ≤ i → i < 22384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22368_22376 checked22376_22384

set_option maxHeartbeats 2000000 in
private theorem checked22384_22392 : ∀ i, 22384 ≤ i → i < 22392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22392_22400 : ∀ i, 22392 ≤ i → i < 22400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22392) (count := 8) rfl

private theorem checked22384_22400 : ∀ i, 22384 ≤ i → i < 22400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22384_22392 checked22392_22400

private theorem checked22368_22400 : ∀ i, 22368 ≤ i → i < 22400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22368_22384 checked22384_22400

private theorem checked22336_22400 : ∀ i, 22336 ≤ i → i < 22400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22336_22368 checked22368_22400

private theorem checked22272_22400 : ∀ i, 22272 ≤ i → i < 22400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22272_22336 checked22336_22400

set_option maxHeartbeats 2000000 in
private theorem checked22400_22408 : ∀ i, 22400 ≤ i → i < 22408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22408_22416 : ∀ i, 22408 ≤ i → i < 22416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22408) (count := 8) rfl

private theorem checked22400_22416 : ∀ i, 22400 ≤ i → i < 22416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22400_22408 checked22408_22416

set_option maxHeartbeats 2000000 in
private theorem checked22416_22424 : ∀ i, 22416 ≤ i → i < 22424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22424_22432 : ∀ i, 22424 ≤ i → i < 22432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22424) (count := 8) rfl

private theorem checked22416_22432 : ∀ i, 22416 ≤ i → i < 22432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22416_22424 checked22424_22432

private theorem checked22400_22432 : ∀ i, 22400 ≤ i → i < 22432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22400_22416 checked22416_22432

set_option maxHeartbeats 2000000 in
private theorem checked22432_22440 : ∀ i, 22432 ≤ i → i < 22440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22440_22448 : ∀ i, 22440 ≤ i → i < 22448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22440) (count := 8) rfl

private theorem checked22432_22448 : ∀ i, 22432 ≤ i → i < 22448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22432_22440 checked22440_22448

set_option maxHeartbeats 2000000 in
private theorem checked22448_22456 : ∀ i, 22448 ≤ i → i < 22456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22456_22464 : ∀ i, 22456 ≤ i → i < 22464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22456) (count := 8) rfl

private theorem checked22448_22464 : ∀ i, 22448 ≤ i → i < 22464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22448_22456 checked22456_22464

private theorem checked22432_22464 : ∀ i, 22432 ≤ i → i < 22464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22432_22448 checked22448_22464

private theorem checked22400_22464 : ∀ i, 22400 ≤ i → i < 22464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22400_22432 checked22432_22464

set_option maxHeartbeats 2000000 in
private theorem checked22464_22472 : ∀ i, 22464 ≤ i → i < 22472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22472_22480 : ∀ i, 22472 ≤ i → i < 22480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22472) (count := 8) rfl

private theorem checked22464_22480 : ∀ i, 22464 ≤ i → i < 22480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22464_22472 checked22472_22480

set_option maxHeartbeats 2000000 in
private theorem checked22480_22488 : ∀ i, 22480 ≤ i → i < 22488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22488_22496 : ∀ i, 22488 ≤ i → i < 22496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22488) (count := 8) rfl

private theorem checked22480_22496 : ∀ i, 22480 ≤ i → i < 22496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22480_22488 checked22488_22496

private theorem checked22464_22496 : ∀ i, 22464 ≤ i → i < 22496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22464_22480 checked22480_22496

set_option maxHeartbeats 2000000 in
private theorem checked22496_22504 : ∀ i, 22496 ≤ i → i < 22504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22504_22512 : ∀ i, 22504 ≤ i → i < 22512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22504) (count := 8) rfl

private theorem checked22496_22512 : ∀ i, 22496 ≤ i → i < 22512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22496_22504 checked22504_22512

set_option maxHeartbeats 2000000 in
private theorem checked22512_22520 : ∀ i, 22512 ≤ i → i < 22520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22520_22528 : ∀ i, 22520 ≤ i → i < 22528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22520) (count := 8) rfl

private theorem checked22512_22528 : ∀ i, 22512 ≤ i → i < 22528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22512_22520 checked22520_22528

private theorem checked22496_22528 : ∀ i, 22496 ≤ i → i < 22528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22496_22512 checked22512_22528

private theorem checked22464_22528 : ∀ i, 22464 ≤ i → i < 22528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22464_22496 checked22496_22528

private theorem checked22400_22528 : ∀ i, 22400 ≤ i → i < 22528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22400_22464 checked22464_22528

private theorem checked22272_22528 : ∀ i, 22272 ≤ i → i < 22528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22272_22400 checked22400_22528

end Part22272

theorem checked (i : Nat) (lo : 20480 ≤ i) (hi : i < 22528) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split (replay_split Part20480.checked20480_20736
  Part20736.checked20736_20992)
  (replay_split Part20992.checked20992_21248
  Part21248.checked21248_21504))
  (replay_split (replay_split Part21504.checked21504_21760
  Part21760.checked21760_22016)
  (replay_split Part22016.checked22016_22272
  Part22272.checked22272_22528))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From20480
