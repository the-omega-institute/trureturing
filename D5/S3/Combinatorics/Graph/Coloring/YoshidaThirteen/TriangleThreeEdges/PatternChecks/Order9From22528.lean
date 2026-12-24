/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order9From22528
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 22528 through 23551. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From22528

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part22528

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked22528_22536 : ∀ i, 22528 ≤ i → i < 22536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22528) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22536_22544 : ∀ i, 22536 ≤ i → i < 22544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22536) (count := 8) (by decide +kernel)

private theorem checked22528_22544 : ∀ i, 22528 ≤ i → i < 22544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22528_22536 checked22536_22544

set_option maxHeartbeats 2000000 in
private theorem checked22544_22552 : ∀ i, 22544 ≤ i → i < 22552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22544) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22552_22560 : ∀ i, 22552 ≤ i → i < 22560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22552) (count := 8) (by decide +kernel)

private theorem checked22544_22560 : ∀ i, 22544 ≤ i → i < 22560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22544_22552 checked22552_22560

private theorem checked22528_22560 : ∀ i, 22528 ≤ i → i < 22560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22528_22544 checked22544_22560

set_option maxHeartbeats 2000000 in
private theorem checked22560_22568 : ∀ i, 22560 ≤ i → i < 22568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22560) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22568_22576 : ∀ i, 22568 ≤ i → i < 22576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22568) (count := 8) (by decide +kernel)

private theorem checked22560_22576 : ∀ i, 22560 ≤ i → i < 22576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22560_22568 checked22568_22576

set_option maxHeartbeats 2000000 in
private theorem checked22576_22584 : ∀ i, 22576 ≤ i → i < 22584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22576) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22584_22592 : ∀ i, 22584 ≤ i → i < 22592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22584) (count := 8) (by decide +kernel)

private theorem checked22576_22592 : ∀ i, 22576 ≤ i → i < 22592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22576_22584 checked22584_22592

private theorem checked22560_22592 : ∀ i, 22560 ≤ i → i < 22592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22560_22576 checked22576_22592

private theorem checked22528_22592 : ∀ i, 22528 ≤ i → i < 22592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22528_22560 checked22560_22592

set_option maxHeartbeats 2000000 in
private theorem checked22592_22600 : ∀ i, 22592 ≤ i → i < 22600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22592) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22600_22608 : ∀ i, 22600 ≤ i → i < 22608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22600) (count := 8) (by decide +kernel)

private theorem checked22592_22608 : ∀ i, 22592 ≤ i → i < 22608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22592_22600 checked22600_22608

set_option maxHeartbeats 2000000 in
private theorem checked22608_22616 : ∀ i, 22608 ≤ i → i < 22616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22608) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22616_22624 : ∀ i, 22616 ≤ i → i < 22624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22616) (count := 8) (by decide +kernel)

private theorem checked22608_22624 : ∀ i, 22608 ≤ i → i < 22624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22608_22616 checked22616_22624

private theorem checked22592_22624 : ∀ i, 22592 ≤ i → i < 22624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22592_22608 checked22608_22624

set_option maxHeartbeats 2000000 in
private theorem checked22624_22632 : ∀ i, 22624 ≤ i → i < 22632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22624) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22632_22640 : ∀ i, 22632 ≤ i → i < 22640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22632) (count := 8) (by decide +kernel)

private theorem checked22624_22640 : ∀ i, 22624 ≤ i → i < 22640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22624_22632 checked22632_22640

set_option maxHeartbeats 2000000 in
private theorem checked22640_22648 : ∀ i, 22640 ≤ i → i < 22648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22640) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22648_22656 : ∀ i, 22648 ≤ i → i < 22656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22648) (count := 8) (by decide +kernel)

private theorem checked22640_22656 : ∀ i, 22640 ≤ i → i < 22656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22640_22648 checked22648_22656

private theorem checked22624_22656 : ∀ i, 22624 ≤ i → i < 22656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22624_22640 checked22640_22656

private theorem checked22592_22656 : ∀ i, 22592 ≤ i → i < 22656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22592_22624 checked22624_22656

private theorem checked22528_22656 : ∀ i, 22528 ≤ i → i < 22656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22528_22592 checked22592_22656

set_option maxHeartbeats 2000000 in
private theorem checked22656_22664 : ∀ i, 22656 ≤ i → i < 22664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22656) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22664_22672 : ∀ i, 22664 ≤ i → i < 22672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22664) (count := 8) (by decide +kernel)

private theorem checked22656_22672 : ∀ i, 22656 ≤ i → i < 22672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22656_22664 checked22664_22672

set_option maxHeartbeats 2000000 in
private theorem checked22672_22680 : ∀ i, 22672 ≤ i → i < 22680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22672) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22680_22688 : ∀ i, 22680 ≤ i → i < 22688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22680) (count := 8) (by decide +kernel)

private theorem checked22672_22688 : ∀ i, 22672 ≤ i → i < 22688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22672_22680 checked22680_22688

private theorem checked22656_22688 : ∀ i, 22656 ≤ i → i < 22688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22656_22672 checked22672_22688

set_option maxHeartbeats 2000000 in
private theorem checked22688_22696 : ∀ i, 22688 ≤ i → i < 22696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22688) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22696_22704 : ∀ i, 22696 ≤ i → i < 22704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22696) (count := 8) (by decide +kernel)

private theorem checked22688_22704 : ∀ i, 22688 ≤ i → i < 22704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22688_22696 checked22696_22704

set_option maxHeartbeats 2000000 in
private theorem checked22704_22712 : ∀ i, 22704 ≤ i → i < 22712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22704) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22712_22720 : ∀ i, 22712 ≤ i → i < 22720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22712) (count := 8) (by decide +kernel)

private theorem checked22704_22720 : ∀ i, 22704 ≤ i → i < 22720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22704_22712 checked22712_22720

private theorem checked22688_22720 : ∀ i, 22688 ≤ i → i < 22720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22688_22704 checked22704_22720

private theorem checked22656_22720 : ∀ i, 22656 ≤ i → i < 22720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22656_22688 checked22688_22720

set_option maxHeartbeats 2000000 in
private theorem checked22720_22728 : ∀ i, 22720 ≤ i → i < 22728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22720) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22728_22736 : ∀ i, 22728 ≤ i → i < 22736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22728) (count := 8) (by decide +kernel)

private theorem checked22720_22736 : ∀ i, 22720 ≤ i → i < 22736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22720_22728 checked22728_22736

set_option maxHeartbeats 2000000 in
private theorem checked22736_22744 : ∀ i, 22736 ≤ i → i < 22744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22736) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22744_22752 : ∀ i, 22744 ≤ i → i < 22752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22744) (count := 8) (by decide +kernel)

private theorem checked22736_22752 : ∀ i, 22736 ≤ i → i < 22752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22736_22744 checked22744_22752

private theorem checked22720_22752 : ∀ i, 22720 ≤ i → i < 22752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22720_22736 checked22736_22752

set_option maxHeartbeats 2000000 in
private theorem checked22752_22760 : ∀ i, 22752 ≤ i → i < 22760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22752) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22760_22768 : ∀ i, 22760 ≤ i → i < 22768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22760) (count := 8) (by decide +kernel)

private theorem checked22752_22768 : ∀ i, 22752 ≤ i → i < 22768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22752_22760 checked22760_22768

set_option maxHeartbeats 2000000 in
private theorem checked22768_22776 : ∀ i, 22768 ≤ i → i < 22776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22768) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22776_22784 : ∀ i, 22776 ≤ i → i < 22784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22776) (count := 8) (by decide +kernel)

private theorem checked22768_22784 : ∀ i, 22768 ≤ i → i < 22784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22768_22776 checked22776_22784

private theorem checked22752_22784 : ∀ i, 22752 ≤ i → i < 22784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22752_22768 checked22768_22784

private theorem checked22720_22784 : ∀ i, 22720 ≤ i → i < 22784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22720_22752 checked22752_22784

private theorem checked22656_22784 : ∀ i, 22656 ≤ i → i < 22784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22656_22720 checked22720_22784

private theorem checked22528_22784 : ∀ i, 22528 ≤ i → i < 22784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22528_22656 checked22656_22784

end Part22528

namespace Part22784

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked22784_22792 : ∀ i, 22784 ≤ i → i < 22792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22784) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22792_22800 : ∀ i, 22792 ≤ i → i < 22800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22792) (count := 8) (by decide +kernel)

private theorem checked22784_22800 : ∀ i, 22784 ≤ i → i < 22800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22784_22792 checked22792_22800

set_option maxHeartbeats 2000000 in
private theorem checked22800_22808 : ∀ i, 22800 ≤ i → i < 22808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22800) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22808_22816 : ∀ i, 22808 ≤ i → i < 22816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22808) (count := 8) (by decide +kernel)

private theorem checked22800_22816 : ∀ i, 22800 ≤ i → i < 22816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22800_22808 checked22808_22816

private theorem checked22784_22816 : ∀ i, 22784 ≤ i → i < 22816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22784_22800 checked22800_22816

set_option maxHeartbeats 2000000 in
private theorem checked22816_22824 : ∀ i, 22816 ≤ i → i < 22824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22816) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22824_22832 : ∀ i, 22824 ≤ i → i < 22832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22824) (count := 8) (by decide +kernel)

private theorem checked22816_22832 : ∀ i, 22816 ≤ i → i < 22832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22816_22824 checked22824_22832

set_option maxHeartbeats 2000000 in
private theorem checked22832_22840 : ∀ i, 22832 ≤ i → i < 22840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22832) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22840_22848 : ∀ i, 22840 ≤ i → i < 22848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22840) (count := 8) (by decide +kernel)

private theorem checked22832_22848 : ∀ i, 22832 ≤ i → i < 22848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22832_22840 checked22840_22848

private theorem checked22816_22848 : ∀ i, 22816 ≤ i → i < 22848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22816_22832 checked22832_22848

private theorem checked22784_22848 : ∀ i, 22784 ≤ i → i < 22848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22784_22816 checked22816_22848

set_option maxHeartbeats 2000000 in
private theorem checked22848_22856 : ∀ i, 22848 ≤ i → i < 22856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22848) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22856_22864 : ∀ i, 22856 ≤ i → i < 22864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22856) (count := 8) (by decide +kernel)

private theorem checked22848_22864 : ∀ i, 22848 ≤ i → i < 22864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22848_22856 checked22856_22864

set_option maxHeartbeats 2000000 in
private theorem checked22864_22872 : ∀ i, 22864 ≤ i → i < 22872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22864) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22872_22880 : ∀ i, 22872 ≤ i → i < 22880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22872) (count := 8) (by decide +kernel)

private theorem checked22864_22880 : ∀ i, 22864 ≤ i → i < 22880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22864_22872 checked22872_22880

private theorem checked22848_22880 : ∀ i, 22848 ≤ i → i < 22880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22848_22864 checked22864_22880

set_option maxHeartbeats 2000000 in
private theorem checked22880_22888 : ∀ i, 22880 ≤ i → i < 22888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22880) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22888_22896 : ∀ i, 22888 ≤ i → i < 22896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22888) (count := 8) (by decide +kernel)

private theorem checked22880_22896 : ∀ i, 22880 ≤ i → i < 22896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22880_22888 checked22888_22896

set_option maxHeartbeats 2000000 in
private theorem checked22896_22904 : ∀ i, 22896 ≤ i → i < 22904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22896) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22904_22912 : ∀ i, 22904 ≤ i → i < 22912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22904) (count := 8) (by decide +kernel)

private theorem checked22896_22912 : ∀ i, 22896 ≤ i → i < 22912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22896_22904 checked22904_22912

private theorem checked22880_22912 : ∀ i, 22880 ≤ i → i < 22912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22880_22896 checked22896_22912

private theorem checked22848_22912 : ∀ i, 22848 ≤ i → i < 22912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22848_22880 checked22880_22912

private theorem checked22784_22912 : ∀ i, 22784 ≤ i → i < 22912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22784_22848 checked22848_22912

set_option maxHeartbeats 2000000 in
private theorem checked22912_22920 : ∀ i, 22912 ≤ i → i < 22920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22912) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22920_22928 : ∀ i, 22920 ≤ i → i < 22928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22920) (count := 8) (by decide +kernel)

private theorem checked22912_22928 : ∀ i, 22912 ≤ i → i < 22928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22912_22920 checked22920_22928

set_option maxHeartbeats 2000000 in
private theorem checked22928_22936 : ∀ i, 22928 ≤ i → i < 22936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22928) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22936_22944 : ∀ i, 22936 ≤ i → i < 22944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22936) (count := 8) (by decide +kernel)

private theorem checked22928_22944 : ∀ i, 22928 ≤ i → i < 22944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22928_22936 checked22936_22944

private theorem checked22912_22944 : ∀ i, 22912 ≤ i → i < 22944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22912_22928 checked22928_22944

set_option maxHeartbeats 2000000 in
private theorem checked22944_22952 : ∀ i, 22944 ≤ i → i < 22952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22944) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22952_22960 : ∀ i, 22952 ≤ i → i < 22960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22952) (count := 8) (by decide +kernel)

private theorem checked22944_22960 : ∀ i, 22944 ≤ i → i < 22960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22944_22952 checked22952_22960

set_option maxHeartbeats 2000000 in
private theorem checked22960_22968 : ∀ i, 22960 ≤ i → i < 22968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22960) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22968_22976 : ∀ i, 22968 ≤ i → i < 22976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22968) (count := 8) (by decide +kernel)

private theorem checked22960_22976 : ∀ i, 22960 ≤ i → i < 22976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22960_22968 checked22968_22976

private theorem checked22944_22976 : ∀ i, 22944 ≤ i → i < 22976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22944_22960 checked22960_22976

private theorem checked22912_22976 : ∀ i, 22912 ≤ i → i < 22976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22912_22944 checked22944_22976

set_option maxHeartbeats 2000000 in
private theorem checked22976_22984 : ∀ i, 22976 ≤ i → i < 22984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22976) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22984_22992 : ∀ i, 22984 ≤ i → i < 22992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22984) (count := 8) (by decide +kernel)

private theorem checked22976_22992 : ∀ i, 22976 ≤ i → i < 22992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22976_22984 checked22984_22992

set_option maxHeartbeats 2000000 in
private theorem checked22992_23000 : ∀ i, 22992 ≤ i → i < 23000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22992) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23000_23008 : ∀ i, 23000 ≤ i → i < 23008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23000) (count := 8) (by decide +kernel)

private theorem checked22992_23008 : ∀ i, 22992 ≤ i → i < 23008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22992_23000 checked23000_23008

private theorem checked22976_23008 : ∀ i, 22976 ≤ i → i < 23008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22976_22992 checked22992_23008

set_option maxHeartbeats 2000000 in
private theorem checked23008_23016 : ∀ i, 23008 ≤ i → i < 23016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23008) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23016_23024 : ∀ i, 23016 ≤ i → i < 23024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23016) (count := 8) (by decide +kernel)

private theorem checked23008_23024 : ∀ i, 23008 ≤ i → i < 23024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23008_23016 checked23016_23024

set_option maxHeartbeats 2000000 in
private theorem checked23024_23032 : ∀ i, 23024 ≤ i → i < 23032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23024) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23032_23040 : ∀ i, 23032 ≤ i → i < 23040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23032) (count := 8) (by decide +kernel)

private theorem checked23024_23040 : ∀ i, 23024 ≤ i → i < 23040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23024_23032 checked23032_23040

private theorem checked23008_23040 : ∀ i, 23008 ≤ i → i < 23040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23008_23024 checked23024_23040

private theorem checked22976_23040 : ∀ i, 22976 ≤ i → i < 23040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22976_23008 checked23008_23040

private theorem checked22912_23040 : ∀ i, 22912 ≤ i → i < 23040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22912_22976 checked22976_23040

private theorem checked22784_23040 : ∀ i, 22784 ≤ i → i < 23040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22784_22912 checked22912_23040

end Part22784

namespace Part23040

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked23040_23048 : ∀ i, 23040 ≤ i → i < 23048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23040) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23048_23056 : ∀ i, 23048 ≤ i → i < 23056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23048) (count := 8) (by decide +kernel)

private theorem checked23040_23056 : ∀ i, 23040 ≤ i → i < 23056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23040_23048 checked23048_23056

set_option maxHeartbeats 2000000 in
private theorem checked23056_23064 : ∀ i, 23056 ≤ i → i < 23064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23056) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23064_23072 : ∀ i, 23064 ≤ i → i < 23072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23064) (count := 8) (by decide +kernel)

private theorem checked23056_23072 : ∀ i, 23056 ≤ i → i < 23072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23056_23064 checked23064_23072

private theorem checked23040_23072 : ∀ i, 23040 ≤ i → i < 23072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23040_23056 checked23056_23072

set_option maxHeartbeats 2000000 in
private theorem checked23072_23080 : ∀ i, 23072 ≤ i → i < 23080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23072) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23080_23088 : ∀ i, 23080 ≤ i → i < 23088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23080) (count := 8) (by decide +kernel)

private theorem checked23072_23088 : ∀ i, 23072 ≤ i → i < 23088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23072_23080 checked23080_23088

set_option maxHeartbeats 2000000 in
private theorem checked23088_23096 : ∀ i, 23088 ≤ i → i < 23096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23088) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23096_23104 : ∀ i, 23096 ≤ i → i < 23104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23096) (count := 8) (by decide +kernel)

private theorem checked23088_23104 : ∀ i, 23088 ≤ i → i < 23104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23088_23096 checked23096_23104

private theorem checked23072_23104 : ∀ i, 23072 ≤ i → i < 23104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23072_23088 checked23088_23104

private theorem checked23040_23104 : ∀ i, 23040 ≤ i → i < 23104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23040_23072 checked23072_23104

set_option maxHeartbeats 2000000 in
private theorem checked23104_23112 : ∀ i, 23104 ≤ i → i < 23112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23104) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23112_23120 : ∀ i, 23112 ≤ i → i < 23120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23112) (count := 8) (by decide +kernel)

private theorem checked23104_23120 : ∀ i, 23104 ≤ i → i < 23120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23104_23112 checked23112_23120

set_option maxHeartbeats 2000000 in
private theorem checked23120_23128 : ∀ i, 23120 ≤ i → i < 23128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23120) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23128_23136 : ∀ i, 23128 ≤ i → i < 23136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23128) (count := 8) (by decide +kernel)

private theorem checked23120_23136 : ∀ i, 23120 ≤ i → i < 23136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23120_23128 checked23128_23136

private theorem checked23104_23136 : ∀ i, 23104 ≤ i → i < 23136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23104_23120 checked23120_23136

set_option maxHeartbeats 2000000 in
private theorem checked23136_23144 : ∀ i, 23136 ≤ i → i < 23144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23136) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23144_23152 : ∀ i, 23144 ≤ i → i < 23152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23144) (count := 8) (by decide +kernel)

private theorem checked23136_23152 : ∀ i, 23136 ≤ i → i < 23152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23136_23144 checked23144_23152

set_option maxHeartbeats 2000000 in
private theorem checked23152_23160 : ∀ i, 23152 ≤ i → i < 23160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23152) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23160_23168 : ∀ i, 23160 ≤ i → i < 23168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23160) (count := 8) (by decide +kernel)

private theorem checked23152_23168 : ∀ i, 23152 ≤ i → i < 23168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23152_23160 checked23160_23168

private theorem checked23136_23168 : ∀ i, 23136 ≤ i → i < 23168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23136_23152 checked23152_23168

private theorem checked23104_23168 : ∀ i, 23104 ≤ i → i < 23168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23104_23136 checked23136_23168

private theorem checked23040_23168 : ∀ i, 23040 ≤ i → i < 23168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23040_23104 checked23104_23168

set_option maxHeartbeats 2000000 in
private theorem checked23168_23176 : ∀ i, 23168 ≤ i → i < 23176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23168) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23176_23184 : ∀ i, 23176 ≤ i → i < 23184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23176) (count := 8) (by decide +kernel)

private theorem checked23168_23184 : ∀ i, 23168 ≤ i → i < 23184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23168_23176 checked23176_23184

set_option maxHeartbeats 2000000 in
private theorem checked23184_23192 : ∀ i, 23184 ≤ i → i < 23192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23184) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23192_23200 : ∀ i, 23192 ≤ i → i < 23200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23192) (count := 8) (by decide +kernel)

private theorem checked23184_23200 : ∀ i, 23184 ≤ i → i < 23200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23184_23192 checked23192_23200

private theorem checked23168_23200 : ∀ i, 23168 ≤ i → i < 23200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23168_23184 checked23184_23200

set_option maxHeartbeats 2000000 in
private theorem checked23200_23208 : ∀ i, 23200 ≤ i → i < 23208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23200) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23208_23216 : ∀ i, 23208 ≤ i → i < 23216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23208) (count := 8) (by decide +kernel)

private theorem checked23200_23216 : ∀ i, 23200 ≤ i → i < 23216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23200_23208 checked23208_23216

set_option maxHeartbeats 2000000 in
private theorem checked23216_23224 : ∀ i, 23216 ≤ i → i < 23224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23224_23232 : ∀ i, 23224 ≤ i → i < 23232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23224) (count := 8) (by decide +kernel)

private theorem checked23216_23232 : ∀ i, 23216 ≤ i → i < 23232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23216_23224 checked23224_23232

private theorem checked23200_23232 : ∀ i, 23200 ≤ i → i < 23232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23200_23216 checked23216_23232

private theorem checked23168_23232 : ∀ i, 23168 ≤ i → i < 23232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23168_23200 checked23200_23232

set_option maxHeartbeats 2000000 in
private theorem checked23232_23240 : ∀ i, 23232 ≤ i → i < 23240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23240_23248 : ∀ i, 23240 ≤ i → i < 23248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23240) (count := 8) (by decide +kernel)

private theorem checked23232_23248 : ∀ i, 23232 ≤ i → i < 23248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23232_23240 checked23240_23248

set_option maxHeartbeats 2000000 in
private theorem checked23248_23256 : ∀ i, 23248 ≤ i → i < 23256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23256_23264 : ∀ i, 23256 ≤ i → i < 23264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23256) (count := 8) (by decide +kernel)

private theorem checked23248_23264 : ∀ i, 23248 ≤ i → i < 23264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23248_23256 checked23256_23264

private theorem checked23232_23264 : ∀ i, 23232 ≤ i → i < 23264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23232_23248 checked23248_23264

set_option maxHeartbeats 2000000 in
private theorem checked23264_23272 : ∀ i, 23264 ≤ i → i < 23272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23272_23280 : ∀ i, 23272 ≤ i → i < 23280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23272) (count := 8) (by decide +kernel)

private theorem checked23264_23280 : ∀ i, 23264 ≤ i → i < 23280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23264_23272 checked23272_23280

set_option maxHeartbeats 2000000 in
private theorem checked23280_23288 : ∀ i, 23280 ≤ i → i < 23288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23288_23296 : ∀ i, 23288 ≤ i → i < 23296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23288) (count := 8) (by decide +kernel)

private theorem checked23280_23296 : ∀ i, 23280 ≤ i → i < 23296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23280_23288 checked23288_23296

private theorem checked23264_23296 : ∀ i, 23264 ≤ i → i < 23296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23264_23280 checked23280_23296

private theorem checked23232_23296 : ∀ i, 23232 ≤ i → i < 23296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23232_23264 checked23264_23296

private theorem checked23168_23296 : ∀ i, 23168 ≤ i → i < 23296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23168_23232 checked23232_23296

private theorem checked23040_23296 : ∀ i, 23040 ≤ i → i < 23296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23040_23168 checked23168_23296

end Part23040

namespace Part23296

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked23296_23304 : ∀ i, 23296 ≤ i → i < 23304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23304_23312 : ∀ i, 23304 ≤ i → i < 23312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23304) (count := 8) (by decide +kernel)

private theorem checked23296_23312 : ∀ i, 23296 ≤ i → i < 23312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23296_23304 checked23304_23312

set_option maxHeartbeats 2000000 in
private theorem checked23312_23320 : ∀ i, 23312 ≤ i → i < 23320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23320_23328 : ∀ i, 23320 ≤ i → i < 23328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23320) (count := 8) (by decide +kernel)

private theorem checked23312_23328 : ∀ i, 23312 ≤ i → i < 23328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23312_23320 checked23320_23328

private theorem checked23296_23328 : ∀ i, 23296 ≤ i → i < 23328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23296_23312 checked23312_23328

set_option maxHeartbeats 2000000 in
private theorem checked23328_23336 : ∀ i, 23328 ≤ i → i < 23336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23336_23344 : ∀ i, 23336 ≤ i → i < 23344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23336) (count := 8) (by decide +kernel)

private theorem checked23328_23344 : ∀ i, 23328 ≤ i → i < 23344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23328_23336 checked23336_23344

set_option maxHeartbeats 2000000 in
private theorem checked23344_23352 : ∀ i, 23344 ≤ i → i < 23352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23352_23360 : ∀ i, 23352 ≤ i → i < 23360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23352) (count := 8) (by decide +kernel)

private theorem checked23344_23360 : ∀ i, 23344 ≤ i → i < 23360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23344_23352 checked23352_23360

private theorem checked23328_23360 : ∀ i, 23328 ≤ i → i < 23360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23328_23344 checked23344_23360

private theorem checked23296_23360 : ∀ i, 23296 ≤ i → i < 23360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23296_23328 checked23328_23360

set_option maxHeartbeats 2000000 in
private theorem checked23360_23368 : ∀ i, 23360 ≤ i → i < 23368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23368_23376 : ∀ i, 23368 ≤ i → i < 23376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23368) (count := 8) (by decide +kernel)

private theorem checked23360_23376 : ∀ i, 23360 ≤ i → i < 23376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23360_23368 checked23368_23376

set_option maxHeartbeats 2000000 in
private theorem checked23376_23384 : ∀ i, 23376 ≤ i → i < 23384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23384_23392 : ∀ i, 23384 ≤ i → i < 23392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23384) (count := 8) (by decide +kernel)

private theorem checked23376_23392 : ∀ i, 23376 ≤ i → i < 23392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23376_23384 checked23384_23392

private theorem checked23360_23392 : ∀ i, 23360 ≤ i → i < 23392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23360_23376 checked23376_23392

set_option maxHeartbeats 2000000 in
private theorem checked23392_23400 : ∀ i, 23392 ≤ i → i < 23400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23400_23408 : ∀ i, 23400 ≤ i → i < 23408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23400) (count := 8) (by decide +kernel)

private theorem checked23392_23408 : ∀ i, 23392 ≤ i → i < 23408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23392_23400 checked23400_23408

set_option maxHeartbeats 2000000 in
private theorem checked23408_23416 : ∀ i, 23408 ≤ i → i < 23416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23416_23424 : ∀ i, 23416 ≤ i → i < 23424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23416) (count := 8) (by decide +kernel)

private theorem checked23408_23424 : ∀ i, 23408 ≤ i → i < 23424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23408_23416 checked23416_23424

private theorem checked23392_23424 : ∀ i, 23392 ≤ i → i < 23424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23392_23408 checked23408_23424

private theorem checked23360_23424 : ∀ i, 23360 ≤ i → i < 23424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23360_23392 checked23392_23424

private theorem checked23296_23424 : ∀ i, 23296 ≤ i → i < 23424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23296_23360 checked23360_23424

set_option maxHeartbeats 2000000 in
private theorem checked23424_23432 : ∀ i, 23424 ≤ i → i < 23432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23432_23440 : ∀ i, 23432 ≤ i → i < 23440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23432) (count := 8) (by decide +kernel)

private theorem checked23424_23440 : ∀ i, 23424 ≤ i → i < 23440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23424_23432 checked23432_23440

set_option maxHeartbeats 2000000 in
private theorem checked23440_23448 : ∀ i, 23440 ≤ i → i < 23448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23448_23456 : ∀ i, 23448 ≤ i → i < 23456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23448) (count := 8) (by decide +kernel)

private theorem checked23440_23456 : ∀ i, 23440 ≤ i → i < 23456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23440_23448 checked23448_23456

private theorem checked23424_23456 : ∀ i, 23424 ≤ i → i < 23456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23424_23440 checked23440_23456

set_option maxHeartbeats 2000000 in
private theorem checked23456_23464 : ∀ i, 23456 ≤ i → i < 23464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23464_23472 : ∀ i, 23464 ≤ i → i < 23472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23464) (count := 8) (by decide +kernel)

private theorem checked23456_23472 : ∀ i, 23456 ≤ i → i < 23472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23456_23464 checked23464_23472

set_option maxHeartbeats 2000000 in
private theorem checked23472_23480 : ∀ i, 23472 ≤ i → i < 23480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23480_23488 : ∀ i, 23480 ≤ i → i < 23488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23480) (count := 8) (by decide +kernel)

private theorem checked23472_23488 : ∀ i, 23472 ≤ i → i < 23488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23472_23480 checked23480_23488

private theorem checked23456_23488 : ∀ i, 23456 ≤ i → i < 23488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23456_23472 checked23472_23488

private theorem checked23424_23488 : ∀ i, 23424 ≤ i → i < 23488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23424_23456 checked23456_23488

set_option maxHeartbeats 2000000 in
private theorem checked23488_23496 : ∀ i, 23488 ≤ i → i < 23496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23496_23504 : ∀ i, 23496 ≤ i → i < 23504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23496) (count := 8) (by decide +kernel)

private theorem checked23488_23504 : ∀ i, 23488 ≤ i → i < 23504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23488_23496 checked23496_23504

set_option maxHeartbeats 2000000 in
private theorem checked23504_23512 : ∀ i, 23504 ≤ i → i < 23512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23512_23520 : ∀ i, 23512 ≤ i → i < 23520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23512) (count := 8) (by decide +kernel)

private theorem checked23504_23520 : ∀ i, 23504 ≤ i → i < 23520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23504_23512 checked23512_23520

private theorem checked23488_23520 : ∀ i, 23488 ≤ i → i < 23520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23488_23504 checked23504_23520

set_option maxHeartbeats 2000000 in
private theorem checked23520_23528 : ∀ i, 23520 ≤ i → i < 23528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23528_23536 : ∀ i, 23528 ≤ i → i < 23536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23528) (count := 8) (by decide +kernel)

private theorem checked23520_23536 : ∀ i, 23520 ≤ i → i < 23536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23520_23528 checked23528_23536

set_option maxHeartbeats 2000000 in
private theorem checked23536_23544 : ∀ i, 23536 ≤ i → i < 23544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23544_23552 : ∀ i, 23544 ≤ i → i < 23552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23544) (count := 8) (by decide +kernel)

private theorem checked23536_23552 : ∀ i, 23536 ≤ i → i < 23552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23536_23544 checked23544_23552

private theorem checked23520_23552 : ∀ i, 23520 ≤ i → i < 23552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23520_23536 checked23536_23552

private theorem checked23488_23552 : ∀ i, 23488 ≤ i → i < 23552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23488_23520 checked23520_23552

private theorem checked23424_23552 : ∀ i, 23424 ≤ i → i < 23552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23424_23488 checked23488_23552

private theorem checked23296_23552 : ∀ i, 23296 ≤ i → i < 23552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23296_23424 checked23424_23552

end Part23296

theorem checked (i : Nat) (lo : 22528 ≤ i) (hi : i < 23552) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split Part22528.checked22528_22784
  Part22784.checked22784_23040)
  (replay_split Part23040.checked23040_23296
  Part23296.checked23296_23552)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From22528
