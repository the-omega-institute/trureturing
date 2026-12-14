/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns9From22528
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 22528 through 24575. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From22528

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part22528

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked22528_22536 : ∀ i, 22528 ≤ i → i < 22536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22536_22544 : ∀ i, 22536 ≤ i → i < 22544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22536) (count := 8) rfl

private theorem checked22528_22544 : ∀ i, 22528 ≤ i → i < 22544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22528_22536 checked22536_22544

set_option maxHeartbeats 2000000 in
private theorem checked22544_22552 : ∀ i, 22544 ≤ i → i < 22552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22552_22560 : ∀ i, 22552 ≤ i → i < 22560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22552) (count := 8) rfl

private theorem checked22544_22560 : ∀ i, 22544 ≤ i → i < 22560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22544_22552 checked22552_22560

private theorem checked22528_22560 : ∀ i, 22528 ≤ i → i < 22560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22528_22544 checked22544_22560

set_option maxHeartbeats 2000000 in
private theorem checked22560_22568 : ∀ i, 22560 ≤ i → i < 22568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22568_22576 : ∀ i, 22568 ≤ i → i < 22576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22568) (count := 8) rfl

private theorem checked22560_22576 : ∀ i, 22560 ≤ i → i < 22576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22560_22568 checked22568_22576

set_option maxHeartbeats 2000000 in
private theorem checked22576_22584 : ∀ i, 22576 ≤ i → i < 22584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22584_22592 : ∀ i, 22584 ≤ i → i < 22592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22584) (count := 8) rfl

private theorem checked22576_22592 : ∀ i, 22576 ≤ i → i < 22592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22576_22584 checked22584_22592

private theorem checked22560_22592 : ∀ i, 22560 ≤ i → i < 22592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22560_22576 checked22576_22592

private theorem checked22528_22592 : ∀ i, 22528 ≤ i → i < 22592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22528_22560 checked22560_22592

set_option maxHeartbeats 2000000 in
private theorem checked22592_22600 : ∀ i, 22592 ≤ i → i < 22600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22600_22608 : ∀ i, 22600 ≤ i → i < 22608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22600) (count := 8) rfl

private theorem checked22592_22608 : ∀ i, 22592 ≤ i → i < 22608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22592_22600 checked22600_22608

set_option maxHeartbeats 2000000 in
private theorem checked22608_22616 : ∀ i, 22608 ≤ i → i < 22616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22616_22624 : ∀ i, 22616 ≤ i → i < 22624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22616) (count := 8) rfl

private theorem checked22608_22624 : ∀ i, 22608 ≤ i → i < 22624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22608_22616 checked22616_22624

private theorem checked22592_22624 : ∀ i, 22592 ≤ i → i < 22624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22592_22608 checked22608_22624

set_option maxHeartbeats 2000000 in
private theorem checked22624_22632 : ∀ i, 22624 ≤ i → i < 22632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22632_22640 : ∀ i, 22632 ≤ i → i < 22640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22632) (count := 8) rfl

private theorem checked22624_22640 : ∀ i, 22624 ≤ i → i < 22640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22624_22632 checked22632_22640

set_option maxHeartbeats 2000000 in
private theorem checked22640_22648 : ∀ i, 22640 ≤ i → i < 22648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22648_22656 : ∀ i, 22648 ≤ i → i < 22656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22648) (count := 8) rfl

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
  checkBlock_sound (start := 22656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22664_22672 : ∀ i, 22664 ≤ i → i < 22672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22664) (count := 8) rfl

private theorem checked22656_22672 : ∀ i, 22656 ≤ i → i < 22672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22656_22664 checked22664_22672

set_option maxHeartbeats 2000000 in
private theorem checked22672_22680 : ∀ i, 22672 ≤ i → i < 22680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22680_22688 : ∀ i, 22680 ≤ i → i < 22688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22680) (count := 8) rfl

private theorem checked22672_22688 : ∀ i, 22672 ≤ i → i < 22688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22672_22680 checked22680_22688

private theorem checked22656_22688 : ∀ i, 22656 ≤ i → i < 22688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22656_22672 checked22672_22688

set_option maxHeartbeats 2000000 in
private theorem checked22688_22696 : ∀ i, 22688 ≤ i → i < 22696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22696_22704 : ∀ i, 22696 ≤ i → i < 22704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22696) (count := 8) rfl

private theorem checked22688_22704 : ∀ i, 22688 ≤ i → i < 22704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22688_22696 checked22696_22704

set_option maxHeartbeats 2000000 in
private theorem checked22704_22712 : ∀ i, 22704 ≤ i → i < 22712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22712_22720 : ∀ i, 22712 ≤ i → i < 22720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22712) (count := 8) rfl

private theorem checked22704_22720 : ∀ i, 22704 ≤ i → i < 22720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22704_22712 checked22712_22720

private theorem checked22688_22720 : ∀ i, 22688 ≤ i → i < 22720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22688_22704 checked22704_22720

private theorem checked22656_22720 : ∀ i, 22656 ≤ i → i < 22720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22656_22688 checked22688_22720

set_option maxHeartbeats 2000000 in
private theorem checked22720_22728 : ∀ i, 22720 ≤ i → i < 22728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22728_22736 : ∀ i, 22728 ≤ i → i < 22736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22728) (count := 8) rfl

private theorem checked22720_22736 : ∀ i, 22720 ≤ i → i < 22736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22720_22728 checked22728_22736

set_option maxHeartbeats 2000000 in
private theorem checked22736_22744 : ∀ i, 22736 ≤ i → i < 22744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22744_22752 : ∀ i, 22744 ≤ i → i < 22752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22744) (count := 8) rfl

private theorem checked22736_22752 : ∀ i, 22736 ≤ i → i < 22752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22736_22744 checked22744_22752

private theorem checked22720_22752 : ∀ i, 22720 ≤ i → i < 22752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22720_22736 checked22736_22752

set_option maxHeartbeats 2000000 in
private theorem checked22752_22760 : ∀ i, 22752 ≤ i → i < 22760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22760_22768 : ∀ i, 22760 ≤ i → i < 22768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22760) (count := 8) rfl

private theorem checked22752_22768 : ∀ i, 22752 ≤ i → i < 22768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22752_22760 checked22760_22768

set_option maxHeartbeats 2000000 in
private theorem checked22768_22776 : ∀ i, 22768 ≤ i → i < 22776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22776_22784 : ∀ i, 22776 ≤ i → i < 22784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22776) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked22784_22792 : ∀ i, 22784 ≤ i → i < 22792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22792_22800 : ∀ i, 22792 ≤ i → i < 22800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22792) (count := 8) rfl

private theorem checked22784_22800 : ∀ i, 22784 ≤ i → i < 22800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22784_22792 checked22792_22800

set_option maxHeartbeats 2000000 in
private theorem checked22800_22808 : ∀ i, 22800 ≤ i → i < 22808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22808_22816 : ∀ i, 22808 ≤ i → i < 22816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22808) (count := 8) rfl

private theorem checked22800_22816 : ∀ i, 22800 ≤ i → i < 22816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22800_22808 checked22808_22816

private theorem checked22784_22816 : ∀ i, 22784 ≤ i → i < 22816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22784_22800 checked22800_22816

set_option maxHeartbeats 2000000 in
private theorem checked22816_22824 : ∀ i, 22816 ≤ i → i < 22824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22824_22832 : ∀ i, 22824 ≤ i → i < 22832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22824) (count := 8) rfl

private theorem checked22816_22832 : ∀ i, 22816 ≤ i → i < 22832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22816_22824 checked22824_22832

set_option maxHeartbeats 2000000 in
private theorem checked22832_22840 : ∀ i, 22832 ≤ i → i < 22840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22840_22848 : ∀ i, 22840 ≤ i → i < 22848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22840) (count := 8) rfl

private theorem checked22832_22848 : ∀ i, 22832 ≤ i → i < 22848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22832_22840 checked22840_22848

private theorem checked22816_22848 : ∀ i, 22816 ≤ i → i < 22848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22816_22832 checked22832_22848

private theorem checked22784_22848 : ∀ i, 22784 ≤ i → i < 22848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22784_22816 checked22816_22848

set_option maxHeartbeats 2000000 in
private theorem checked22848_22856 : ∀ i, 22848 ≤ i → i < 22856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22856_22864 : ∀ i, 22856 ≤ i → i < 22864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22856) (count := 8) rfl

private theorem checked22848_22864 : ∀ i, 22848 ≤ i → i < 22864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22848_22856 checked22856_22864

set_option maxHeartbeats 2000000 in
private theorem checked22864_22872 : ∀ i, 22864 ≤ i → i < 22872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22872_22880 : ∀ i, 22872 ≤ i → i < 22880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22872) (count := 8) rfl

private theorem checked22864_22880 : ∀ i, 22864 ≤ i → i < 22880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22864_22872 checked22872_22880

private theorem checked22848_22880 : ∀ i, 22848 ≤ i → i < 22880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22848_22864 checked22864_22880

set_option maxHeartbeats 2000000 in
private theorem checked22880_22888 : ∀ i, 22880 ≤ i → i < 22888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22888_22896 : ∀ i, 22888 ≤ i → i < 22896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22888) (count := 8) rfl

private theorem checked22880_22896 : ∀ i, 22880 ≤ i → i < 22896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22880_22888 checked22888_22896

set_option maxHeartbeats 2000000 in
private theorem checked22896_22904 : ∀ i, 22896 ≤ i → i < 22904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22904_22912 : ∀ i, 22904 ≤ i → i < 22912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22904) (count := 8) rfl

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
  checkBlock_sound (start := 22912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22920_22928 : ∀ i, 22920 ≤ i → i < 22928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22920) (count := 8) rfl

private theorem checked22912_22928 : ∀ i, 22912 ≤ i → i < 22928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22912_22920 checked22920_22928

set_option maxHeartbeats 2000000 in
private theorem checked22928_22936 : ∀ i, 22928 ≤ i → i < 22936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22936_22944 : ∀ i, 22936 ≤ i → i < 22944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22936) (count := 8) rfl

private theorem checked22928_22944 : ∀ i, 22928 ≤ i → i < 22944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22928_22936 checked22936_22944

private theorem checked22912_22944 : ∀ i, 22912 ≤ i → i < 22944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22912_22928 checked22928_22944

set_option maxHeartbeats 2000000 in
private theorem checked22944_22952 : ∀ i, 22944 ≤ i → i < 22952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22952_22960 : ∀ i, 22952 ≤ i → i < 22960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22952) (count := 8) rfl

private theorem checked22944_22960 : ∀ i, 22944 ≤ i → i < 22960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22944_22952 checked22952_22960

set_option maxHeartbeats 2000000 in
private theorem checked22960_22968 : ∀ i, 22960 ≤ i → i < 22968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22968_22976 : ∀ i, 22968 ≤ i → i < 22976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22968) (count := 8) rfl

private theorem checked22960_22976 : ∀ i, 22960 ≤ i → i < 22976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22960_22968 checked22968_22976

private theorem checked22944_22976 : ∀ i, 22944 ≤ i → i < 22976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22944_22960 checked22960_22976

private theorem checked22912_22976 : ∀ i, 22912 ≤ i → i < 22976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22912_22944 checked22944_22976

set_option maxHeartbeats 2000000 in
private theorem checked22976_22984 : ∀ i, 22976 ≤ i → i < 22984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked22984_22992 : ∀ i, 22984 ≤ i → i < 22992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22984) (count := 8) rfl

private theorem checked22976_22992 : ∀ i, 22976 ≤ i → i < 22992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22976_22984 checked22984_22992

set_option maxHeartbeats 2000000 in
private theorem checked22992_23000 : ∀ i, 22992 ≤ i → i < 23000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23000_23008 : ∀ i, 23000 ≤ i → i < 23008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23000) (count := 8) rfl

private theorem checked22992_23008 : ∀ i, 22992 ≤ i → i < 23008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22992_23000 checked23000_23008

private theorem checked22976_23008 : ∀ i, 22976 ≤ i → i < 23008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22976_22992 checked22992_23008

set_option maxHeartbeats 2000000 in
private theorem checked23008_23016 : ∀ i, 23008 ≤ i → i < 23016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23016_23024 : ∀ i, 23016 ≤ i → i < 23024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23016) (count := 8) rfl

private theorem checked23008_23024 : ∀ i, 23008 ≤ i → i < 23024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23008_23016 checked23016_23024

set_option maxHeartbeats 2000000 in
private theorem checked23024_23032 : ∀ i, 23024 ≤ i → i < 23032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23032_23040 : ∀ i, 23032 ≤ i → i < 23040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23032) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked23040_23048 : ∀ i, 23040 ≤ i → i < 23048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23048_23056 : ∀ i, 23048 ≤ i → i < 23056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23048) (count := 8) rfl

private theorem checked23040_23056 : ∀ i, 23040 ≤ i → i < 23056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23040_23048 checked23048_23056

set_option maxHeartbeats 2000000 in
private theorem checked23056_23064 : ∀ i, 23056 ≤ i → i < 23064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23064_23072 : ∀ i, 23064 ≤ i → i < 23072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23064) (count := 8) rfl

private theorem checked23056_23072 : ∀ i, 23056 ≤ i → i < 23072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23056_23064 checked23064_23072

private theorem checked23040_23072 : ∀ i, 23040 ≤ i → i < 23072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23040_23056 checked23056_23072

set_option maxHeartbeats 2000000 in
private theorem checked23072_23080 : ∀ i, 23072 ≤ i → i < 23080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23080_23088 : ∀ i, 23080 ≤ i → i < 23088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23080) (count := 8) rfl

private theorem checked23072_23088 : ∀ i, 23072 ≤ i → i < 23088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23072_23080 checked23080_23088

set_option maxHeartbeats 2000000 in
private theorem checked23088_23096 : ∀ i, 23088 ≤ i → i < 23096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23096_23104 : ∀ i, 23096 ≤ i → i < 23104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23096) (count := 8) rfl

private theorem checked23088_23104 : ∀ i, 23088 ≤ i → i < 23104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23088_23096 checked23096_23104

private theorem checked23072_23104 : ∀ i, 23072 ≤ i → i < 23104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23072_23088 checked23088_23104

private theorem checked23040_23104 : ∀ i, 23040 ≤ i → i < 23104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23040_23072 checked23072_23104

set_option maxHeartbeats 2000000 in
private theorem checked23104_23112 : ∀ i, 23104 ≤ i → i < 23112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23112_23120 : ∀ i, 23112 ≤ i → i < 23120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23112) (count := 8) rfl

private theorem checked23104_23120 : ∀ i, 23104 ≤ i → i < 23120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23104_23112 checked23112_23120

set_option maxHeartbeats 2000000 in
private theorem checked23120_23128 : ∀ i, 23120 ≤ i → i < 23128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23128_23136 : ∀ i, 23128 ≤ i → i < 23136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23128) (count := 8) rfl

private theorem checked23120_23136 : ∀ i, 23120 ≤ i → i < 23136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23120_23128 checked23128_23136

private theorem checked23104_23136 : ∀ i, 23104 ≤ i → i < 23136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23104_23120 checked23120_23136

set_option maxHeartbeats 2000000 in
private theorem checked23136_23144 : ∀ i, 23136 ≤ i → i < 23144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23144_23152 : ∀ i, 23144 ≤ i → i < 23152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23144) (count := 8) rfl

private theorem checked23136_23152 : ∀ i, 23136 ≤ i → i < 23152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23136_23144 checked23144_23152

set_option maxHeartbeats 2000000 in
private theorem checked23152_23160 : ∀ i, 23152 ≤ i → i < 23160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23160_23168 : ∀ i, 23160 ≤ i → i < 23168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23160) (count := 8) rfl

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
  checkBlock_sound (start := 23168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23176_23184 : ∀ i, 23176 ≤ i → i < 23184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23176) (count := 8) rfl

private theorem checked23168_23184 : ∀ i, 23168 ≤ i → i < 23184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23168_23176 checked23176_23184

set_option maxHeartbeats 2000000 in
private theorem checked23184_23192 : ∀ i, 23184 ≤ i → i < 23192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23192_23200 : ∀ i, 23192 ≤ i → i < 23200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23192) (count := 8) rfl

private theorem checked23184_23200 : ∀ i, 23184 ≤ i → i < 23200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23184_23192 checked23192_23200

private theorem checked23168_23200 : ∀ i, 23168 ≤ i → i < 23200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23168_23184 checked23184_23200

set_option maxHeartbeats 2000000 in
private theorem checked23200_23208 : ∀ i, 23200 ≤ i → i < 23208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23208_23216 : ∀ i, 23208 ≤ i → i < 23216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23208) (count := 8) rfl

private theorem checked23200_23216 : ∀ i, 23200 ≤ i → i < 23216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23200_23208 checked23208_23216

set_option maxHeartbeats 2000000 in
private theorem checked23216_23224 : ∀ i, 23216 ≤ i → i < 23224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23224_23232 : ∀ i, 23224 ≤ i → i < 23232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23224) (count := 8) rfl

private theorem checked23216_23232 : ∀ i, 23216 ≤ i → i < 23232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23216_23224 checked23224_23232

private theorem checked23200_23232 : ∀ i, 23200 ≤ i → i < 23232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23200_23216 checked23216_23232

private theorem checked23168_23232 : ∀ i, 23168 ≤ i → i < 23232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23168_23200 checked23200_23232

set_option maxHeartbeats 2000000 in
private theorem checked23232_23240 : ∀ i, 23232 ≤ i → i < 23240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23240_23248 : ∀ i, 23240 ≤ i → i < 23248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23240) (count := 8) rfl

private theorem checked23232_23248 : ∀ i, 23232 ≤ i → i < 23248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23232_23240 checked23240_23248

set_option maxHeartbeats 2000000 in
private theorem checked23248_23256 : ∀ i, 23248 ≤ i → i < 23256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23256_23264 : ∀ i, 23256 ≤ i → i < 23264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23256) (count := 8) rfl

private theorem checked23248_23264 : ∀ i, 23248 ≤ i → i < 23264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23248_23256 checked23256_23264

private theorem checked23232_23264 : ∀ i, 23232 ≤ i → i < 23264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23232_23248 checked23248_23264

set_option maxHeartbeats 2000000 in
private theorem checked23264_23272 : ∀ i, 23264 ≤ i → i < 23272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23272_23280 : ∀ i, 23272 ≤ i → i < 23280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23272) (count := 8) rfl

private theorem checked23264_23280 : ∀ i, 23264 ≤ i → i < 23280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23264_23272 checked23272_23280

set_option maxHeartbeats 2000000 in
private theorem checked23280_23288 : ∀ i, 23280 ≤ i → i < 23288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23288_23296 : ∀ i, 23288 ≤ i → i < 23296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23288) (count := 8) rfl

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

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked23296_23304 : ∀ i, 23296 ≤ i → i < 23304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23304_23312 : ∀ i, 23304 ≤ i → i < 23312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23304) (count := 8) rfl

private theorem checked23296_23312 : ∀ i, 23296 ≤ i → i < 23312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23296_23304 checked23304_23312

set_option maxHeartbeats 2000000 in
private theorem checked23312_23320 : ∀ i, 23312 ≤ i → i < 23320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23320_23328 : ∀ i, 23320 ≤ i → i < 23328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23320) (count := 8) rfl

private theorem checked23312_23328 : ∀ i, 23312 ≤ i → i < 23328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23312_23320 checked23320_23328

private theorem checked23296_23328 : ∀ i, 23296 ≤ i → i < 23328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23296_23312 checked23312_23328

set_option maxHeartbeats 2000000 in
private theorem checked23328_23336 : ∀ i, 23328 ≤ i → i < 23336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23336_23344 : ∀ i, 23336 ≤ i → i < 23344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23336) (count := 8) rfl

private theorem checked23328_23344 : ∀ i, 23328 ≤ i → i < 23344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23328_23336 checked23336_23344

set_option maxHeartbeats 2000000 in
private theorem checked23344_23352 : ∀ i, 23344 ≤ i → i < 23352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23352_23360 : ∀ i, 23352 ≤ i → i < 23360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23352) (count := 8) rfl

private theorem checked23344_23360 : ∀ i, 23344 ≤ i → i < 23360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23344_23352 checked23352_23360

private theorem checked23328_23360 : ∀ i, 23328 ≤ i → i < 23360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23328_23344 checked23344_23360

private theorem checked23296_23360 : ∀ i, 23296 ≤ i → i < 23360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23296_23328 checked23328_23360

set_option maxHeartbeats 2000000 in
private theorem checked23360_23368 : ∀ i, 23360 ≤ i → i < 23368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23368_23376 : ∀ i, 23368 ≤ i → i < 23376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23368) (count := 8) rfl

private theorem checked23360_23376 : ∀ i, 23360 ≤ i → i < 23376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23360_23368 checked23368_23376

set_option maxHeartbeats 2000000 in
private theorem checked23376_23384 : ∀ i, 23376 ≤ i → i < 23384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23384_23392 : ∀ i, 23384 ≤ i → i < 23392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23384) (count := 8) rfl

private theorem checked23376_23392 : ∀ i, 23376 ≤ i → i < 23392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23376_23384 checked23384_23392

private theorem checked23360_23392 : ∀ i, 23360 ≤ i → i < 23392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23360_23376 checked23376_23392

set_option maxHeartbeats 2000000 in
private theorem checked23392_23400 : ∀ i, 23392 ≤ i → i < 23400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23400_23408 : ∀ i, 23400 ≤ i → i < 23408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23400) (count := 8) rfl

private theorem checked23392_23408 : ∀ i, 23392 ≤ i → i < 23408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23392_23400 checked23400_23408

set_option maxHeartbeats 2000000 in
private theorem checked23408_23416 : ∀ i, 23408 ≤ i → i < 23416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23416_23424 : ∀ i, 23416 ≤ i → i < 23424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23416) (count := 8) rfl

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
  checkBlock_sound (start := 23424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23432_23440 : ∀ i, 23432 ≤ i → i < 23440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23432) (count := 8) rfl

private theorem checked23424_23440 : ∀ i, 23424 ≤ i → i < 23440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23424_23432 checked23432_23440

set_option maxHeartbeats 2000000 in
private theorem checked23440_23448 : ∀ i, 23440 ≤ i → i < 23448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23448_23456 : ∀ i, 23448 ≤ i → i < 23456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23448) (count := 8) rfl

private theorem checked23440_23456 : ∀ i, 23440 ≤ i → i < 23456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23440_23448 checked23448_23456

private theorem checked23424_23456 : ∀ i, 23424 ≤ i → i < 23456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23424_23440 checked23440_23456

set_option maxHeartbeats 2000000 in
private theorem checked23456_23464 : ∀ i, 23456 ≤ i → i < 23464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23464_23472 : ∀ i, 23464 ≤ i → i < 23472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23464) (count := 8) rfl

private theorem checked23456_23472 : ∀ i, 23456 ≤ i → i < 23472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23456_23464 checked23464_23472

set_option maxHeartbeats 2000000 in
private theorem checked23472_23480 : ∀ i, 23472 ≤ i → i < 23480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23480_23488 : ∀ i, 23480 ≤ i → i < 23488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23480) (count := 8) rfl

private theorem checked23472_23488 : ∀ i, 23472 ≤ i → i < 23488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23472_23480 checked23480_23488

private theorem checked23456_23488 : ∀ i, 23456 ≤ i → i < 23488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23456_23472 checked23472_23488

private theorem checked23424_23488 : ∀ i, 23424 ≤ i → i < 23488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23424_23456 checked23456_23488

set_option maxHeartbeats 2000000 in
private theorem checked23488_23496 : ∀ i, 23488 ≤ i → i < 23496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23496_23504 : ∀ i, 23496 ≤ i → i < 23504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23496) (count := 8) rfl

private theorem checked23488_23504 : ∀ i, 23488 ≤ i → i < 23504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23488_23496 checked23496_23504

set_option maxHeartbeats 2000000 in
private theorem checked23504_23512 : ∀ i, 23504 ≤ i → i < 23512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23512_23520 : ∀ i, 23512 ≤ i → i < 23520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23512) (count := 8) rfl

private theorem checked23504_23520 : ∀ i, 23504 ≤ i → i < 23520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23504_23512 checked23512_23520

private theorem checked23488_23520 : ∀ i, 23488 ≤ i → i < 23520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23488_23504 checked23504_23520

set_option maxHeartbeats 2000000 in
private theorem checked23520_23528 : ∀ i, 23520 ≤ i → i < 23528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23528_23536 : ∀ i, 23528 ≤ i → i < 23536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23528) (count := 8) rfl

private theorem checked23520_23536 : ∀ i, 23520 ≤ i → i < 23536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23520_23528 checked23528_23536

set_option maxHeartbeats 2000000 in
private theorem checked23536_23544 : ∀ i, 23536 ≤ i → i < 23544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23544_23552 : ∀ i, 23544 ≤ i → i < 23552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23544) (count := 8) rfl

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

namespace Part23552

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked23552_23560 : ∀ i, 23552 ≤ i → i < 23560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23560_23568 : ∀ i, 23560 ≤ i → i < 23568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23560) (count := 8) rfl

private theorem checked23552_23568 : ∀ i, 23552 ≤ i → i < 23568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23552_23560 checked23560_23568

set_option maxHeartbeats 2000000 in
private theorem checked23568_23576 : ∀ i, 23568 ≤ i → i < 23576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23576_23584 : ∀ i, 23576 ≤ i → i < 23584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23576) (count := 8) rfl

private theorem checked23568_23584 : ∀ i, 23568 ≤ i → i < 23584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23568_23576 checked23576_23584

private theorem checked23552_23584 : ∀ i, 23552 ≤ i → i < 23584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23552_23568 checked23568_23584

set_option maxHeartbeats 2000000 in
private theorem checked23584_23592 : ∀ i, 23584 ≤ i → i < 23592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23592_23600 : ∀ i, 23592 ≤ i → i < 23600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23592) (count := 8) rfl

private theorem checked23584_23600 : ∀ i, 23584 ≤ i → i < 23600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23584_23592 checked23592_23600

set_option maxHeartbeats 2000000 in
private theorem checked23600_23608 : ∀ i, 23600 ≤ i → i < 23608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23608_23616 : ∀ i, 23608 ≤ i → i < 23616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23608) (count := 8) rfl

private theorem checked23600_23616 : ∀ i, 23600 ≤ i → i < 23616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23600_23608 checked23608_23616

private theorem checked23584_23616 : ∀ i, 23584 ≤ i → i < 23616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23584_23600 checked23600_23616

private theorem checked23552_23616 : ∀ i, 23552 ≤ i → i < 23616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23552_23584 checked23584_23616

set_option maxHeartbeats 2000000 in
private theorem checked23616_23624 : ∀ i, 23616 ≤ i → i < 23624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23624_23632 : ∀ i, 23624 ≤ i → i < 23632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23624) (count := 8) rfl

private theorem checked23616_23632 : ∀ i, 23616 ≤ i → i < 23632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23616_23624 checked23624_23632

set_option maxHeartbeats 2000000 in
private theorem checked23632_23640 : ∀ i, 23632 ≤ i → i < 23640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23640_23648 : ∀ i, 23640 ≤ i → i < 23648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23640) (count := 8) rfl

private theorem checked23632_23648 : ∀ i, 23632 ≤ i → i < 23648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23632_23640 checked23640_23648

private theorem checked23616_23648 : ∀ i, 23616 ≤ i → i < 23648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23616_23632 checked23632_23648

set_option maxHeartbeats 2000000 in
private theorem checked23648_23656 : ∀ i, 23648 ≤ i → i < 23656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23656_23664 : ∀ i, 23656 ≤ i → i < 23664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23656) (count := 8) rfl

private theorem checked23648_23664 : ∀ i, 23648 ≤ i → i < 23664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23648_23656 checked23656_23664

set_option maxHeartbeats 2000000 in
private theorem checked23664_23672 : ∀ i, 23664 ≤ i → i < 23672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23672_23680 : ∀ i, 23672 ≤ i → i < 23680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23672) (count := 8) rfl

private theorem checked23664_23680 : ∀ i, 23664 ≤ i → i < 23680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23664_23672 checked23672_23680

private theorem checked23648_23680 : ∀ i, 23648 ≤ i → i < 23680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23648_23664 checked23664_23680

private theorem checked23616_23680 : ∀ i, 23616 ≤ i → i < 23680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23616_23648 checked23648_23680

private theorem checked23552_23680 : ∀ i, 23552 ≤ i → i < 23680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23552_23616 checked23616_23680

set_option maxHeartbeats 2000000 in
private theorem checked23680_23688 : ∀ i, 23680 ≤ i → i < 23688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23688_23696 : ∀ i, 23688 ≤ i → i < 23696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23688) (count := 8) rfl

private theorem checked23680_23696 : ∀ i, 23680 ≤ i → i < 23696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23680_23688 checked23688_23696

set_option maxHeartbeats 2000000 in
private theorem checked23696_23704 : ∀ i, 23696 ≤ i → i < 23704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23704_23712 : ∀ i, 23704 ≤ i → i < 23712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23704) (count := 8) rfl

private theorem checked23696_23712 : ∀ i, 23696 ≤ i → i < 23712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23696_23704 checked23704_23712

private theorem checked23680_23712 : ∀ i, 23680 ≤ i → i < 23712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23680_23696 checked23696_23712

set_option maxHeartbeats 2000000 in
private theorem checked23712_23720 : ∀ i, 23712 ≤ i → i < 23720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23720_23728 : ∀ i, 23720 ≤ i → i < 23728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23720) (count := 8) rfl

private theorem checked23712_23728 : ∀ i, 23712 ≤ i → i < 23728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23712_23720 checked23720_23728

set_option maxHeartbeats 2000000 in
private theorem checked23728_23736 : ∀ i, 23728 ≤ i → i < 23736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23736_23744 : ∀ i, 23736 ≤ i → i < 23744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23736) (count := 8) rfl

private theorem checked23728_23744 : ∀ i, 23728 ≤ i → i < 23744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23728_23736 checked23736_23744

private theorem checked23712_23744 : ∀ i, 23712 ≤ i → i < 23744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23712_23728 checked23728_23744

private theorem checked23680_23744 : ∀ i, 23680 ≤ i → i < 23744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23680_23712 checked23712_23744

set_option maxHeartbeats 2000000 in
private theorem checked23744_23752 : ∀ i, 23744 ≤ i → i < 23752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23752_23760 : ∀ i, 23752 ≤ i → i < 23760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23752) (count := 8) rfl

private theorem checked23744_23760 : ∀ i, 23744 ≤ i → i < 23760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23744_23752 checked23752_23760

set_option maxHeartbeats 2000000 in
private theorem checked23760_23768 : ∀ i, 23760 ≤ i → i < 23768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23768_23776 : ∀ i, 23768 ≤ i → i < 23776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23768) (count := 8) rfl

private theorem checked23760_23776 : ∀ i, 23760 ≤ i → i < 23776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23760_23768 checked23768_23776

private theorem checked23744_23776 : ∀ i, 23744 ≤ i → i < 23776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23744_23760 checked23760_23776

set_option maxHeartbeats 2000000 in
private theorem checked23776_23784 : ∀ i, 23776 ≤ i → i < 23784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23784_23792 : ∀ i, 23784 ≤ i → i < 23792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23784) (count := 8) rfl

private theorem checked23776_23792 : ∀ i, 23776 ≤ i → i < 23792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23776_23784 checked23784_23792

set_option maxHeartbeats 2000000 in
private theorem checked23792_23800 : ∀ i, 23792 ≤ i → i < 23800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23800_23808 : ∀ i, 23800 ≤ i → i < 23808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23800) (count := 8) rfl

private theorem checked23792_23808 : ∀ i, 23792 ≤ i → i < 23808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23792_23800 checked23800_23808

private theorem checked23776_23808 : ∀ i, 23776 ≤ i → i < 23808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23776_23792 checked23792_23808

private theorem checked23744_23808 : ∀ i, 23744 ≤ i → i < 23808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23744_23776 checked23776_23808

private theorem checked23680_23808 : ∀ i, 23680 ≤ i → i < 23808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23680_23744 checked23744_23808

private theorem checked23552_23808 : ∀ i, 23552 ≤ i → i < 23808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23552_23680 checked23680_23808

end Part23552

namespace Part23808

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked23808_23816 : ∀ i, 23808 ≤ i → i < 23816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23816_23824 : ∀ i, 23816 ≤ i → i < 23824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23816) (count := 8) rfl

private theorem checked23808_23824 : ∀ i, 23808 ≤ i → i < 23824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23808_23816 checked23816_23824

set_option maxHeartbeats 2000000 in
private theorem checked23824_23832 : ∀ i, 23824 ≤ i → i < 23832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23832_23840 : ∀ i, 23832 ≤ i → i < 23840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23832) (count := 8) rfl

private theorem checked23824_23840 : ∀ i, 23824 ≤ i → i < 23840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23824_23832 checked23832_23840

private theorem checked23808_23840 : ∀ i, 23808 ≤ i → i < 23840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23808_23824 checked23824_23840

set_option maxHeartbeats 2000000 in
private theorem checked23840_23848 : ∀ i, 23840 ≤ i → i < 23848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23848_23856 : ∀ i, 23848 ≤ i → i < 23856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23848) (count := 8) rfl

private theorem checked23840_23856 : ∀ i, 23840 ≤ i → i < 23856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23840_23848 checked23848_23856

set_option maxHeartbeats 2000000 in
private theorem checked23856_23864 : ∀ i, 23856 ≤ i → i < 23864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23864_23872 : ∀ i, 23864 ≤ i → i < 23872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23864) (count := 8) rfl

private theorem checked23856_23872 : ∀ i, 23856 ≤ i → i < 23872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23856_23864 checked23864_23872

private theorem checked23840_23872 : ∀ i, 23840 ≤ i → i < 23872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23840_23856 checked23856_23872

private theorem checked23808_23872 : ∀ i, 23808 ≤ i → i < 23872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23808_23840 checked23840_23872

set_option maxHeartbeats 2000000 in
private theorem checked23872_23880 : ∀ i, 23872 ≤ i → i < 23880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23880_23888 : ∀ i, 23880 ≤ i → i < 23888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23880) (count := 8) rfl

private theorem checked23872_23888 : ∀ i, 23872 ≤ i → i < 23888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23872_23880 checked23880_23888

set_option maxHeartbeats 2000000 in
private theorem checked23888_23896 : ∀ i, 23888 ≤ i → i < 23896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23896_23904 : ∀ i, 23896 ≤ i → i < 23904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23896) (count := 8) rfl

private theorem checked23888_23904 : ∀ i, 23888 ≤ i → i < 23904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23888_23896 checked23896_23904

private theorem checked23872_23904 : ∀ i, 23872 ≤ i → i < 23904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23872_23888 checked23888_23904

set_option maxHeartbeats 2000000 in
private theorem checked23904_23912 : ∀ i, 23904 ≤ i → i < 23912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23912_23920 : ∀ i, 23912 ≤ i → i < 23920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23912) (count := 8) rfl

private theorem checked23904_23920 : ∀ i, 23904 ≤ i → i < 23920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23904_23912 checked23912_23920

set_option maxHeartbeats 2000000 in
private theorem checked23920_23928 : ∀ i, 23920 ≤ i → i < 23928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23928_23936 : ∀ i, 23928 ≤ i → i < 23936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23928) (count := 8) rfl

private theorem checked23920_23936 : ∀ i, 23920 ≤ i → i < 23936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23920_23928 checked23928_23936

private theorem checked23904_23936 : ∀ i, 23904 ≤ i → i < 23936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23904_23920 checked23920_23936

private theorem checked23872_23936 : ∀ i, 23872 ≤ i → i < 23936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23872_23904 checked23904_23936

private theorem checked23808_23936 : ∀ i, 23808 ≤ i → i < 23936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23808_23872 checked23872_23936

set_option maxHeartbeats 2000000 in
private theorem checked23936_23944 : ∀ i, 23936 ≤ i → i < 23944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23944_23952 : ∀ i, 23944 ≤ i → i < 23952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23944) (count := 8) rfl

private theorem checked23936_23952 : ∀ i, 23936 ≤ i → i < 23952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23936_23944 checked23944_23952

set_option maxHeartbeats 2000000 in
private theorem checked23952_23960 : ∀ i, 23952 ≤ i → i < 23960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23960_23968 : ∀ i, 23960 ≤ i → i < 23968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23960) (count := 8) rfl

private theorem checked23952_23968 : ∀ i, 23952 ≤ i → i < 23968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23952_23960 checked23960_23968

private theorem checked23936_23968 : ∀ i, 23936 ≤ i → i < 23968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23936_23952 checked23952_23968

set_option maxHeartbeats 2000000 in
private theorem checked23968_23976 : ∀ i, 23968 ≤ i → i < 23976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23976_23984 : ∀ i, 23976 ≤ i → i < 23984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23976) (count := 8) rfl

private theorem checked23968_23984 : ∀ i, 23968 ≤ i → i < 23984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23968_23976 checked23976_23984

set_option maxHeartbeats 2000000 in
private theorem checked23984_23992 : ∀ i, 23984 ≤ i → i < 23992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked23992_24000 : ∀ i, 23992 ≤ i → i < 24000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23992) (count := 8) rfl

private theorem checked23984_24000 : ∀ i, 23984 ≤ i → i < 24000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23984_23992 checked23992_24000

private theorem checked23968_24000 : ∀ i, 23968 ≤ i → i < 24000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23968_23984 checked23984_24000

private theorem checked23936_24000 : ∀ i, 23936 ≤ i → i < 24000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23936_23968 checked23968_24000

set_option maxHeartbeats 2000000 in
private theorem checked24000_24008 : ∀ i, 24000 ≤ i → i < 24008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24008_24016 : ∀ i, 24008 ≤ i → i < 24016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24008) (count := 8) rfl

private theorem checked24000_24016 : ∀ i, 24000 ≤ i → i < 24016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24000_24008 checked24008_24016

set_option maxHeartbeats 2000000 in
private theorem checked24016_24024 : ∀ i, 24016 ≤ i → i < 24024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24024_24032 : ∀ i, 24024 ≤ i → i < 24032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24024) (count := 8) rfl

private theorem checked24016_24032 : ∀ i, 24016 ≤ i → i < 24032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24016_24024 checked24024_24032

private theorem checked24000_24032 : ∀ i, 24000 ≤ i → i < 24032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24000_24016 checked24016_24032

set_option maxHeartbeats 2000000 in
private theorem checked24032_24040 : ∀ i, 24032 ≤ i → i < 24040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24040_24048 : ∀ i, 24040 ≤ i → i < 24048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24040) (count := 8) rfl

private theorem checked24032_24048 : ∀ i, 24032 ≤ i → i < 24048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24032_24040 checked24040_24048

set_option maxHeartbeats 2000000 in
private theorem checked24048_24056 : ∀ i, 24048 ≤ i → i < 24056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24056_24064 : ∀ i, 24056 ≤ i → i < 24064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24056) (count := 8) rfl

private theorem checked24048_24064 : ∀ i, 24048 ≤ i → i < 24064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24048_24056 checked24056_24064

private theorem checked24032_24064 : ∀ i, 24032 ≤ i → i < 24064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24032_24048 checked24048_24064

private theorem checked24000_24064 : ∀ i, 24000 ≤ i → i < 24064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24000_24032 checked24032_24064

private theorem checked23936_24064 : ∀ i, 23936 ≤ i → i < 24064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23936_24000 checked24000_24064

private theorem checked23808_24064 : ∀ i, 23808 ≤ i → i < 24064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23808_23936 checked23936_24064

end Part23808

namespace Part24064

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked24064_24072 : ∀ i, 24064 ≤ i → i < 24072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24072_24080 : ∀ i, 24072 ≤ i → i < 24080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24072) (count := 8) rfl

private theorem checked24064_24080 : ∀ i, 24064 ≤ i → i < 24080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24064_24072 checked24072_24080

set_option maxHeartbeats 2000000 in
private theorem checked24080_24088 : ∀ i, 24080 ≤ i → i < 24088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24088_24096 : ∀ i, 24088 ≤ i → i < 24096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24088) (count := 8) rfl

private theorem checked24080_24096 : ∀ i, 24080 ≤ i → i < 24096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24080_24088 checked24088_24096

private theorem checked24064_24096 : ∀ i, 24064 ≤ i → i < 24096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24064_24080 checked24080_24096

set_option maxHeartbeats 2000000 in
private theorem checked24096_24104 : ∀ i, 24096 ≤ i → i < 24104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24104_24112 : ∀ i, 24104 ≤ i → i < 24112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24104) (count := 8) rfl

private theorem checked24096_24112 : ∀ i, 24096 ≤ i → i < 24112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24096_24104 checked24104_24112

set_option maxHeartbeats 2000000 in
private theorem checked24112_24120 : ∀ i, 24112 ≤ i → i < 24120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24120_24128 : ∀ i, 24120 ≤ i → i < 24128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24120) (count := 8) rfl

private theorem checked24112_24128 : ∀ i, 24112 ≤ i → i < 24128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24112_24120 checked24120_24128

private theorem checked24096_24128 : ∀ i, 24096 ≤ i → i < 24128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24096_24112 checked24112_24128

private theorem checked24064_24128 : ∀ i, 24064 ≤ i → i < 24128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24064_24096 checked24096_24128

set_option maxHeartbeats 2000000 in
private theorem checked24128_24136 : ∀ i, 24128 ≤ i → i < 24136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24136_24144 : ∀ i, 24136 ≤ i → i < 24144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24136) (count := 8) rfl

private theorem checked24128_24144 : ∀ i, 24128 ≤ i → i < 24144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24128_24136 checked24136_24144

set_option maxHeartbeats 2000000 in
private theorem checked24144_24152 : ∀ i, 24144 ≤ i → i < 24152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24152_24160 : ∀ i, 24152 ≤ i → i < 24160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24152) (count := 8) rfl

private theorem checked24144_24160 : ∀ i, 24144 ≤ i → i < 24160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24144_24152 checked24152_24160

private theorem checked24128_24160 : ∀ i, 24128 ≤ i → i < 24160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24128_24144 checked24144_24160

set_option maxHeartbeats 2000000 in
private theorem checked24160_24168 : ∀ i, 24160 ≤ i → i < 24168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24168_24176 : ∀ i, 24168 ≤ i → i < 24176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24168) (count := 8) rfl

private theorem checked24160_24176 : ∀ i, 24160 ≤ i → i < 24176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24160_24168 checked24168_24176

set_option maxHeartbeats 2000000 in
private theorem checked24176_24184 : ∀ i, 24176 ≤ i → i < 24184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24184_24192 : ∀ i, 24184 ≤ i → i < 24192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24184) (count := 8) rfl

private theorem checked24176_24192 : ∀ i, 24176 ≤ i → i < 24192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24176_24184 checked24184_24192

private theorem checked24160_24192 : ∀ i, 24160 ≤ i → i < 24192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24160_24176 checked24176_24192

private theorem checked24128_24192 : ∀ i, 24128 ≤ i → i < 24192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24128_24160 checked24160_24192

private theorem checked24064_24192 : ∀ i, 24064 ≤ i → i < 24192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24064_24128 checked24128_24192

set_option maxHeartbeats 2000000 in
private theorem checked24192_24200 : ∀ i, 24192 ≤ i → i < 24200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24200_24208 : ∀ i, 24200 ≤ i → i < 24208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24200) (count := 8) rfl

private theorem checked24192_24208 : ∀ i, 24192 ≤ i → i < 24208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24192_24200 checked24200_24208

set_option maxHeartbeats 2000000 in
private theorem checked24208_24216 : ∀ i, 24208 ≤ i → i < 24216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24216_24224 : ∀ i, 24216 ≤ i → i < 24224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24216) (count := 8) rfl

private theorem checked24208_24224 : ∀ i, 24208 ≤ i → i < 24224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24208_24216 checked24216_24224

private theorem checked24192_24224 : ∀ i, 24192 ≤ i → i < 24224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24192_24208 checked24208_24224

set_option maxHeartbeats 2000000 in
private theorem checked24224_24232 : ∀ i, 24224 ≤ i → i < 24232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24232_24240 : ∀ i, 24232 ≤ i → i < 24240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24232) (count := 8) rfl

private theorem checked24224_24240 : ∀ i, 24224 ≤ i → i < 24240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24224_24232 checked24232_24240

set_option maxHeartbeats 2000000 in
private theorem checked24240_24248 : ∀ i, 24240 ≤ i → i < 24248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24248_24256 : ∀ i, 24248 ≤ i → i < 24256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24248) (count := 8) rfl

private theorem checked24240_24256 : ∀ i, 24240 ≤ i → i < 24256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24240_24248 checked24248_24256

private theorem checked24224_24256 : ∀ i, 24224 ≤ i → i < 24256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24224_24240 checked24240_24256

private theorem checked24192_24256 : ∀ i, 24192 ≤ i → i < 24256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24192_24224 checked24224_24256

set_option maxHeartbeats 2000000 in
private theorem checked24256_24264 : ∀ i, 24256 ≤ i → i < 24264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24264_24272 : ∀ i, 24264 ≤ i → i < 24272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24264) (count := 8) rfl

private theorem checked24256_24272 : ∀ i, 24256 ≤ i → i < 24272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24256_24264 checked24264_24272

set_option maxHeartbeats 2000000 in
private theorem checked24272_24280 : ∀ i, 24272 ≤ i → i < 24280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24280_24288 : ∀ i, 24280 ≤ i → i < 24288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24280) (count := 8) rfl

private theorem checked24272_24288 : ∀ i, 24272 ≤ i → i < 24288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24272_24280 checked24280_24288

private theorem checked24256_24288 : ∀ i, 24256 ≤ i → i < 24288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24256_24272 checked24272_24288

set_option maxHeartbeats 2000000 in
private theorem checked24288_24296 : ∀ i, 24288 ≤ i → i < 24296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24296_24304 : ∀ i, 24296 ≤ i → i < 24304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24296) (count := 8) rfl

private theorem checked24288_24304 : ∀ i, 24288 ≤ i → i < 24304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24288_24296 checked24296_24304

set_option maxHeartbeats 2000000 in
private theorem checked24304_24312 : ∀ i, 24304 ≤ i → i < 24312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24312_24320 : ∀ i, 24312 ≤ i → i < 24320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24312) (count := 8) rfl

private theorem checked24304_24320 : ∀ i, 24304 ≤ i → i < 24320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24304_24312 checked24312_24320

private theorem checked24288_24320 : ∀ i, 24288 ≤ i → i < 24320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24288_24304 checked24304_24320

private theorem checked24256_24320 : ∀ i, 24256 ≤ i → i < 24320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24256_24288 checked24288_24320

private theorem checked24192_24320 : ∀ i, 24192 ≤ i → i < 24320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24192_24256 checked24256_24320

private theorem checked24064_24320 : ∀ i, 24064 ≤ i → i < 24320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24064_24192 checked24192_24320

end Part24064

namespace Part24320

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked24320_24328 : ∀ i, 24320 ≤ i → i < 24328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24328_24336 : ∀ i, 24328 ≤ i → i < 24336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24328) (count := 8) rfl

private theorem checked24320_24336 : ∀ i, 24320 ≤ i → i < 24336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24320_24328 checked24328_24336

set_option maxHeartbeats 2000000 in
private theorem checked24336_24344 : ∀ i, 24336 ≤ i → i < 24344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24344_24352 : ∀ i, 24344 ≤ i → i < 24352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24344) (count := 8) rfl

private theorem checked24336_24352 : ∀ i, 24336 ≤ i → i < 24352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24336_24344 checked24344_24352

private theorem checked24320_24352 : ∀ i, 24320 ≤ i → i < 24352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24320_24336 checked24336_24352

set_option maxHeartbeats 2000000 in
private theorem checked24352_24360 : ∀ i, 24352 ≤ i → i < 24360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24360_24368 : ∀ i, 24360 ≤ i → i < 24368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24360) (count := 8) rfl

private theorem checked24352_24368 : ∀ i, 24352 ≤ i → i < 24368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24352_24360 checked24360_24368

set_option maxHeartbeats 2000000 in
private theorem checked24368_24376 : ∀ i, 24368 ≤ i → i < 24376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24376_24384 : ∀ i, 24376 ≤ i → i < 24384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24376) (count := 8) rfl

private theorem checked24368_24384 : ∀ i, 24368 ≤ i → i < 24384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24368_24376 checked24376_24384

private theorem checked24352_24384 : ∀ i, 24352 ≤ i → i < 24384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24352_24368 checked24368_24384

private theorem checked24320_24384 : ∀ i, 24320 ≤ i → i < 24384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24320_24352 checked24352_24384

set_option maxHeartbeats 2000000 in
private theorem checked24384_24392 : ∀ i, 24384 ≤ i → i < 24392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24392_24400 : ∀ i, 24392 ≤ i → i < 24400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24392) (count := 8) rfl

private theorem checked24384_24400 : ∀ i, 24384 ≤ i → i < 24400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24384_24392 checked24392_24400

set_option maxHeartbeats 2000000 in
private theorem checked24400_24408 : ∀ i, 24400 ≤ i → i < 24408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24408_24416 : ∀ i, 24408 ≤ i → i < 24416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24408) (count := 8) rfl

private theorem checked24400_24416 : ∀ i, 24400 ≤ i → i < 24416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24400_24408 checked24408_24416

private theorem checked24384_24416 : ∀ i, 24384 ≤ i → i < 24416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24384_24400 checked24400_24416

set_option maxHeartbeats 2000000 in
private theorem checked24416_24424 : ∀ i, 24416 ≤ i → i < 24424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24424_24432 : ∀ i, 24424 ≤ i → i < 24432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24424) (count := 8) rfl

private theorem checked24416_24432 : ∀ i, 24416 ≤ i → i < 24432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24416_24424 checked24424_24432

set_option maxHeartbeats 2000000 in
private theorem checked24432_24440 : ∀ i, 24432 ≤ i → i < 24440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24440_24448 : ∀ i, 24440 ≤ i → i < 24448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24440) (count := 8) rfl

private theorem checked24432_24448 : ∀ i, 24432 ≤ i → i < 24448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24432_24440 checked24440_24448

private theorem checked24416_24448 : ∀ i, 24416 ≤ i → i < 24448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24416_24432 checked24432_24448

private theorem checked24384_24448 : ∀ i, 24384 ≤ i → i < 24448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24384_24416 checked24416_24448

private theorem checked24320_24448 : ∀ i, 24320 ≤ i → i < 24448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24320_24384 checked24384_24448

set_option maxHeartbeats 2000000 in
private theorem checked24448_24456 : ∀ i, 24448 ≤ i → i < 24456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24456_24464 : ∀ i, 24456 ≤ i → i < 24464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24456) (count := 8) rfl

private theorem checked24448_24464 : ∀ i, 24448 ≤ i → i < 24464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24448_24456 checked24456_24464

set_option maxHeartbeats 2000000 in
private theorem checked24464_24472 : ∀ i, 24464 ≤ i → i < 24472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24472_24480 : ∀ i, 24472 ≤ i → i < 24480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24472) (count := 8) rfl

private theorem checked24464_24480 : ∀ i, 24464 ≤ i → i < 24480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24464_24472 checked24472_24480

private theorem checked24448_24480 : ∀ i, 24448 ≤ i → i < 24480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24448_24464 checked24464_24480

set_option maxHeartbeats 2000000 in
private theorem checked24480_24488 : ∀ i, 24480 ≤ i → i < 24488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24488_24496 : ∀ i, 24488 ≤ i → i < 24496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24488) (count := 8) rfl

private theorem checked24480_24496 : ∀ i, 24480 ≤ i → i < 24496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24480_24488 checked24488_24496

set_option maxHeartbeats 2000000 in
private theorem checked24496_24504 : ∀ i, 24496 ≤ i → i < 24504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24504_24512 : ∀ i, 24504 ≤ i → i < 24512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24504) (count := 8) rfl

private theorem checked24496_24512 : ∀ i, 24496 ≤ i → i < 24512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24496_24504 checked24504_24512

private theorem checked24480_24512 : ∀ i, 24480 ≤ i → i < 24512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24480_24496 checked24496_24512

private theorem checked24448_24512 : ∀ i, 24448 ≤ i → i < 24512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24448_24480 checked24480_24512

set_option maxHeartbeats 2000000 in
private theorem checked24512_24520 : ∀ i, 24512 ≤ i → i < 24520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24520_24528 : ∀ i, 24520 ≤ i → i < 24528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24520) (count := 8) rfl

private theorem checked24512_24528 : ∀ i, 24512 ≤ i → i < 24528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24512_24520 checked24520_24528

set_option maxHeartbeats 2000000 in
private theorem checked24528_24536 : ∀ i, 24528 ≤ i → i < 24536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24536_24544 : ∀ i, 24536 ≤ i → i < 24544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24536) (count := 8) rfl

private theorem checked24528_24544 : ∀ i, 24528 ≤ i → i < 24544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24528_24536 checked24536_24544

private theorem checked24512_24544 : ∀ i, 24512 ≤ i → i < 24544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24512_24528 checked24528_24544

set_option maxHeartbeats 2000000 in
private theorem checked24544_24552 : ∀ i, 24544 ≤ i → i < 24552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24552_24560 : ∀ i, 24552 ≤ i → i < 24560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24552) (count := 8) rfl

private theorem checked24544_24560 : ∀ i, 24544 ≤ i → i < 24560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24544_24552 checked24552_24560

set_option maxHeartbeats 2000000 in
private theorem checked24560_24568 : ∀ i, 24560 ≤ i → i < 24568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24568_24576 : ∀ i, 24568 ≤ i → i < 24576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24568) (count := 8) rfl

private theorem checked24560_24576 : ∀ i, 24560 ≤ i → i < 24576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24560_24568 checked24568_24576

private theorem checked24544_24576 : ∀ i, 24544 ≤ i → i < 24576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24544_24560 checked24560_24576

private theorem checked24512_24576 : ∀ i, 24512 ≤ i → i < 24576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24512_24544 checked24544_24576

private theorem checked24448_24576 : ∀ i, 24448 ≤ i → i < 24576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24448_24512 checked24512_24576

private theorem checked24320_24576 : ∀ i, 24320 ≤ i → i < 24576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24320_24448 checked24448_24576

end Part24320

theorem checked (i : Nat) (lo : 22528 ≤ i) (hi : i < 24576) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split (replay_split Part22528.checked22528_22784
  Part22784.checked22784_23040)
  (replay_split Part23040.checked23040_23296
  Part23296.checked23296_23552))
  (replay_split (replay_split Part23552.checked23552_23808
  Part23808.checked23808_24064)
  (replay_split Part24064.checked24064_24320
  Part24320.checked24320_24576))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From22528
