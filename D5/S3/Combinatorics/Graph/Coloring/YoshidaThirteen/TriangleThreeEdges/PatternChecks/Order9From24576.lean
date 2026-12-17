/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order9From24576
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 24576 through 24912. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From24576

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part24576

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked24576_24584 : ∀ i, 24576 ≤ i → i < 24584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24576) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24584_24592 : ∀ i, 24584 ≤ i → i < 24592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24584) (count := 8) (by decide +kernel)

private theorem checked24576_24592 : ∀ i, 24576 ≤ i → i < 24592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24576_24584 checked24584_24592

set_option maxHeartbeats 2000000 in
private theorem checked24592_24600 : ∀ i, 24592 ≤ i → i < 24600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24592) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24600_24608 : ∀ i, 24600 ≤ i → i < 24608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24600) (count := 8) (by decide +kernel)

private theorem checked24592_24608 : ∀ i, 24592 ≤ i → i < 24608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24592_24600 checked24600_24608

private theorem checked24576_24608 : ∀ i, 24576 ≤ i → i < 24608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24576_24592 checked24592_24608

set_option maxHeartbeats 2000000 in
private theorem checked24608_24616 : ∀ i, 24608 ≤ i → i < 24616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24608) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24616_24624 : ∀ i, 24616 ≤ i → i < 24624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24616) (count := 8) (by decide +kernel)

private theorem checked24608_24624 : ∀ i, 24608 ≤ i → i < 24624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24608_24616 checked24616_24624

set_option maxHeartbeats 2000000 in
private theorem checked24624_24632 : ∀ i, 24624 ≤ i → i < 24632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24624) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24632_24640 : ∀ i, 24632 ≤ i → i < 24640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24632) (count := 8) (by decide +kernel)

private theorem checked24624_24640 : ∀ i, 24624 ≤ i → i < 24640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24624_24632 checked24632_24640

private theorem checked24608_24640 : ∀ i, 24608 ≤ i → i < 24640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24608_24624 checked24624_24640

private theorem checked24576_24640 : ∀ i, 24576 ≤ i → i < 24640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24576_24608 checked24608_24640

set_option maxHeartbeats 2000000 in
private theorem checked24640_24648 : ∀ i, 24640 ≤ i → i < 24648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24640) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24648_24656 : ∀ i, 24648 ≤ i → i < 24656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24648) (count := 8) (by decide +kernel)

private theorem checked24640_24656 : ∀ i, 24640 ≤ i → i < 24656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24640_24648 checked24648_24656

set_option maxHeartbeats 2000000 in
private theorem checked24656_24664 : ∀ i, 24656 ≤ i → i < 24664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24656) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24664_24672 : ∀ i, 24664 ≤ i → i < 24672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24664) (count := 8) (by decide +kernel)

private theorem checked24656_24672 : ∀ i, 24656 ≤ i → i < 24672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24656_24664 checked24664_24672

private theorem checked24640_24672 : ∀ i, 24640 ≤ i → i < 24672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24640_24656 checked24656_24672

set_option maxHeartbeats 2000000 in
private theorem checked24672_24680 : ∀ i, 24672 ≤ i → i < 24680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24672) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24680_24688 : ∀ i, 24680 ≤ i → i < 24688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24680) (count := 8) (by decide +kernel)

private theorem checked24672_24688 : ∀ i, 24672 ≤ i → i < 24688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24672_24680 checked24680_24688

set_option maxHeartbeats 2000000 in
private theorem checked24688_24696 : ∀ i, 24688 ≤ i → i < 24696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24688) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24696_24704 : ∀ i, 24696 ≤ i → i < 24704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24696) (count := 8) (by decide +kernel)

private theorem checked24688_24704 : ∀ i, 24688 ≤ i → i < 24704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24688_24696 checked24696_24704

private theorem checked24672_24704 : ∀ i, 24672 ≤ i → i < 24704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24672_24688 checked24688_24704

private theorem checked24640_24704 : ∀ i, 24640 ≤ i → i < 24704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24640_24672 checked24672_24704

private theorem checked24576_24704 : ∀ i, 24576 ≤ i → i < 24704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24576_24640 checked24640_24704

set_option maxHeartbeats 2000000 in
private theorem checked24704_24712 : ∀ i, 24704 ≤ i → i < 24712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24704) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24712_24720 : ∀ i, 24712 ≤ i → i < 24720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24712) (count := 8) (by decide +kernel)

private theorem checked24704_24720 : ∀ i, 24704 ≤ i → i < 24720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24704_24712 checked24712_24720

set_option maxHeartbeats 2000000 in
private theorem checked24720_24728 : ∀ i, 24720 ≤ i → i < 24728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24720) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24728_24736 : ∀ i, 24728 ≤ i → i < 24736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24728) (count := 8) (by decide +kernel)

private theorem checked24720_24736 : ∀ i, 24720 ≤ i → i < 24736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24720_24728 checked24728_24736

private theorem checked24704_24736 : ∀ i, 24704 ≤ i → i < 24736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24704_24720 checked24720_24736

set_option maxHeartbeats 2000000 in
private theorem checked24736_24744 : ∀ i, 24736 ≤ i → i < 24744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24736) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24744_24752 : ∀ i, 24744 ≤ i → i < 24752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24744) (count := 8) (by decide +kernel)

private theorem checked24736_24752 : ∀ i, 24736 ≤ i → i < 24752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24736_24744 checked24744_24752

set_option maxHeartbeats 2000000 in
private theorem checked24752_24760 : ∀ i, 24752 ≤ i → i < 24760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24752) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24760_24768 : ∀ i, 24760 ≤ i → i < 24768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24760) (count := 8) (by decide +kernel)

private theorem checked24752_24768 : ∀ i, 24752 ≤ i → i < 24768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24752_24760 checked24760_24768

private theorem checked24736_24768 : ∀ i, 24736 ≤ i → i < 24768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24736_24752 checked24752_24768

private theorem checked24704_24768 : ∀ i, 24704 ≤ i → i < 24768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24704_24736 checked24736_24768

set_option maxHeartbeats 2000000 in
private theorem checked24768_24776 : ∀ i, 24768 ≤ i → i < 24776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24768) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24776_24784 : ∀ i, 24776 ≤ i → i < 24784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24776) (count := 8) (by decide +kernel)

private theorem checked24768_24784 : ∀ i, 24768 ≤ i → i < 24784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24768_24776 checked24776_24784

set_option maxHeartbeats 2000000 in
private theorem checked24784_24792 : ∀ i, 24784 ≤ i → i < 24792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24784) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24792_24800 : ∀ i, 24792 ≤ i → i < 24800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24792) (count := 8) (by decide +kernel)

private theorem checked24784_24800 : ∀ i, 24784 ≤ i → i < 24800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24784_24792 checked24792_24800

private theorem checked24768_24800 : ∀ i, 24768 ≤ i → i < 24800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24768_24784 checked24784_24800

set_option maxHeartbeats 2000000 in
private theorem checked24800_24808 : ∀ i, 24800 ≤ i → i < 24808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24800) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24808_24816 : ∀ i, 24808 ≤ i → i < 24816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24808) (count := 8) (by decide +kernel)

private theorem checked24800_24816 : ∀ i, 24800 ≤ i → i < 24816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24800_24808 checked24808_24816

set_option maxHeartbeats 2000000 in
private theorem checked24816_24824 : ∀ i, 24816 ≤ i → i < 24824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24816) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24824_24832 : ∀ i, 24824 ≤ i → i < 24832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24824) (count := 8) (by decide +kernel)

private theorem checked24816_24832 : ∀ i, 24816 ≤ i → i < 24832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24816_24824 checked24824_24832

private theorem checked24800_24832 : ∀ i, 24800 ≤ i → i < 24832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24800_24816 checked24816_24832

private theorem checked24768_24832 : ∀ i, 24768 ≤ i → i < 24832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24768_24800 checked24800_24832

private theorem checked24704_24832 : ∀ i, 24704 ≤ i → i < 24832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24704_24768 checked24768_24832

private theorem checked24576_24832 : ∀ i, 24576 ≤ i → i < 24832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24576_24704 checked24704_24832

end Part24576

namespace Part24832

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked24832_24840 : ∀ i, 24832 ≤ i → i < 24840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24832) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24840_24848 : ∀ i, 24840 ≤ i → i < 24848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24840) (count := 8) (by decide +kernel)

private theorem checked24832_24848 : ∀ i, 24832 ≤ i → i < 24848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24832_24840 checked24840_24848

set_option maxHeartbeats 2000000 in
private theorem checked24848_24856 : ∀ i, 24848 ≤ i → i < 24856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24848) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24856_24864 : ∀ i, 24856 ≤ i → i < 24864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24864_24872 : ∀ i, 24864 ≤ i → i < 24872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24864) (count := 8) (by decide +kernel)

private theorem checked24856_24872 : ∀ i, 24856 ≤ i → i < 24872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24856_24864 checked24864_24872

private theorem checked24848_24872 : ∀ i, 24848 ≤ i → i < 24872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24848_24856 checked24856_24872

private theorem checked24832_24872 : ∀ i, 24832 ≤ i → i < 24872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24832_24848 checked24848_24872

set_option maxHeartbeats 2000000 in
private theorem checked24872_24880 : ∀ i, 24872 ≤ i → i < 24880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24880_24888 : ∀ i, 24880 ≤ i → i < 24888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24880) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24888_24896 : ∀ i, 24888 ≤ i → i < 24896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24888) (count := 8) (by decide +kernel)

private theorem checked24880_24896 : ∀ i, 24880 ≤ i → i < 24896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24880_24888 checked24888_24896

private theorem checked24872_24896 : ∀ i, 24872 ≤ i → i < 24896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24872_24880 checked24880_24896

set_option maxHeartbeats 2000000 in
private theorem checked24896_24904 : ∀ i, 24896 ≤ i → i < 24904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24896) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24904_24912 : ∀ i, 24904 ≤ i → i < 24912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24912_24913 : ∀ i, 24912 ≤ i → i < 24913 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24912) (count := 1) (by decide +kernel)

private theorem checked24904_24913 : ∀ i, 24904 ≤ i → i < 24913 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24904_24912 checked24912_24913

private theorem checked24896_24913 : ∀ i, 24896 ≤ i → i < 24913 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24896_24904 checked24904_24913

private theorem checked24872_24913 : ∀ i, 24872 ≤ i → i < 24913 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24872_24896 checked24896_24913

private theorem checked24832_24913 : ∀ i, 24832 ≤ i → i < 24913 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24832_24872 checked24872_24913

end Part24832

theorem checked (i : Nat) (lo : 24576 ≤ i) (hi : i < 24913) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split Part24576.checked24576_24832
  Part24832.checked24832_24913) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From24576
