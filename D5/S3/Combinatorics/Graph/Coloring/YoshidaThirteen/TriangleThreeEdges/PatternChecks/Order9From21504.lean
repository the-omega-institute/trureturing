/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order9From21504
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 21504 through 22527. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From21504

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part21504

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked21504_21512 : ∀ i, 21504 ≤ i → i < 21512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21512_21520 : ∀ i, 21512 ≤ i → i < 21520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21512) (count := 8) (by decide +kernel)

private theorem checked21504_21520 : ∀ i, 21504 ≤ i → i < 21520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21504_21512 checked21512_21520

set_option maxHeartbeats 2000000 in
private theorem checked21520_21528 : ∀ i, 21520 ≤ i → i < 21528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21528_21536 : ∀ i, 21528 ≤ i → i < 21536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21528) (count := 8) (by decide +kernel)

private theorem checked21520_21536 : ∀ i, 21520 ≤ i → i < 21536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21520_21528 checked21528_21536

private theorem checked21504_21536 : ∀ i, 21504 ≤ i → i < 21536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21504_21520 checked21520_21536

set_option maxHeartbeats 2000000 in
private theorem checked21536_21544 : ∀ i, 21536 ≤ i → i < 21544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21544_21552 : ∀ i, 21544 ≤ i → i < 21552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21544) (count := 8) (by decide +kernel)

private theorem checked21536_21552 : ∀ i, 21536 ≤ i → i < 21552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21536_21544 checked21544_21552

set_option maxHeartbeats 2000000 in
private theorem checked21552_21560 : ∀ i, 21552 ≤ i → i < 21560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21560_21568 : ∀ i, 21560 ≤ i → i < 21568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21560) (count := 8) (by decide +kernel)

private theorem checked21552_21568 : ∀ i, 21552 ≤ i → i < 21568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21552_21560 checked21560_21568

private theorem checked21536_21568 : ∀ i, 21536 ≤ i → i < 21568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21536_21552 checked21552_21568

private theorem checked21504_21568 : ∀ i, 21504 ≤ i → i < 21568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21504_21536 checked21536_21568

set_option maxHeartbeats 2000000 in
private theorem checked21568_21576 : ∀ i, 21568 ≤ i → i < 21576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21576_21584 : ∀ i, 21576 ≤ i → i < 21584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21576) (count := 8) (by decide +kernel)

private theorem checked21568_21584 : ∀ i, 21568 ≤ i → i < 21584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21568_21576 checked21576_21584

set_option maxHeartbeats 2000000 in
private theorem checked21584_21592 : ∀ i, 21584 ≤ i → i < 21592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21592_21600 : ∀ i, 21592 ≤ i → i < 21600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21592) (count := 8) (by decide +kernel)

private theorem checked21584_21600 : ∀ i, 21584 ≤ i → i < 21600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21584_21592 checked21592_21600

private theorem checked21568_21600 : ∀ i, 21568 ≤ i → i < 21600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21568_21584 checked21584_21600

set_option maxHeartbeats 2000000 in
private theorem checked21600_21608 : ∀ i, 21600 ≤ i → i < 21608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21608_21616 : ∀ i, 21608 ≤ i → i < 21616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21608) (count := 8) (by decide +kernel)

private theorem checked21600_21616 : ∀ i, 21600 ≤ i → i < 21616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21600_21608 checked21608_21616

set_option maxHeartbeats 2000000 in
private theorem checked21616_21624 : ∀ i, 21616 ≤ i → i < 21624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21624_21632 : ∀ i, 21624 ≤ i → i < 21632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21624) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 21632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21640_21648 : ∀ i, 21640 ≤ i → i < 21648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21640) (count := 8) (by decide +kernel)

private theorem checked21632_21648 : ∀ i, 21632 ≤ i → i < 21648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21632_21640 checked21640_21648

set_option maxHeartbeats 2000000 in
private theorem checked21648_21656 : ∀ i, 21648 ≤ i → i < 21656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21656_21664 : ∀ i, 21656 ≤ i → i < 21664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21656) (count := 8) (by decide +kernel)

private theorem checked21648_21664 : ∀ i, 21648 ≤ i → i < 21664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21648_21656 checked21656_21664

private theorem checked21632_21664 : ∀ i, 21632 ≤ i → i < 21664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21632_21648 checked21648_21664

set_option maxHeartbeats 2000000 in
private theorem checked21664_21672 : ∀ i, 21664 ≤ i → i < 21672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21672_21680 : ∀ i, 21672 ≤ i → i < 21680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21672) (count := 8) (by decide +kernel)

private theorem checked21664_21680 : ∀ i, 21664 ≤ i → i < 21680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21664_21672 checked21672_21680

set_option maxHeartbeats 2000000 in
private theorem checked21680_21688 : ∀ i, 21680 ≤ i → i < 21688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21688_21696 : ∀ i, 21688 ≤ i → i < 21696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21688) (count := 8) (by decide +kernel)

private theorem checked21680_21696 : ∀ i, 21680 ≤ i → i < 21696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21680_21688 checked21688_21696

private theorem checked21664_21696 : ∀ i, 21664 ≤ i → i < 21696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21664_21680 checked21680_21696

private theorem checked21632_21696 : ∀ i, 21632 ≤ i → i < 21696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21632_21664 checked21664_21696

set_option maxHeartbeats 2000000 in
private theorem checked21696_21704 : ∀ i, 21696 ≤ i → i < 21704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21704_21712 : ∀ i, 21704 ≤ i → i < 21712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21704) (count := 8) (by decide +kernel)

private theorem checked21696_21712 : ∀ i, 21696 ≤ i → i < 21712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21696_21704 checked21704_21712

set_option maxHeartbeats 2000000 in
private theorem checked21712_21720 : ∀ i, 21712 ≤ i → i < 21720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21720_21728 : ∀ i, 21720 ≤ i → i < 21728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21720) (count := 8) (by decide +kernel)

private theorem checked21712_21728 : ∀ i, 21712 ≤ i → i < 21728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21712_21720 checked21720_21728

private theorem checked21696_21728 : ∀ i, 21696 ≤ i → i < 21728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21696_21712 checked21712_21728

set_option maxHeartbeats 2000000 in
private theorem checked21728_21736 : ∀ i, 21728 ≤ i → i < 21736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21736_21744 : ∀ i, 21736 ≤ i → i < 21744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21736) (count := 8) (by decide +kernel)

private theorem checked21728_21744 : ∀ i, 21728 ≤ i → i < 21744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21728_21736 checked21736_21744

set_option maxHeartbeats 2000000 in
private theorem checked21744_21752 : ∀ i, 21744 ≤ i → i < 21752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21752_21760 : ∀ i, 21752 ≤ i → i < 21760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21752) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked21760_21768 : ∀ i, 21760 ≤ i → i < 21768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21768_21776 : ∀ i, 21768 ≤ i → i < 21776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21768) (count := 8) (by decide +kernel)

private theorem checked21760_21776 : ∀ i, 21760 ≤ i → i < 21776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21760_21768 checked21768_21776

set_option maxHeartbeats 2000000 in
private theorem checked21776_21784 : ∀ i, 21776 ≤ i → i < 21784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21784_21792 : ∀ i, 21784 ≤ i → i < 21792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21784) (count := 8) (by decide +kernel)

private theorem checked21776_21792 : ∀ i, 21776 ≤ i → i < 21792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21776_21784 checked21784_21792

private theorem checked21760_21792 : ∀ i, 21760 ≤ i → i < 21792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21760_21776 checked21776_21792

set_option maxHeartbeats 2000000 in
private theorem checked21792_21800 : ∀ i, 21792 ≤ i → i < 21800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21800_21808 : ∀ i, 21800 ≤ i → i < 21808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21800) (count := 8) (by decide +kernel)

private theorem checked21792_21808 : ∀ i, 21792 ≤ i → i < 21808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21792_21800 checked21800_21808

set_option maxHeartbeats 2000000 in
private theorem checked21808_21816 : ∀ i, 21808 ≤ i → i < 21816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21816_21824 : ∀ i, 21816 ≤ i → i < 21824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21816) (count := 8) (by decide +kernel)

private theorem checked21808_21824 : ∀ i, 21808 ≤ i → i < 21824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21808_21816 checked21816_21824

private theorem checked21792_21824 : ∀ i, 21792 ≤ i → i < 21824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21792_21808 checked21808_21824

private theorem checked21760_21824 : ∀ i, 21760 ≤ i → i < 21824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21760_21792 checked21792_21824

set_option maxHeartbeats 2000000 in
private theorem checked21824_21832 : ∀ i, 21824 ≤ i → i < 21832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21832_21840 : ∀ i, 21832 ≤ i → i < 21840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21832) (count := 8) (by decide +kernel)

private theorem checked21824_21840 : ∀ i, 21824 ≤ i → i < 21840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21824_21832 checked21832_21840

set_option maxHeartbeats 2000000 in
private theorem checked21840_21848 : ∀ i, 21840 ≤ i → i < 21848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21848_21856 : ∀ i, 21848 ≤ i → i < 21856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21848) (count := 8) (by decide +kernel)

private theorem checked21840_21856 : ∀ i, 21840 ≤ i → i < 21856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21840_21848 checked21848_21856

private theorem checked21824_21856 : ∀ i, 21824 ≤ i → i < 21856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21824_21840 checked21840_21856

set_option maxHeartbeats 2000000 in
private theorem checked21856_21864 : ∀ i, 21856 ≤ i → i < 21864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21864_21872 : ∀ i, 21864 ≤ i → i < 21872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21864) (count := 8) (by decide +kernel)

private theorem checked21856_21872 : ∀ i, 21856 ≤ i → i < 21872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21856_21864 checked21864_21872

set_option maxHeartbeats 2000000 in
private theorem checked21872_21880 : ∀ i, 21872 ≤ i → i < 21880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21880_21888 : ∀ i, 21880 ≤ i → i < 21888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21880) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 21888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21896_21904 : ∀ i, 21896 ≤ i → i < 21904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21896) (count := 8) (by decide +kernel)

private theorem checked21888_21904 : ∀ i, 21888 ≤ i → i < 21904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21888_21896 checked21896_21904

set_option maxHeartbeats 2000000 in
private theorem checked21904_21912 : ∀ i, 21904 ≤ i → i < 21912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21912_21920 : ∀ i, 21912 ≤ i → i < 21920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21912) (count := 8) (by decide +kernel)

private theorem checked21904_21920 : ∀ i, 21904 ≤ i → i < 21920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21904_21912 checked21912_21920

private theorem checked21888_21920 : ∀ i, 21888 ≤ i → i < 21920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21888_21904 checked21904_21920

set_option maxHeartbeats 2000000 in
private theorem checked21920_21928 : ∀ i, 21920 ≤ i → i < 21928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21928_21936 : ∀ i, 21928 ≤ i → i < 21936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21928) (count := 8) (by decide +kernel)

private theorem checked21920_21936 : ∀ i, 21920 ≤ i → i < 21936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21920_21928 checked21928_21936

set_option maxHeartbeats 2000000 in
private theorem checked21936_21944 : ∀ i, 21936 ≤ i → i < 21944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21944_21952 : ∀ i, 21944 ≤ i → i < 21952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21944) (count := 8) (by decide +kernel)

private theorem checked21936_21952 : ∀ i, 21936 ≤ i → i < 21952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21936_21944 checked21944_21952

private theorem checked21920_21952 : ∀ i, 21920 ≤ i → i < 21952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21920_21936 checked21936_21952

private theorem checked21888_21952 : ∀ i, 21888 ≤ i → i < 21952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21888_21920 checked21920_21952

set_option maxHeartbeats 2000000 in
private theorem checked21952_21960 : ∀ i, 21952 ≤ i → i < 21960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21960_21968 : ∀ i, 21960 ≤ i → i < 21968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21960) (count := 8) (by decide +kernel)

private theorem checked21952_21968 : ∀ i, 21952 ≤ i → i < 21968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21952_21960 checked21960_21968

set_option maxHeartbeats 2000000 in
private theorem checked21968_21976 : ∀ i, 21968 ≤ i → i < 21976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21976_21984 : ∀ i, 21976 ≤ i → i < 21984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21976) (count := 8) (by decide +kernel)

private theorem checked21968_21984 : ∀ i, 21968 ≤ i → i < 21984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21968_21976 checked21976_21984

private theorem checked21952_21984 : ∀ i, 21952 ≤ i → i < 21984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21952_21968 checked21968_21984

set_option maxHeartbeats 2000000 in
private theorem checked21984_21992 : ∀ i, 21984 ≤ i → i < 21992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked21992_22000 : ∀ i, 21992 ≤ i → i < 22000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 21992) (count := 8) (by decide +kernel)

private theorem checked21984_22000 : ∀ i, 21984 ≤ i → i < 22000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked21984_21992 checked21992_22000

set_option maxHeartbeats 2000000 in
private theorem checked22000_22008 : ∀ i, 22000 ≤ i → i < 22008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22008_22016 : ∀ i, 22008 ≤ i → i < 22016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22008) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked22016_22024 : ∀ i, 22016 ≤ i → i < 22024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22024_22032 : ∀ i, 22024 ≤ i → i < 22032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22024) (count := 8) (by decide +kernel)

private theorem checked22016_22032 : ∀ i, 22016 ≤ i → i < 22032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22016_22024 checked22024_22032

set_option maxHeartbeats 2000000 in
private theorem checked22032_22040 : ∀ i, 22032 ≤ i → i < 22040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22040_22048 : ∀ i, 22040 ≤ i → i < 22048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22040) (count := 8) (by decide +kernel)

private theorem checked22032_22048 : ∀ i, 22032 ≤ i → i < 22048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22032_22040 checked22040_22048

private theorem checked22016_22048 : ∀ i, 22016 ≤ i → i < 22048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22016_22032 checked22032_22048

set_option maxHeartbeats 2000000 in
private theorem checked22048_22056 : ∀ i, 22048 ≤ i → i < 22056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22056_22064 : ∀ i, 22056 ≤ i → i < 22064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22056) (count := 8) (by decide +kernel)

private theorem checked22048_22064 : ∀ i, 22048 ≤ i → i < 22064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22048_22056 checked22056_22064

set_option maxHeartbeats 2000000 in
private theorem checked22064_22072 : ∀ i, 22064 ≤ i → i < 22072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22072_22080 : ∀ i, 22072 ≤ i → i < 22080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22072) (count := 8) (by decide +kernel)

private theorem checked22064_22080 : ∀ i, 22064 ≤ i → i < 22080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22064_22072 checked22072_22080

private theorem checked22048_22080 : ∀ i, 22048 ≤ i → i < 22080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22048_22064 checked22064_22080

private theorem checked22016_22080 : ∀ i, 22016 ≤ i → i < 22080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22016_22048 checked22048_22080

set_option maxHeartbeats 2000000 in
private theorem checked22080_22088 : ∀ i, 22080 ≤ i → i < 22088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22088_22096 : ∀ i, 22088 ≤ i → i < 22096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22088) (count := 8) (by decide +kernel)

private theorem checked22080_22096 : ∀ i, 22080 ≤ i → i < 22096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22080_22088 checked22088_22096

set_option maxHeartbeats 2000000 in
private theorem checked22096_22104 : ∀ i, 22096 ≤ i → i < 22104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22104_22112 : ∀ i, 22104 ≤ i → i < 22112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22104) (count := 8) (by decide +kernel)

private theorem checked22096_22112 : ∀ i, 22096 ≤ i → i < 22112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22096_22104 checked22104_22112

private theorem checked22080_22112 : ∀ i, 22080 ≤ i → i < 22112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22080_22096 checked22096_22112

set_option maxHeartbeats 2000000 in
private theorem checked22112_22120 : ∀ i, 22112 ≤ i → i < 22120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22120_22128 : ∀ i, 22120 ≤ i → i < 22128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22120) (count := 8) (by decide +kernel)

private theorem checked22112_22128 : ∀ i, 22112 ≤ i → i < 22128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22112_22120 checked22120_22128

set_option maxHeartbeats 2000000 in
private theorem checked22128_22136 : ∀ i, 22128 ≤ i → i < 22136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22136_22144 : ∀ i, 22136 ≤ i → i < 22144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22136) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 22144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22152_22160 : ∀ i, 22152 ≤ i → i < 22160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22152) (count := 8) (by decide +kernel)

private theorem checked22144_22160 : ∀ i, 22144 ≤ i → i < 22160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22144_22152 checked22152_22160

set_option maxHeartbeats 2000000 in
private theorem checked22160_22168 : ∀ i, 22160 ≤ i → i < 22168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22168_22176 : ∀ i, 22168 ≤ i → i < 22176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22168) (count := 8) (by decide +kernel)

private theorem checked22160_22176 : ∀ i, 22160 ≤ i → i < 22176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22160_22168 checked22168_22176

private theorem checked22144_22176 : ∀ i, 22144 ≤ i → i < 22176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22144_22160 checked22160_22176

set_option maxHeartbeats 2000000 in
private theorem checked22176_22184 : ∀ i, 22176 ≤ i → i < 22184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22184_22192 : ∀ i, 22184 ≤ i → i < 22192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22184) (count := 8) (by decide +kernel)

private theorem checked22176_22192 : ∀ i, 22176 ≤ i → i < 22192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22176_22184 checked22184_22192

set_option maxHeartbeats 2000000 in
private theorem checked22192_22200 : ∀ i, 22192 ≤ i → i < 22200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22192) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22200_22208 : ∀ i, 22200 ≤ i → i < 22208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22200) (count := 8) (by decide +kernel)

private theorem checked22192_22208 : ∀ i, 22192 ≤ i → i < 22208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22192_22200 checked22200_22208

private theorem checked22176_22208 : ∀ i, 22176 ≤ i → i < 22208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22176_22192 checked22192_22208

private theorem checked22144_22208 : ∀ i, 22144 ≤ i → i < 22208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22144_22176 checked22176_22208

set_option maxHeartbeats 2000000 in
private theorem checked22208_22216 : ∀ i, 22208 ≤ i → i < 22216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22208) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22216_22224 : ∀ i, 22216 ≤ i → i < 22224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22216) (count := 8) (by decide +kernel)

private theorem checked22208_22224 : ∀ i, 22208 ≤ i → i < 22224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22208_22216 checked22216_22224

set_option maxHeartbeats 2000000 in
private theorem checked22224_22232 : ∀ i, 22224 ≤ i → i < 22232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22224) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22232_22240 : ∀ i, 22232 ≤ i → i < 22240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22232) (count := 8) (by decide +kernel)

private theorem checked22224_22240 : ∀ i, 22224 ≤ i → i < 22240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22224_22232 checked22232_22240

private theorem checked22208_22240 : ∀ i, 22208 ≤ i → i < 22240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22208_22224 checked22224_22240

set_option maxHeartbeats 2000000 in
private theorem checked22240_22248 : ∀ i, 22240 ≤ i → i < 22248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22240) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22248_22256 : ∀ i, 22248 ≤ i → i < 22256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22248) (count := 8) (by decide +kernel)

private theorem checked22240_22256 : ∀ i, 22240 ≤ i → i < 22256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22240_22248 checked22248_22256

set_option maxHeartbeats 2000000 in
private theorem checked22256_22264 : ∀ i, 22256 ≤ i → i < 22264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22256) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22264_22272 : ∀ i, 22264 ≤ i → i < 22272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22264) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked22272_22280 : ∀ i, 22272 ≤ i → i < 22280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22272) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22280_22288 : ∀ i, 22280 ≤ i → i < 22288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22280) (count := 8) (by decide +kernel)

private theorem checked22272_22288 : ∀ i, 22272 ≤ i → i < 22288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22272_22280 checked22280_22288

set_option maxHeartbeats 2000000 in
private theorem checked22288_22296 : ∀ i, 22288 ≤ i → i < 22296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22288) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22296_22304 : ∀ i, 22296 ≤ i → i < 22304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22296) (count := 8) (by decide +kernel)

private theorem checked22288_22304 : ∀ i, 22288 ≤ i → i < 22304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22288_22296 checked22296_22304

private theorem checked22272_22304 : ∀ i, 22272 ≤ i → i < 22304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22272_22288 checked22288_22304

set_option maxHeartbeats 2000000 in
private theorem checked22304_22312 : ∀ i, 22304 ≤ i → i < 22312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22304) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22312_22320 : ∀ i, 22312 ≤ i → i < 22320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22312) (count := 8) (by decide +kernel)

private theorem checked22304_22320 : ∀ i, 22304 ≤ i → i < 22320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22304_22312 checked22312_22320

set_option maxHeartbeats 2000000 in
private theorem checked22320_22328 : ∀ i, 22320 ≤ i → i < 22328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22320) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22328_22336 : ∀ i, 22328 ≤ i → i < 22336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22328) (count := 8) (by decide +kernel)

private theorem checked22320_22336 : ∀ i, 22320 ≤ i → i < 22336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22320_22328 checked22328_22336

private theorem checked22304_22336 : ∀ i, 22304 ≤ i → i < 22336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22304_22320 checked22320_22336

private theorem checked22272_22336 : ∀ i, 22272 ≤ i → i < 22336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22272_22304 checked22304_22336

set_option maxHeartbeats 2000000 in
private theorem checked22336_22344 : ∀ i, 22336 ≤ i → i < 22344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22336) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22344_22352 : ∀ i, 22344 ≤ i → i < 22352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22344) (count := 8) (by decide +kernel)

private theorem checked22336_22352 : ∀ i, 22336 ≤ i → i < 22352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22336_22344 checked22344_22352

set_option maxHeartbeats 2000000 in
private theorem checked22352_22360 : ∀ i, 22352 ≤ i → i < 22360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22352) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22360_22368 : ∀ i, 22360 ≤ i → i < 22368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22360) (count := 8) (by decide +kernel)

private theorem checked22352_22368 : ∀ i, 22352 ≤ i → i < 22368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22352_22360 checked22360_22368

private theorem checked22336_22368 : ∀ i, 22336 ≤ i → i < 22368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22336_22352 checked22352_22368

set_option maxHeartbeats 2000000 in
private theorem checked22368_22376 : ∀ i, 22368 ≤ i → i < 22376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22368) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22376_22384 : ∀ i, 22376 ≤ i → i < 22384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22376) (count := 8) (by decide +kernel)

private theorem checked22368_22384 : ∀ i, 22368 ≤ i → i < 22384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22368_22376 checked22376_22384

set_option maxHeartbeats 2000000 in
private theorem checked22384_22392 : ∀ i, 22384 ≤ i → i < 22392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22384) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22392_22400 : ∀ i, 22392 ≤ i → i < 22400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22392) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 22400) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22408_22416 : ∀ i, 22408 ≤ i → i < 22416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22408) (count := 8) (by decide +kernel)

private theorem checked22400_22416 : ∀ i, 22400 ≤ i → i < 22416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22400_22408 checked22408_22416

set_option maxHeartbeats 2000000 in
private theorem checked22416_22424 : ∀ i, 22416 ≤ i → i < 22424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22416) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22424_22432 : ∀ i, 22424 ≤ i → i < 22432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22424) (count := 8) (by decide +kernel)

private theorem checked22416_22432 : ∀ i, 22416 ≤ i → i < 22432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22416_22424 checked22424_22432

private theorem checked22400_22432 : ∀ i, 22400 ≤ i → i < 22432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22400_22416 checked22416_22432

set_option maxHeartbeats 2000000 in
private theorem checked22432_22440 : ∀ i, 22432 ≤ i → i < 22440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22432) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22440_22448 : ∀ i, 22440 ≤ i → i < 22448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22440) (count := 8) (by decide +kernel)

private theorem checked22432_22448 : ∀ i, 22432 ≤ i → i < 22448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22432_22440 checked22440_22448

set_option maxHeartbeats 2000000 in
private theorem checked22448_22456 : ∀ i, 22448 ≤ i → i < 22456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22448) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22456_22464 : ∀ i, 22456 ≤ i → i < 22464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22456) (count := 8) (by decide +kernel)

private theorem checked22448_22464 : ∀ i, 22448 ≤ i → i < 22464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22448_22456 checked22456_22464

private theorem checked22432_22464 : ∀ i, 22432 ≤ i → i < 22464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22432_22448 checked22448_22464

private theorem checked22400_22464 : ∀ i, 22400 ≤ i → i < 22464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22400_22432 checked22432_22464

set_option maxHeartbeats 2000000 in
private theorem checked22464_22472 : ∀ i, 22464 ≤ i → i < 22472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22464) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22472_22480 : ∀ i, 22472 ≤ i → i < 22480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22472) (count := 8) (by decide +kernel)

private theorem checked22464_22480 : ∀ i, 22464 ≤ i → i < 22480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22464_22472 checked22472_22480

set_option maxHeartbeats 2000000 in
private theorem checked22480_22488 : ∀ i, 22480 ≤ i → i < 22488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22480) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22488_22496 : ∀ i, 22488 ≤ i → i < 22496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22488) (count := 8) (by decide +kernel)

private theorem checked22480_22496 : ∀ i, 22480 ≤ i → i < 22496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22480_22488 checked22488_22496

private theorem checked22464_22496 : ∀ i, 22464 ≤ i → i < 22496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22464_22480 checked22480_22496

set_option maxHeartbeats 2000000 in
private theorem checked22496_22504 : ∀ i, 22496 ≤ i → i < 22504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22496) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22504_22512 : ∀ i, 22504 ≤ i → i < 22512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22504) (count := 8) (by decide +kernel)

private theorem checked22496_22512 : ∀ i, 22496 ≤ i → i < 22512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked22496_22504 checked22504_22512

set_option maxHeartbeats 2000000 in
private theorem checked22512_22520 : ∀ i, 22512 ≤ i → i < 22520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22512) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked22520_22528 : ∀ i, 22520 ≤ i → i < 22528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 22520) (count := 8) (by decide +kernel)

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

theorem checked (i : Nat) (lo : 21504 ≤ i) (hi : i < 22528) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split Part21504.checked21504_21760
  Part21760.checked21760_22016)
  (replay_split Part22016.checked22016_22272
  Part22272.checked22272_22528)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From21504
