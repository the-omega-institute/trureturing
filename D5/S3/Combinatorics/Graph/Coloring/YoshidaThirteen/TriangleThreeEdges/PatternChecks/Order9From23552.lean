/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order9From23552
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 23552 through 24575. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From23552

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part23552

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked23552_23560 : ∀ i, 23552 ≤ i → i < 23560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23560_23568 : ∀ i, 23560 ≤ i → i < 23568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23560) (count := 8) (by decide +kernel)

private theorem checked23552_23568 : ∀ i, 23552 ≤ i → i < 23568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23552_23560 checked23560_23568

set_option maxHeartbeats 2000000 in
private theorem checked23568_23576 : ∀ i, 23568 ≤ i → i < 23576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23576_23584 : ∀ i, 23576 ≤ i → i < 23584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23576) (count := 8) (by decide +kernel)

private theorem checked23568_23584 : ∀ i, 23568 ≤ i → i < 23584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23568_23576 checked23576_23584

private theorem checked23552_23584 : ∀ i, 23552 ≤ i → i < 23584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23552_23568 checked23568_23584

set_option maxHeartbeats 2000000 in
private theorem checked23584_23592 : ∀ i, 23584 ≤ i → i < 23592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23592_23600 : ∀ i, 23592 ≤ i → i < 23600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23592) (count := 8) (by decide +kernel)

private theorem checked23584_23600 : ∀ i, 23584 ≤ i → i < 23600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23584_23592 checked23592_23600

set_option maxHeartbeats 2000000 in
private theorem checked23600_23608 : ∀ i, 23600 ≤ i → i < 23608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23608_23616 : ∀ i, 23608 ≤ i → i < 23616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23608) (count := 8) (by decide +kernel)

private theorem checked23600_23616 : ∀ i, 23600 ≤ i → i < 23616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23600_23608 checked23608_23616

private theorem checked23584_23616 : ∀ i, 23584 ≤ i → i < 23616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23584_23600 checked23600_23616

private theorem checked23552_23616 : ∀ i, 23552 ≤ i → i < 23616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23552_23584 checked23584_23616

set_option maxHeartbeats 2000000 in
private theorem checked23616_23624 : ∀ i, 23616 ≤ i → i < 23624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23624_23632 : ∀ i, 23624 ≤ i → i < 23632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23624) (count := 8) (by decide +kernel)

private theorem checked23616_23632 : ∀ i, 23616 ≤ i → i < 23632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23616_23624 checked23624_23632

set_option maxHeartbeats 2000000 in
private theorem checked23632_23640 : ∀ i, 23632 ≤ i → i < 23640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23640_23648 : ∀ i, 23640 ≤ i → i < 23648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23640) (count := 8) (by decide +kernel)

private theorem checked23632_23648 : ∀ i, 23632 ≤ i → i < 23648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23632_23640 checked23640_23648

private theorem checked23616_23648 : ∀ i, 23616 ≤ i → i < 23648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23616_23632 checked23632_23648

set_option maxHeartbeats 2000000 in
private theorem checked23648_23656 : ∀ i, 23648 ≤ i → i < 23656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23656_23664 : ∀ i, 23656 ≤ i → i < 23664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23656) (count := 8) (by decide +kernel)

private theorem checked23648_23664 : ∀ i, 23648 ≤ i → i < 23664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23648_23656 checked23656_23664

set_option maxHeartbeats 2000000 in
private theorem checked23664_23672 : ∀ i, 23664 ≤ i → i < 23672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23672_23680 : ∀ i, 23672 ≤ i → i < 23680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23672) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 23680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23688_23696 : ∀ i, 23688 ≤ i → i < 23696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23688) (count := 8) (by decide +kernel)

private theorem checked23680_23696 : ∀ i, 23680 ≤ i → i < 23696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23680_23688 checked23688_23696

set_option maxHeartbeats 2000000 in
private theorem checked23696_23704 : ∀ i, 23696 ≤ i → i < 23704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23704_23712 : ∀ i, 23704 ≤ i → i < 23712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23704) (count := 8) (by decide +kernel)

private theorem checked23696_23712 : ∀ i, 23696 ≤ i → i < 23712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23696_23704 checked23704_23712

private theorem checked23680_23712 : ∀ i, 23680 ≤ i → i < 23712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23680_23696 checked23696_23712

set_option maxHeartbeats 2000000 in
private theorem checked23712_23720 : ∀ i, 23712 ≤ i → i < 23720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23720_23728 : ∀ i, 23720 ≤ i → i < 23728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23720) (count := 8) (by decide +kernel)

private theorem checked23712_23728 : ∀ i, 23712 ≤ i → i < 23728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23712_23720 checked23720_23728

set_option maxHeartbeats 2000000 in
private theorem checked23728_23736 : ∀ i, 23728 ≤ i → i < 23736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23736_23744 : ∀ i, 23736 ≤ i → i < 23744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23736) (count := 8) (by decide +kernel)

private theorem checked23728_23744 : ∀ i, 23728 ≤ i → i < 23744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23728_23736 checked23736_23744

private theorem checked23712_23744 : ∀ i, 23712 ≤ i → i < 23744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23712_23728 checked23728_23744

private theorem checked23680_23744 : ∀ i, 23680 ≤ i → i < 23744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23680_23712 checked23712_23744

set_option maxHeartbeats 2000000 in
private theorem checked23744_23752 : ∀ i, 23744 ≤ i → i < 23752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23752_23760 : ∀ i, 23752 ≤ i → i < 23760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23752) (count := 8) (by decide +kernel)

private theorem checked23744_23760 : ∀ i, 23744 ≤ i → i < 23760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23744_23752 checked23752_23760

set_option maxHeartbeats 2000000 in
private theorem checked23760_23768 : ∀ i, 23760 ≤ i → i < 23768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23768_23776 : ∀ i, 23768 ≤ i → i < 23776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23768) (count := 8) (by decide +kernel)

private theorem checked23760_23776 : ∀ i, 23760 ≤ i → i < 23776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23760_23768 checked23768_23776

private theorem checked23744_23776 : ∀ i, 23744 ≤ i → i < 23776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23744_23760 checked23760_23776

set_option maxHeartbeats 2000000 in
private theorem checked23776_23784 : ∀ i, 23776 ≤ i → i < 23784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23784_23792 : ∀ i, 23784 ≤ i → i < 23792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23784) (count := 8) (by decide +kernel)

private theorem checked23776_23792 : ∀ i, 23776 ≤ i → i < 23792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23776_23784 checked23784_23792

set_option maxHeartbeats 2000000 in
private theorem checked23792_23800 : ∀ i, 23792 ≤ i → i < 23800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23800_23808 : ∀ i, 23800 ≤ i → i < 23808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23800) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked23808_23816 : ∀ i, 23808 ≤ i → i < 23816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23816_23824 : ∀ i, 23816 ≤ i → i < 23824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23816) (count := 8) (by decide +kernel)

private theorem checked23808_23824 : ∀ i, 23808 ≤ i → i < 23824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23808_23816 checked23816_23824

set_option maxHeartbeats 2000000 in
private theorem checked23824_23832 : ∀ i, 23824 ≤ i → i < 23832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23832_23840 : ∀ i, 23832 ≤ i → i < 23840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23832) (count := 8) (by decide +kernel)

private theorem checked23824_23840 : ∀ i, 23824 ≤ i → i < 23840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23824_23832 checked23832_23840

private theorem checked23808_23840 : ∀ i, 23808 ≤ i → i < 23840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23808_23824 checked23824_23840

set_option maxHeartbeats 2000000 in
private theorem checked23840_23848 : ∀ i, 23840 ≤ i → i < 23848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23848_23856 : ∀ i, 23848 ≤ i → i < 23856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23848) (count := 8) (by decide +kernel)

private theorem checked23840_23856 : ∀ i, 23840 ≤ i → i < 23856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23840_23848 checked23848_23856

set_option maxHeartbeats 2000000 in
private theorem checked23856_23864 : ∀ i, 23856 ≤ i → i < 23864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23864_23872 : ∀ i, 23864 ≤ i → i < 23872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23864) (count := 8) (by decide +kernel)

private theorem checked23856_23872 : ∀ i, 23856 ≤ i → i < 23872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23856_23864 checked23864_23872

private theorem checked23840_23872 : ∀ i, 23840 ≤ i → i < 23872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23840_23856 checked23856_23872

private theorem checked23808_23872 : ∀ i, 23808 ≤ i → i < 23872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23808_23840 checked23840_23872

set_option maxHeartbeats 2000000 in
private theorem checked23872_23880 : ∀ i, 23872 ≤ i → i < 23880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23880_23888 : ∀ i, 23880 ≤ i → i < 23888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23880) (count := 8) (by decide +kernel)

private theorem checked23872_23888 : ∀ i, 23872 ≤ i → i < 23888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23872_23880 checked23880_23888

set_option maxHeartbeats 2000000 in
private theorem checked23888_23896 : ∀ i, 23888 ≤ i → i < 23896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23896_23904 : ∀ i, 23896 ≤ i → i < 23904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23896) (count := 8) (by decide +kernel)

private theorem checked23888_23904 : ∀ i, 23888 ≤ i → i < 23904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23888_23896 checked23896_23904

private theorem checked23872_23904 : ∀ i, 23872 ≤ i → i < 23904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23872_23888 checked23888_23904

set_option maxHeartbeats 2000000 in
private theorem checked23904_23912 : ∀ i, 23904 ≤ i → i < 23912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23912_23920 : ∀ i, 23912 ≤ i → i < 23920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23912) (count := 8) (by decide +kernel)

private theorem checked23904_23920 : ∀ i, 23904 ≤ i → i < 23920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23904_23912 checked23912_23920

set_option maxHeartbeats 2000000 in
private theorem checked23920_23928 : ∀ i, 23920 ≤ i → i < 23928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23928_23936 : ∀ i, 23928 ≤ i → i < 23936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23928) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 23936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23944_23952 : ∀ i, 23944 ≤ i → i < 23952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23944) (count := 8) (by decide +kernel)

private theorem checked23936_23952 : ∀ i, 23936 ≤ i → i < 23952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23936_23944 checked23944_23952

set_option maxHeartbeats 2000000 in
private theorem checked23952_23960 : ∀ i, 23952 ≤ i → i < 23960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23960_23968 : ∀ i, 23960 ≤ i → i < 23968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23960) (count := 8) (by decide +kernel)

private theorem checked23952_23968 : ∀ i, 23952 ≤ i → i < 23968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23952_23960 checked23960_23968

private theorem checked23936_23968 : ∀ i, 23936 ≤ i → i < 23968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23936_23952 checked23952_23968

set_option maxHeartbeats 2000000 in
private theorem checked23968_23976 : ∀ i, 23968 ≤ i → i < 23976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23976_23984 : ∀ i, 23976 ≤ i → i < 23984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23976) (count := 8) (by decide +kernel)

private theorem checked23968_23984 : ∀ i, 23968 ≤ i → i < 23984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23968_23976 checked23976_23984

set_option maxHeartbeats 2000000 in
private theorem checked23984_23992 : ∀ i, 23984 ≤ i → i < 23992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked23992_24000 : ∀ i, 23992 ≤ i → i < 24000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 23992) (count := 8) (by decide +kernel)

private theorem checked23984_24000 : ∀ i, 23984 ≤ i → i < 24000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23984_23992 checked23992_24000

private theorem checked23968_24000 : ∀ i, 23968 ≤ i → i < 24000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23968_23984 checked23984_24000

private theorem checked23936_24000 : ∀ i, 23936 ≤ i → i < 24000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked23936_23968 checked23968_24000

set_option maxHeartbeats 2000000 in
private theorem checked24000_24008 : ∀ i, 24000 ≤ i → i < 24008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24008_24016 : ∀ i, 24008 ≤ i → i < 24016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24008) (count := 8) (by decide +kernel)

private theorem checked24000_24016 : ∀ i, 24000 ≤ i → i < 24016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24000_24008 checked24008_24016

set_option maxHeartbeats 2000000 in
private theorem checked24016_24024 : ∀ i, 24016 ≤ i → i < 24024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24024_24032 : ∀ i, 24024 ≤ i → i < 24032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24024) (count := 8) (by decide +kernel)

private theorem checked24016_24032 : ∀ i, 24016 ≤ i → i < 24032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24016_24024 checked24024_24032

private theorem checked24000_24032 : ∀ i, 24000 ≤ i → i < 24032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24000_24016 checked24016_24032

set_option maxHeartbeats 2000000 in
private theorem checked24032_24040 : ∀ i, 24032 ≤ i → i < 24040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24040_24048 : ∀ i, 24040 ≤ i → i < 24048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24040) (count := 8) (by decide +kernel)

private theorem checked24032_24048 : ∀ i, 24032 ≤ i → i < 24048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24032_24040 checked24040_24048

set_option maxHeartbeats 2000000 in
private theorem checked24048_24056 : ∀ i, 24048 ≤ i → i < 24056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24056_24064 : ∀ i, 24056 ≤ i → i < 24064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24056) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked24064_24072 : ∀ i, 24064 ≤ i → i < 24072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24072_24080 : ∀ i, 24072 ≤ i → i < 24080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24072) (count := 8) (by decide +kernel)

private theorem checked24064_24080 : ∀ i, 24064 ≤ i → i < 24080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24064_24072 checked24072_24080

set_option maxHeartbeats 2000000 in
private theorem checked24080_24088 : ∀ i, 24080 ≤ i → i < 24088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24088_24096 : ∀ i, 24088 ≤ i → i < 24096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24088) (count := 8) (by decide +kernel)

private theorem checked24080_24096 : ∀ i, 24080 ≤ i → i < 24096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24080_24088 checked24088_24096

private theorem checked24064_24096 : ∀ i, 24064 ≤ i → i < 24096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24064_24080 checked24080_24096

set_option maxHeartbeats 2000000 in
private theorem checked24096_24104 : ∀ i, 24096 ≤ i → i < 24104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24104_24112 : ∀ i, 24104 ≤ i → i < 24112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24104) (count := 8) (by decide +kernel)

private theorem checked24096_24112 : ∀ i, 24096 ≤ i → i < 24112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24096_24104 checked24104_24112

set_option maxHeartbeats 2000000 in
private theorem checked24112_24120 : ∀ i, 24112 ≤ i → i < 24120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24120_24128 : ∀ i, 24120 ≤ i → i < 24128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24120) (count := 8) (by decide +kernel)

private theorem checked24112_24128 : ∀ i, 24112 ≤ i → i < 24128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24112_24120 checked24120_24128

private theorem checked24096_24128 : ∀ i, 24096 ≤ i → i < 24128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24096_24112 checked24112_24128

private theorem checked24064_24128 : ∀ i, 24064 ≤ i → i < 24128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24064_24096 checked24096_24128

set_option maxHeartbeats 2000000 in
private theorem checked24128_24136 : ∀ i, 24128 ≤ i → i < 24136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24136_24144 : ∀ i, 24136 ≤ i → i < 24144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24136) (count := 8) (by decide +kernel)

private theorem checked24128_24144 : ∀ i, 24128 ≤ i → i < 24144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24128_24136 checked24136_24144

set_option maxHeartbeats 2000000 in
private theorem checked24144_24152 : ∀ i, 24144 ≤ i → i < 24152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24152_24160 : ∀ i, 24152 ≤ i → i < 24160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24152) (count := 8) (by decide +kernel)

private theorem checked24144_24160 : ∀ i, 24144 ≤ i → i < 24160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24144_24152 checked24152_24160

private theorem checked24128_24160 : ∀ i, 24128 ≤ i → i < 24160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24128_24144 checked24144_24160

set_option maxHeartbeats 2000000 in
private theorem checked24160_24168 : ∀ i, 24160 ≤ i → i < 24168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24168_24176 : ∀ i, 24168 ≤ i → i < 24176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24168) (count := 8) (by decide +kernel)

private theorem checked24160_24176 : ∀ i, 24160 ≤ i → i < 24176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24160_24168 checked24168_24176

set_option maxHeartbeats 2000000 in
private theorem checked24176_24184 : ∀ i, 24176 ≤ i → i < 24184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24184_24192 : ∀ i, 24184 ≤ i → i < 24192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24184) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 24192) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24200_24208 : ∀ i, 24200 ≤ i → i < 24208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24200) (count := 8) (by decide +kernel)

private theorem checked24192_24208 : ∀ i, 24192 ≤ i → i < 24208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24192_24200 checked24200_24208

set_option maxHeartbeats 2000000 in
private theorem checked24208_24216 : ∀ i, 24208 ≤ i → i < 24216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24208) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24216_24224 : ∀ i, 24216 ≤ i → i < 24224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24216) (count := 8) (by decide +kernel)

private theorem checked24208_24224 : ∀ i, 24208 ≤ i → i < 24224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24208_24216 checked24216_24224

private theorem checked24192_24224 : ∀ i, 24192 ≤ i → i < 24224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24192_24208 checked24208_24224

set_option maxHeartbeats 2000000 in
private theorem checked24224_24232 : ∀ i, 24224 ≤ i → i < 24232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24224) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24232_24240 : ∀ i, 24232 ≤ i → i < 24240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24232) (count := 8) (by decide +kernel)

private theorem checked24224_24240 : ∀ i, 24224 ≤ i → i < 24240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24224_24232 checked24232_24240

set_option maxHeartbeats 2000000 in
private theorem checked24240_24248 : ∀ i, 24240 ≤ i → i < 24248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24240) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24248_24256 : ∀ i, 24248 ≤ i → i < 24256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24248) (count := 8) (by decide +kernel)

private theorem checked24240_24256 : ∀ i, 24240 ≤ i → i < 24256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24240_24248 checked24248_24256

private theorem checked24224_24256 : ∀ i, 24224 ≤ i → i < 24256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24224_24240 checked24240_24256

private theorem checked24192_24256 : ∀ i, 24192 ≤ i → i < 24256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24192_24224 checked24224_24256

set_option maxHeartbeats 2000000 in
private theorem checked24256_24264 : ∀ i, 24256 ≤ i → i < 24264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24256) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24264_24272 : ∀ i, 24264 ≤ i → i < 24272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24264) (count := 8) (by decide +kernel)

private theorem checked24256_24272 : ∀ i, 24256 ≤ i → i < 24272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24256_24264 checked24264_24272

set_option maxHeartbeats 2000000 in
private theorem checked24272_24280 : ∀ i, 24272 ≤ i → i < 24280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24272) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24280_24288 : ∀ i, 24280 ≤ i → i < 24288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24280) (count := 8) (by decide +kernel)

private theorem checked24272_24288 : ∀ i, 24272 ≤ i → i < 24288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24272_24280 checked24280_24288

private theorem checked24256_24288 : ∀ i, 24256 ≤ i → i < 24288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24256_24272 checked24272_24288

set_option maxHeartbeats 2000000 in
private theorem checked24288_24296 : ∀ i, 24288 ≤ i → i < 24296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24288) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24296_24304 : ∀ i, 24296 ≤ i → i < 24304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24296) (count := 8) (by decide +kernel)

private theorem checked24288_24304 : ∀ i, 24288 ≤ i → i < 24304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24288_24296 checked24296_24304

set_option maxHeartbeats 2000000 in
private theorem checked24304_24312 : ∀ i, 24304 ≤ i → i < 24312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24304) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24312_24320 : ∀ i, 24312 ≤ i → i < 24320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24312) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked24320_24328 : ∀ i, 24320 ≤ i → i < 24328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24320) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24328_24336 : ∀ i, 24328 ≤ i → i < 24336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24328) (count := 8) (by decide +kernel)

private theorem checked24320_24336 : ∀ i, 24320 ≤ i → i < 24336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24320_24328 checked24328_24336

set_option maxHeartbeats 2000000 in
private theorem checked24336_24344 : ∀ i, 24336 ≤ i → i < 24344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24336) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24344_24352 : ∀ i, 24344 ≤ i → i < 24352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24344) (count := 8) (by decide +kernel)

private theorem checked24336_24352 : ∀ i, 24336 ≤ i → i < 24352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24336_24344 checked24344_24352

private theorem checked24320_24352 : ∀ i, 24320 ≤ i → i < 24352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24320_24336 checked24336_24352

set_option maxHeartbeats 2000000 in
private theorem checked24352_24360 : ∀ i, 24352 ≤ i → i < 24360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24352) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24360_24368 : ∀ i, 24360 ≤ i → i < 24368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24360) (count := 8) (by decide +kernel)

private theorem checked24352_24368 : ∀ i, 24352 ≤ i → i < 24368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24352_24360 checked24360_24368

set_option maxHeartbeats 2000000 in
private theorem checked24368_24376 : ∀ i, 24368 ≤ i → i < 24376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24368) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24376_24384 : ∀ i, 24376 ≤ i → i < 24384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24376) (count := 8) (by decide +kernel)

private theorem checked24368_24384 : ∀ i, 24368 ≤ i → i < 24384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24368_24376 checked24376_24384

private theorem checked24352_24384 : ∀ i, 24352 ≤ i → i < 24384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24352_24368 checked24368_24384

private theorem checked24320_24384 : ∀ i, 24320 ≤ i → i < 24384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24320_24352 checked24352_24384

set_option maxHeartbeats 2000000 in
private theorem checked24384_24392 : ∀ i, 24384 ≤ i → i < 24392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24384) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24392_24400 : ∀ i, 24392 ≤ i → i < 24400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24392) (count := 8) (by decide +kernel)

private theorem checked24384_24400 : ∀ i, 24384 ≤ i → i < 24400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24384_24392 checked24392_24400

set_option maxHeartbeats 2000000 in
private theorem checked24400_24408 : ∀ i, 24400 ≤ i → i < 24408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24400) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24408_24416 : ∀ i, 24408 ≤ i → i < 24416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24408) (count := 8) (by decide +kernel)

private theorem checked24400_24416 : ∀ i, 24400 ≤ i → i < 24416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24400_24408 checked24408_24416

private theorem checked24384_24416 : ∀ i, 24384 ≤ i → i < 24416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24384_24400 checked24400_24416

set_option maxHeartbeats 2000000 in
private theorem checked24416_24424 : ∀ i, 24416 ≤ i → i < 24424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24416) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24424_24432 : ∀ i, 24424 ≤ i → i < 24432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24424) (count := 8) (by decide +kernel)

private theorem checked24416_24432 : ∀ i, 24416 ≤ i → i < 24432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24416_24424 checked24424_24432

set_option maxHeartbeats 2000000 in
private theorem checked24432_24440 : ∀ i, 24432 ≤ i → i < 24440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24432) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24440_24448 : ∀ i, 24440 ≤ i → i < 24448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24440) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 24448) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24456_24464 : ∀ i, 24456 ≤ i → i < 24464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24456) (count := 8) (by decide +kernel)

private theorem checked24448_24464 : ∀ i, 24448 ≤ i → i < 24464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24448_24456 checked24456_24464

set_option maxHeartbeats 2000000 in
private theorem checked24464_24472 : ∀ i, 24464 ≤ i → i < 24472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24464) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24472_24480 : ∀ i, 24472 ≤ i → i < 24480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24472) (count := 8) (by decide +kernel)

private theorem checked24464_24480 : ∀ i, 24464 ≤ i → i < 24480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24464_24472 checked24472_24480

private theorem checked24448_24480 : ∀ i, 24448 ≤ i → i < 24480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24448_24464 checked24464_24480

set_option maxHeartbeats 2000000 in
private theorem checked24480_24488 : ∀ i, 24480 ≤ i → i < 24488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24480) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24488_24496 : ∀ i, 24488 ≤ i → i < 24496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24488) (count := 8) (by decide +kernel)

private theorem checked24480_24496 : ∀ i, 24480 ≤ i → i < 24496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24480_24488 checked24488_24496

set_option maxHeartbeats 2000000 in
private theorem checked24496_24504 : ∀ i, 24496 ≤ i → i < 24504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24496) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24504_24512 : ∀ i, 24504 ≤ i → i < 24512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24504) (count := 8) (by decide +kernel)

private theorem checked24496_24512 : ∀ i, 24496 ≤ i → i < 24512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24496_24504 checked24504_24512

private theorem checked24480_24512 : ∀ i, 24480 ≤ i → i < 24512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24480_24496 checked24496_24512

private theorem checked24448_24512 : ∀ i, 24448 ≤ i → i < 24512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24448_24480 checked24480_24512

set_option maxHeartbeats 2000000 in
private theorem checked24512_24520 : ∀ i, 24512 ≤ i → i < 24520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24512) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24520_24528 : ∀ i, 24520 ≤ i → i < 24528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24520) (count := 8) (by decide +kernel)

private theorem checked24512_24528 : ∀ i, 24512 ≤ i → i < 24528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24512_24520 checked24520_24528

set_option maxHeartbeats 2000000 in
private theorem checked24528_24536 : ∀ i, 24528 ≤ i → i < 24536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24528) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24536_24544 : ∀ i, 24536 ≤ i → i < 24544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24536) (count := 8) (by decide +kernel)

private theorem checked24528_24544 : ∀ i, 24528 ≤ i → i < 24544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24528_24536 checked24536_24544

private theorem checked24512_24544 : ∀ i, 24512 ≤ i → i < 24544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24512_24528 checked24528_24544

set_option maxHeartbeats 2000000 in
private theorem checked24544_24552 : ∀ i, 24544 ≤ i → i < 24552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24544) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24552_24560 : ∀ i, 24552 ≤ i → i < 24560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24552) (count := 8) (by decide +kernel)

private theorem checked24544_24560 : ∀ i, 24544 ≤ i → i < 24560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked24544_24552 checked24552_24560

set_option maxHeartbeats 2000000 in
private theorem checked24560_24568 : ∀ i, 24560 ≤ i → i < 24568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24560) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24568_24576 : ∀ i, 24568 ≤ i → i < 24576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 24568) (count := 8) (by decide +kernel)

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

theorem checked (i : Nat) (lo : 23552 ≤ i) (hi : i < 24576) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split Part23552.checked23552_23808
  Part23808.checked23808_24064)
  (replay_split Part24064.checked24064_24320
  Part24320.checked24320_24576)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From23552
