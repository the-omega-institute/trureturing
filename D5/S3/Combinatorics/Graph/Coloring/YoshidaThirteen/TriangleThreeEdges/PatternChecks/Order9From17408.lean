/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order9From17408
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 17408 through 18431. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From17408

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part17408

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked17408_17416 : ∀ i, 17408 ≤ i → i < 17416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17416_17424 : ∀ i, 17416 ≤ i → i < 17424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17416) (count := 8) (by decide +kernel)

private theorem checked17408_17424 : ∀ i, 17408 ≤ i → i < 17424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17408_17416 checked17416_17424

set_option maxHeartbeats 2000000 in
private theorem checked17424_17432 : ∀ i, 17424 ≤ i → i < 17432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17432_17440 : ∀ i, 17432 ≤ i → i < 17440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17432) (count := 8) (by decide +kernel)

private theorem checked17424_17440 : ∀ i, 17424 ≤ i → i < 17440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17424_17432 checked17432_17440

private theorem checked17408_17440 : ∀ i, 17408 ≤ i → i < 17440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17408_17424 checked17424_17440

set_option maxHeartbeats 2000000 in
private theorem checked17440_17448 : ∀ i, 17440 ≤ i → i < 17448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17448_17456 : ∀ i, 17448 ≤ i → i < 17456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17448) (count := 8) (by decide +kernel)

private theorem checked17440_17456 : ∀ i, 17440 ≤ i → i < 17456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17440_17448 checked17448_17456

set_option maxHeartbeats 2000000 in
private theorem checked17456_17464 : ∀ i, 17456 ≤ i → i < 17464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17464_17472 : ∀ i, 17464 ≤ i → i < 17472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17464) (count := 8) (by decide +kernel)

private theorem checked17456_17472 : ∀ i, 17456 ≤ i → i < 17472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17456_17464 checked17464_17472

private theorem checked17440_17472 : ∀ i, 17440 ≤ i → i < 17472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17440_17456 checked17456_17472

private theorem checked17408_17472 : ∀ i, 17408 ≤ i → i < 17472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17408_17440 checked17440_17472

set_option maxHeartbeats 2000000 in
private theorem checked17472_17480 : ∀ i, 17472 ≤ i → i < 17480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17480_17488 : ∀ i, 17480 ≤ i → i < 17488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17480) (count := 8) (by decide +kernel)

private theorem checked17472_17488 : ∀ i, 17472 ≤ i → i < 17488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17472_17480 checked17480_17488

set_option maxHeartbeats 2000000 in
private theorem checked17488_17496 : ∀ i, 17488 ≤ i → i < 17496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17496_17504 : ∀ i, 17496 ≤ i → i < 17504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17496) (count := 8) (by decide +kernel)

private theorem checked17488_17504 : ∀ i, 17488 ≤ i → i < 17504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17488_17496 checked17496_17504

private theorem checked17472_17504 : ∀ i, 17472 ≤ i → i < 17504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17472_17488 checked17488_17504

set_option maxHeartbeats 2000000 in
private theorem checked17504_17512 : ∀ i, 17504 ≤ i → i < 17512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17512_17520 : ∀ i, 17512 ≤ i → i < 17520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17512) (count := 8) (by decide +kernel)

private theorem checked17504_17520 : ∀ i, 17504 ≤ i → i < 17520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17504_17512 checked17512_17520

set_option maxHeartbeats 2000000 in
private theorem checked17520_17528 : ∀ i, 17520 ≤ i → i < 17528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17528_17536 : ∀ i, 17528 ≤ i → i < 17536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17528) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 17536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17544_17552 : ∀ i, 17544 ≤ i → i < 17552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17544) (count := 8) (by decide +kernel)

private theorem checked17536_17552 : ∀ i, 17536 ≤ i → i < 17552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17536_17544 checked17544_17552

set_option maxHeartbeats 2000000 in
private theorem checked17552_17560 : ∀ i, 17552 ≤ i → i < 17560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17560_17568 : ∀ i, 17560 ≤ i → i < 17568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17560) (count := 8) (by decide +kernel)

private theorem checked17552_17568 : ∀ i, 17552 ≤ i → i < 17568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17552_17560 checked17560_17568

private theorem checked17536_17568 : ∀ i, 17536 ≤ i → i < 17568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17536_17552 checked17552_17568

set_option maxHeartbeats 2000000 in
private theorem checked17568_17576 : ∀ i, 17568 ≤ i → i < 17576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17576_17584 : ∀ i, 17576 ≤ i → i < 17584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17576) (count := 8) (by decide +kernel)

private theorem checked17568_17584 : ∀ i, 17568 ≤ i → i < 17584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17568_17576 checked17576_17584

set_option maxHeartbeats 2000000 in
private theorem checked17584_17592 : ∀ i, 17584 ≤ i → i < 17592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17592_17600 : ∀ i, 17592 ≤ i → i < 17600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17592) (count := 8) (by decide +kernel)

private theorem checked17584_17600 : ∀ i, 17584 ≤ i → i < 17600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17584_17592 checked17592_17600

private theorem checked17568_17600 : ∀ i, 17568 ≤ i → i < 17600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17568_17584 checked17584_17600

private theorem checked17536_17600 : ∀ i, 17536 ≤ i → i < 17600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17536_17568 checked17568_17600

set_option maxHeartbeats 2000000 in
private theorem checked17600_17608 : ∀ i, 17600 ≤ i → i < 17608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17608_17616 : ∀ i, 17608 ≤ i → i < 17616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17608) (count := 8) (by decide +kernel)

private theorem checked17600_17616 : ∀ i, 17600 ≤ i → i < 17616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17600_17608 checked17608_17616

set_option maxHeartbeats 2000000 in
private theorem checked17616_17624 : ∀ i, 17616 ≤ i → i < 17624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17624_17632 : ∀ i, 17624 ≤ i → i < 17632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17624) (count := 8) (by decide +kernel)

private theorem checked17616_17632 : ∀ i, 17616 ≤ i → i < 17632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17616_17624 checked17624_17632

private theorem checked17600_17632 : ∀ i, 17600 ≤ i → i < 17632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17600_17616 checked17616_17632

set_option maxHeartbeats 2000000 in
private theorem checked17632_17640 : ∀ i, 17632 ≤ i → i < 17640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17640_17648 : ∀ i, 17640 ≤ i → i < 17648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17640) (count := 8) (by decide +kernel)

private theorem checked17632_17648 : ∀ i, 17632 ≤ i → i < 17648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17632_17640 checked17640_17648

set_option maxHeartbeats 2000000 in
private theorem checked17648_17656 : ∀ i, 17648 ≤ i → i < 17656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17656_17664 : ∀ i, 17656 ≤ i → i < 17664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17656) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked17664_17672 : ∀ i, 17664 ≤ i → i < 17672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17672_17680 : ∀ i, 17672 ≤ i → i < 17680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17672) (count := 8) (by decide +kernel)

private theorem checked17664_17680 : ∀ i, 17664 ≤ i → i < 17680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17664_17672 checked17672_17680

set_option maxHeartbeats 2000000 in
private theorem checked17680_17688 : ∀ i, 17680 ≤ i → i < 17688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17688_17696 : ∀ i, 17688 ≤ i → i < 17696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17688) (count := 8) (by decide +kernel)

private theorem checked17680_17696 : ∀ i, 17680 ≤ i → i < 17696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17680_17688 checked17688_17696

private theorem checked17664_17696 : ∀ i, 17664 ≤ i → i < 17696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17664_17680 checked17680_17696

set_option maxHeartbeats 2000000 in
private theorem checked17696_17704 : ∀ i, 17696 ≤ i → i < 17704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17704_17712 : ∀ i, 17704 ≤ i → i < 17712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17704) (count := 8) (by decide +kernel)

private theorem checked17696_17712 : ∀ i, 17696 ≤ i → i < 17712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17696_17704 checked17704_17712

set_option maxHeartbeats 2000000 in
private theorem checked17712_17720 : ∀ i, 17712 ≤ i → i < 17720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17720_17728 : ∀ i, 17720 ≤ i → i < 17728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17720) (count := 8) (by decide +kernel)

private theorem checked17712_17728 : ∀ i, 17712 ≤ i → i < 17728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17712_17720 checked17720_17728

private theorem checked17696_17728 : ∀ i, 17696 ≤ i → i < 17728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17696_17712 checked17712_17728

private theorem checked17664_17728 : ∀ i, 17664 ≤ i → i < 17728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17664_17696 checked17696_17728

set_option maxHeartbeats 2000000 in
private theorem checked17728_17736 : ∀ i, 17728 ≤ i → i < 17736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17736_17744 : ∀ i, 17736 ≤ i → i < 17744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17736) (count := 8) (by decide +kernel)

private theorem checked17728_17744 : ∀ i, 17728 ≤ i → i < 17744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17728_17736 checked17736_17744

set_option maxHeartbeats 2000000 in
private theorem checked17744_17752 : ∀ i, 17744 ≤ i → i < 17752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17752_17760 : ∀ i, 17752 ≤ i → i < 17760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17752) (count := 8) (by decide +kernel)

private theorem checked17744_17760 : ∀ i, 17744 ≤ i → i < 17760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17744_17752 checked17752_17760

private theorem checked17728_17760 : ∀ i, 17728 ≤ i → i < 17760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17728_17744 checked17744_17760

set_option maxHeartbeats 2000000 in
private theorem checked17760_17768 : ∀ i, 17760 ≤ i → i < 17768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17768_17776 : ∀ i, 17768 ≤ i → i < 17776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17768) (count := 8) (by decide +kernel)

private theorem checked17760_17776 : ∀ i, 17760 ≤ i → i < 17776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17760_17768 checked17768_17776

set_option maxHeartbeats 2000000 in
private theorem checked17776_17784 : ∀ i, 17776 ≤ i → i < 17784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17784_17792 : ∀ i, 17784 ≤ i → i < 17792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17784) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 17792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17800_17808 : ∀ i, 17800 ≤ i → i < 17808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17800) (count := 8) (by decide +kernel)

private theorem checked17792_17808 : ∀ i, 17792 ≤ i → i < 17808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17792_17800 checked17800_17808

set_option maxHeartbeats 2000000 in
private theorem checked17808_17816 : ∀ i, 17808 ≤ i → i < 17816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17816_17824 : ∀ i, 17816 ≤ i → i < 17824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17816) (count := 8) (by decide +kernel)

private theorem checked17808_17824 : ∀ i, 17808 ≤ i → i < 17824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17808_17816 checked17816_17824

private theorem checked17792_17824 : ∀ i, 17792 ≤ i → i < 17824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17792_17808 checked17808_17824

set_option maxHeartbeats 2000000 in
private theorem checked17824_17832 : ∀ i, 17824 ≤ i → i < 17832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17832_17840 : ∀ i, 17832 ≤ i → i < 17840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17832) (count := 8) (by decide +kernel)

private theorem checked17824_17840 : ∀ i, 17824 ≤ i → i < 17840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17824_17832 checked17832_17840

set_option maxHeartbeats 2000000 in
private theorem checked17840_17848 : ∀ i, 17840 ≤ i → i < 17848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17848_17856 : ∀ i, 17848 ≤ i → i < 17856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17848) (count := 8) (by decide +kernel)

private theorem checked17840_17856 : ∀ i, 17840 ≤ i → i < 17856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17840_17848 checked17848_17856

private theorem checked17824_17856 : ∀ i, 17824 ≤ i → i < 17856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17824_17840 checked17840_17856

private theorem checked17792_17856 : ∀ i, 17792 ≤ i → i < 17856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17792_17824 checked17824_17856

set_option maxHeartbeats 2000000 in
private theorem checked17856_17864 : ∀ i, 17856 ≤ i → i < 17864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17864_17872 : ∀ i, 17864 ≤ i → i < 17872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17864) (count := 8) (by decide +kernel)

private theorem checked17856_17872 : ∀ i, 17856 ≤ i → i < 17872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17856_17864 checked17864_17872

set_option maxHeartbeats 2000000 in
private theorem checked17872_17880 : ∀ i, 17872 ≤ i → i < 17880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17880_17888 : ∀ i, 17880 ≤ i → i < 17888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17880) (count := 8) (by decide +kernel)

private theorem checked17872_17888 : ∀ i, 17872 ≤ i → i < 17888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17872_17880 checked17880_17888

private theorem checked17856_17888 : ∀ i, 17856 ≤ i → i < 17888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17856_17872 checked17872_17888

set_option maxHeartbeats 2000000 in
private theorem checked17888_17896 : ∀ i, 17888 ≤ i → i < 17896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17896_17904 : ∀ i, 17896 ≤ i → i < 17904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17896) (count := 8) (by decide +kernel)

private theorem checked17888_17904 : ∀ i, 17888 ≤ i → i < 17904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17888_17896 checked17896_17904

set_option maxHeartbeats 2000000 in
private theorem checked17904_17912 : ∀ i, 17904 ≤ i → i < 17912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17912_17920 : ∀ i, 17912 ≤ i → i < 17920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17912) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked17920_17928 : ∀ i, 17920 ≤ i → i < 17928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17928_17936 : ∀ i, 17928 ≤ i → i < 17936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17928) (count := 8) (by decide +kernel)

private theorem checked17920_17936 : ∀ i, 17920 ≤ i → i < 17936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17920_17928 checked17928_17936

set_option maxHeartbeats 2000000 in
private theorem checked17936_17944 : ∀ i, 17936 ≤ i → i < 17944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17944_17952 : ∀ i, 17944 ≤ i → i < 17952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17944) (count := 8) (by decide +kernel)

private theorem checked17936_17952 : ∀ i, 17936 ≤ i → i < 17952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17936_17944 checked17944_17952

private theorem checked17920_17952 : ∀ i, 17920 ≤ i → i < 17952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17920_17936 checked17936_17952

set_option maxHeartbeats 2000000 in
private theorem checked17952_17960 : ∀ i, 17952 ≤ i → i < 17960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17960_17968 : ∀ i, 17960 ≤ i → i < 17968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17960) (count := 8) (by decide +kernel)

private theorem checked17952_17968 : ∀ i, 17952 ≤ i → i < 17968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17952_17960 checked17960_17968

set_option maxHeartbeats 2000000 in
private theorem checked17968_17976 : ∀ i, 17968 ≤ i → i < 17976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17976_17984 : ∀ i, 17976 ≤ i → i < 17984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17976) (count := 8) (by decide +kernel)

private theorem checked17968_17984 : ∀ i, 17968 ≤ i → i < 17984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17968_17976 checked17976_17984

private theorem checked17952_17984 : ∀ i, 17952 ≤ i → i < 17984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17952_17968 checked17968_17984

private theorem checked17920_17984 : ∀ i, 17920 ≤ i → i < 17984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17920_17952 checked17952_17984

set_option maxHeartbeats 2000000 in
private theorem checked17984_17992 : ∀ i, 17984 ≤ i → i < 17992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked17992_18000 : ∀ i, 17992 ≤ i → i < 18000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 17992) (count := 8) (by decide +kernel)

private theorem checked17984_18000 : ∀ i, 17984 ≤ i → i < 18000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17984_17992 checked17992_18000

set_option maxHeartbeats 2000000 in
private theorem checked18000_18008 : ∀ i, 18000 ≤ i → i < 18008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18008_18016 : ∀ i, 18008 ≤ i → i < 18016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18008) (count := 8) (by decide +kernel)

private theorem checked18000_18016 : ∀ i, 18000 ≤ i → i < 18016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18000_18008 checked18008_18016

private theorem checked17984_18016 : ∀ i, 17984 ≤ i → i < 18016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked17984_18000 checked18000_18016

set_option maxHeartbeats 2000000 in
private theorem checked18016_18024 : ∀ i, 18016 ≤ i → i < 18024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18024_18032 : ∀ i, 18024 ≤ i → i < 18032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18024) (count := 8) (by decide +kernel)

private theorem checked18016_18032 : ∀ i, 18016 ≤ i → i < 18032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18016_18024 checked18024_18032

set_option maxHeartbeats 2000000 in
private theorem checked18032_18040 : ∀ i, 18032 ≤ i → i < 18040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18040_18048 : ∀ i, 18040 ≤ i → i < 18048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18040) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 18048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18056_18064 : ∀ i, 18056 ≤ i → i < 18064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18056) (count := 8) (by decide +kernel)

private theorem checked18048_18064 : ∀ i, 18048 ≤ i → i < 18064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18048_18056 checked18056_18064

set_option maxHeartbeats 2000000 in
private theorem checked18064_18072 : ∀ i, 18064 ≤ i → i < 18072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18072_18080 : ∀ i, 18072 ≤ i → i < 18080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18072) (count := 8) (by decide +kernel)

private theorem checked18064_18080 : ∀ i, 18064 ≤ i → i < 18080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18064_18072 checked18072_18080

private theorem checked18048_18080 : ∀ i, 18048 ≤ i → i < 18080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18048_18064 checked18064_18080

set_option maxHeartbeats 2000000 in
private theorem checked18080_18088 : ∀ i, 18080 ≤ i → i < 18088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18088_18096 : ∀ i, 18088 ≤ i → i < 18096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18088) (count := 8) (by decide +kernel)

private theorem checked18080_18096 : ∀ i, 18080 ≤ i → i < 18096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18080_18088 checked18088_18096

set_option maxHeartbeats 2000000 in
private theorem checked18096_18104 : ∀ i, 18096 ≤ i → i < 18104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18104_18112 : ∀ i, 18104 ≤ i → i < 18112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18104) (count := 8) (by decide +kernel)

private theorem checked18096_18112 : ∀ i, 18096 ≤ i → i < 18112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18096_18104 checked18104_18112

private theorem checked18080_18112 : ∀ i, 18080 ≤ i → i < 18112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18080_18096 checked18096_18112

private theorem checked18048_18112 : ∀ i, 18048 ≤ i → i < 18112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18048_18080 checked18080_18112

set_option maxHeartbeats 2000000 in
private theorem checked18112_18120 : ∀ i, 18112 ≤ i → i < 18120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18120_18128 : ∀ i, 18120 ≤ i → i < 18128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18120) (count := 8) (by decide +kernel)

private theorem checked18112_18128 : ∀ i, 18112 ≤ i → i < 18128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18112_18120 checked18120_18128

set_option maxHeartbeats 2000000 in
private theorem checked18128_18136 : ∀ i, 18128 ≤ i → i < 18136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18136_18144 : ∀ i, 18136 ≤ i → i < 18144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18136) (count := 8) (by decide +kernel)

private theorem checked18128_18144 : ∀ i, 18128 ≤ i → i < 18144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18128_18136 checked18136_18144

private theorem checked18112_18144 : ∀ i, 18112 ≤ i → i < 18144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18112_18128 checked18128_18144

set_option maxHeartbeats 2000000 in
private theorem checked18144_18152 : ∀ i, 18144 ≤ i → i < 18152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18152_18160 : ∀ i, 18152 ≤ i → i < 18160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18152) (count := 8) (by decide +kernel)

private theorem checked18144_18160 : ∀ i, 18144 ≤ i → i < 18160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18144_18152 checked18152_18160

set_option maxHeartbeats 2000000 in
private theorem checked18160_18168 : ∀ i, 18160 ≤ i → i < 18168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18168_18176 : ∀ i, 18168 ≤ i → i < 18176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18168) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked18176_18184 : ∀ i, 18176 ≤ i → i < 18184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18184_18192 : ∀ i, 18184 ≤ i → i < 18192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18184) (count := 8) (by decide +kernel)

private theorem checked18176_18192 : ∀ i, 18176 ≤ i → i < 18192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18176_18184 checked18184_18192

set_option maxHeartbeats 2000000 in
private theorem checked18192_18200 : ∀ i, 18192 ≤ i → i < 18200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18192) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18200_18208 : ∀ i, 18200 ≤ i → i < 18208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18200) (count := 8) (by decide +kernel)

private theorem checked18192_18208 : ∀ i, 18192 ≤ i → i < 18208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18192_18200 checked18200_18208

private theorem checked18176_18208 : ∀ i, 18176 ≤ i → i < 18208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18176_18192 checked18192_18208

set_option maxHeartbeats 2000000 in
private theorem checked18208_18216 : ∀ i, 18208 ≤ i → i < 18216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18208) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18216_18224 : ∀ i, 18216 ≤ i → i < 18224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18216) (count := 8) (by decide +kernel)

private theorem checked18208_18224 : ∀ i, 18208 ≤ i → i < 18224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18208_18216 checked18216_18224

set_option maxHeartbeats 2000000 in
private theorem checked18224_18232 : ∀ i, 18224 ≤ i → i < 18232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18224) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18232_18240 : ∀ i, 18232 ≤ i → i < 18240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18232) (count := 8) (by decide +kernel)

private theorem checked18224_18240 : ∀ i, 18224 ≤ i → i < 18240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18224_18232 checked18232_18240

private theorem checked18208_18240 : ∀ i, 18208 ≤ i → i < 18240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18208_18224 checked18224_18240

private theorem checked18176_18240 : ∀ i, 18176 ≤ i → i < 18240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18176_18208 checked18208_18240

set_option maxHeartbeats 2000000 in
private theorem checked18240_18248 : ∀ i, 18240 ≤ i → i < 18248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18240) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18248_18256 : ∀ i, 18248 ≤ i → i < 18256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18248) (count := 8) (by decide +kernel)

private theorem checked18240_18256 : ∀ i, 18240 ≤ i → i < 18256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18240_18248 checked18248_18256

set_option maxHeartbeats 2000000 in
private theorem checked18256_18264 : ∀ i, 18256 ≤ i → i < 18264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18256) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18264_18272 : ∀ i, 18264 ≤ i → i < 18272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18264) (count := 8) (by decide +kernel)

private theorem checked18256_18272 : ∀ i, 18256 ≤ i → i < 18272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18256_18264 checked18264_18272

private theorem checked18240_18272 : ∀ i, 18240 ≤ i → i < 18272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18240_18256 checked18256_18272

set_option maxHeartbeats 2000000 in
private theorem checked18272_18280 : ∀ i, 18272 ≤ i → i < 18280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18272) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18280_18288 : ∀ i, 18280 ≤ i → i < 18288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18280) (count := 8) (by decide +kernel)

private theorem checked18272_18288 : ∀ i, 18272 ≤ i → i < 18288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18272_18280 checked18280_18288

set_option maxHeartbeats 2000000 in
private theorem checked18288_18296 : ∀ i, 18288 ≤ i → i < 18296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18288) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18296_18304 : ∀ i, 18296 ≤ i → i < 18304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18296) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 18304) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18312_18320 : ∀ i, 18312 ≤ i → i < 18320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18312) (count := 8) (by decide +kernel)

private theorem checked18304_18320 : ∀ i, 18304 ≤ i → i < 18320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18304_18312 checked18312_18320

set_option maxHeartbeats 2000000 in
private theorem checked18320_18328 : ∀ i, 18320 ≤ i → i < 18328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18320) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18328_18336 : ∀ i, 18328 ≤ i → i < 18336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18328) (count := 8) (by decide +kernel)

private theorem checked18320_18336 : ∀ i, 18320 ≤ i → i < 18336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18320_18328 checked18328_18336

private theorem checked18304_18336 : ∀ i, 18304 ≤ i → i < 18336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18304_18320 checked18320_18336

set_option maxHeartbeats 2000000 in
private theorem checked18336_18344 : ∀ i, 18336 ≤ i → i < 18344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18336) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18344_18352 : ∀ i, 18344 ≤ i → i < 18352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18344) (count := 8) (by decide +kernel)

private theorem checked18336_18352 : ∀ i, 18336 ≤ i → i < 18352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18336_18344 checked18344_18352

set_option maxHeartbeats 2000000 in
private theorem checked18352_18360 : ∀ i, 18352 ≤ i → i < 18360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18352) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18360_18368 : ∀ i, 18360 ≤ i → i < 18368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18360) (count := 8) (by decide +kernel)

private theorem checked18352_18368 : ∀ i, 18352 ≤ i → i < 18368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18352_18360 checked18360_18368

private theorem checked18336_18368 : ∀ i, 18336 ≤ i → i < 18368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18336_18352 checked18352_18368

private theorem checked18304_18368 : ∀ i, 18304 ≤ i → i < 18368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18304_18336 checked18336_18368

set_option maxHeartbeats 2000000 in
private theorem checked18368_18376 : ∀ i, 18368 ≤ i → i < 18376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18368) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18376_18384 : ∀ i, 18376 ≤ i → i < 18384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18376) (count := 8) (by decide +kernel)

private theorem checked18368_18384 : ∀ i, 18368 ≤ i → i < 18384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18368_18376 checked18376_18384

set_option maxHeartbeats 2000000 in
private theorem checked18384_18392 : ∀ i, 18384 ≤ i → i < 18392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18384) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18392_18400 : ∀ i, 18392 ≤ i → i < 18400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18392) (count := 8) (by decide +kernel)

private theorem checked18384_18400 : ∀ i, 18384 ≤ i → i < 18400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18384_18392 checked18392_18400

private theorem checked18368_18400 : ∀ i, 18368 ≤ i → i < 18400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18368_18384 checked18384_18400

set_option maxHeartbeats 2000000 in
private theorem checked18400_18408 : ∀ i, 18400 ≤ i → i < 18408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18400) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18408_18416 : ∀ i, 18408 ≤ i → i < 18416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18408) (count := 8) (by decide +kernel)

private theorem checked18400_18416 : ∀ i, 18400 ≤ i → i < 18416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18400_18408 checked18408_18416

set_option maxHeartbeats 2000000 in
private theorem checked18416_18424 : ∀ i, 18416 ≤ i → i < 18424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18416) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18424_18432 : ∀ i, 18424 ≤ i → i < 18432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18424) (count := 8) (by decide +kernel)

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

theorem checked (i : Nat) (lo : 17408 ≤ i) (hi : i < 18432) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split Part17408.checked17408_17664
  Part17664.checked17664_17920)
  (replay_split Part17920.checked17920_18176
  Part18176.checked18176_18432)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From17408
