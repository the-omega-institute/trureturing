/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order9From18432
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-9 chain patterns at indices 18432 through 19455. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From18432

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part18432

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked18432_18440 : ∀ i, 18432 ≤ i → i < 18440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18432) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18440_18448 : ∀ i, 18440 ≤ i → i < 18448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18440) (count := 8) (by decide +kernel)

private theorem checked18432_18448 : ∀ i, 18432 ≤ i → i < 18448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18432_18440 checked18440_18448

set_option maxHeartbeats 2000000 in
private theorem checked18448_18456 : ∀ i, 18448 ≤ i → i < 18456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18448) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18456_18464 : ∀ i, 18456 ≤ i → i < 18464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18456) (count := 8) (by decide +kernel)

private theorem checked18448_18464 : ∀ i, 18448 ≤ i → i < 18464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18448_18456 checked18456_18464

private theorem checked18432_18464 : ∀ i, 18432 ≤ i → i < 18464 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18432_18448 checked18448_18464

set_option maxHeartbeats 2000000 in
private theorem checked18464_18472 : ∀ i, 18464 ≤ i → i < 18472 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18464) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18472_18480 : ∀ i, 18472 ≤ i → i < 18480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18472) (count := 8) (by decide +kernel)

private theorem checked18464_18480 : ∀ i, 18464 ≤ i → i < 18480 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18464_18472 checked18472_18480

set_option maxHeartbeats 2000000 in
private theorem checked18480_18488 : ∀ i, 18480 ≤ i → i < 18488 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18480) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18488_18496 : ∀ i, 18488 ≤ i → i < 18496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18488) (count := 8) (by decide +kernel)

private theorem checked18480_18496 : ∀ i, 18480 ≤ i → i < 18496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18480_18488 checked18488_18496

private theorem checked18464_18496 : ∀ i, 18464 ≤ i → i < 18496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18464_18480 checked18480_18496

private theorem checked18432_18496 : ∀ i, 18432 ≤ i → i < 18496 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18432_18464 checked18464_18496

set_option maxHeartbeats 2000000 in
private theorem checked18496_18504 : ∀ i, 18496 ≤ i → i < 18504 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18496) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18504_18512 : ∀ i, 18504 ≤ i → i < 18512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18504) (count := 8) (by decide +kernel)

private theorem checked18496_18512 : ∀ i, 18496 ≤ i → i < 18512 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18496_18504 checked18504_18512

set_option maxHeartbeats 2000000 in
private theorem checked18512_18520 : ∀ i, 18512 ≤ i → i < 18520 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18512) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18520_18528 : ∀ i, 18520 ≤ i → i < 18528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18520) (count := 8) (by decide +kernel)

private theorem checked18512_18528 : ∀ i, 18512 ≤ i → i < 18528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18512_18520 checked18520_18528

private theorem checked18496_18528 : ∀ i, 18496 ≤ i → i < 18528 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18496_18512 checked18512_18528

set_option maxHeartbeats 2000000 in
private theorem checked18528_18536 : ∀ i, 18528 ≤ i → i < 18536 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18528) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18536_18544 : ∀ i, 18536 ≤ i → i < 18544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18536) (count := 8) (by decide +kernel)

private theorem checked18528_18544 : ∀ i, 18528 ≤ i → i < 18544 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18528_18536 checked18536_18544

set_option maxHeartbeats 2000000 in
private theorem checked18544_18552 : ∀ i, 18544 ≤ i → i < 18552 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18544) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18552_18560 : ∀ i, 18552 ≤ i → i < 18560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18552) (count := 8) (by decide +kernel)

private theorem checked18544_18560 : ∀ i, 18544 ≤ i → i < 18560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18544_18552 checked18552_18560

private theorem checked18528_18560 : ∀ i, 18528 ≤ i → i < 18560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18528_18544 checked18544_18560

private theorem checked18496_18560 : ∀ i, 18496 ≤ i → i < 18560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18496_18528 checked18528_18560

private theorem checked18432_18560 : ∀ i, 18432 ≤ i → i < 18560 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18432_18496 checked18496_18560

set_option maxHeartbeats 2000000 in
private theorem checked18560_18568 : ∀ i, 18560 ≤ i → i < 18568 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18560) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18568_18576 : ∀ i, 18568 ≤ i → i < 18576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18568) (count := 8) (by decide +kernel)

private theorem checked18560_18576 : ∀ i, 18560 ≤ i → i < 18576 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18560_18568 checked18568_18576

set_option maxHeartbeats 2000000 in
private theorem checked18576_18584 : ∀ i, 18576 ≤ i → i < 18584 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18576) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18584_18592 : ∀ i, 18584 ≤ i → i < 18592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18584) (count := 8) (by decide +kernel)

private theorem checked18576_18592 : ∀ i, 18576 ≤ i → i < 18592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18576_18584 checked18584_18592

private theorem checked18560_18592 : ∀ i, 18560 ≤ i → i < 18592 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18560_18576 checked18576_18592

set_option maxHeartbeats 2000000 in
private theorem checked18592_18600 : ∀ i, 18592 ≤ i → i < 18600 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18592) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18600_18608 : ∀ i, 18600 ≤ i → i < 18608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18600) (count := 8) (by decide +kernel)

private theorem checked18592_18608 : ∀ i, 18592 ≤ i → i < 18608 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18592_18600 checked18600_18608

set_option maxHeartbeats 2000000 in
private theorem checked18608_18616 : ∀ i, 18608 ≤ i → i < 18616 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18608) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18616_18624 : ∀ i, 18616 ≤ i → i < 18624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18616) (count := 8) (by decide +kernel)

private theorem checked18608_18624 : ∀ i, 18608 ≤ i → i < 18624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18608_18616 checked18616_18624

private theorem checked18592_18624 : ∀ i, 18592 ≤ i → i < 18624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18592_18608 checked18608_18624

private theorem checked18560_18624 : ∀ i, 18560 ≤ i → i < 18624 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18560_18592 checked18592_18624

set_option maxHeartbeats 2000000 in
private theorem checked18624_18632 : ∀ i, 18624 ≤ i → i < 18632 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18624) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18632_18640 : ∀ i, 18632 ≤ i → i < 18640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18632) (count := 8) (by decide +kernel)

private theorem checked18624_18640 : ∀ i, 18624 ≤ i → i < 18640 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18624_18632 checked18632_18640

set_option maxHeartbeats 2000000 in
private theorem checked18640_18648 : ∀ i, 18640 ≤ i → i < 18648 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18640) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18648_18656 : ∀ i, 18648 ≤ i → i < 18656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18648) (count := 8) (by decide +kernel)

private theorem checked18640_18656 : ∀ i, 18640 ≤ i → i < 18656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18640_18648 checked18648_18656

private theorem checked18624_18656 : ∀ i, 18624 ≤ i → i < 18656 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18624_18640 checked18640_18656

set_option maxHeartbeats 2000000 in
private theorem checked18656_18664 : ∀ i, 18656 ≤ i → i < 18664 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18656) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18664_18672 : ∀ i, 18664 ≤ i → i < 18672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18664) (count := 8) (by decide +kernel)

private theorem checked18656_18672 : ∀ i, 18656 ≤ i → i < 18672 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18656_18664 checked18664_18672

set_option maxHeartbeats 2000000 in
private theorem checked18672_18680 : ∀ i, 18672 ≤ i → i < 18680 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18672) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18680_18688 : ∀ i, 18680 ≤ i → i < 18688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18680) (count := 8) (by decide +kernel)

private theorem checked18672_18688 : ∀ i, 18672 ≤ i → i < 18688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18672_18680 checked18680_18688

private theorem checked18656_18688 : ∀ i, 18656 ≤ i → i < 18688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18656_18672 checked18672_18688

private theorem checked18624_18688 : ∀ i, 18624 ≤ i → i < 18688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18624_18656 checked18656_18688

private theorem checked18560_18688 : ∀ i, 18560 ≤ i → i < 18688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18560_18624 checked18624_18688

private theorem checked18432_18688 : ∀ i, 18432 ≤ i → i < 18688 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18432_18560 checked18560_18688

end Part18432

namespace Part18688

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked18688_18696 : ∀ i, 18688 ≤ i → i < 18696 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18688) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18696_18704 : ∀ i, 18696 ≤ i → i < 18704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18696) (count := 8) (by decide +kernel)

private theorem checked18688_18704 : ∀ i, 18688 ≤ i → i < 18704 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18688_18696 checked18696_18704

set_option maxHeartbeats 2000000 in
private theorem checked18704_18712 : ∀ i, 18704 ≤ i → i < 18712 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18704) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18712_18720 : ∀ i, 18712 ≤ i → i < 18720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18712) (count := 8) (by decide +kernel)

private theorem checked18704_18720 : ∀ i, 18704 ≤ i → i < 18720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18704_18712 checked18712_18720

private theorem checked18688_18720 : ∀ i, 18688 ≤ i → i < 18720 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18688_18704 checked18704_18720

set_option maxHeartbeats 2000000 in
private theorem checked18720_18728 : ∀ i, 18720 ≤ i → i < 18728 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18720) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18728_18736 : ∀ i, 18728 ≤ i → i < 18736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18728) (count := 8) (by decide +kernel)

private theorem checked18720_18736 : ∀ i, 18720 ≤ i → i < 18736 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18720_18728 checked18728_18736

set_option maxHeartbeats 2000000 in
private theorem checked18736_18744 : ∀ i, 18736 ≤ i → i < 18744 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18736) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18744_18752 : ∀ i, 18744 ≤ i → i < 18752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18744) (count := 8) (by decide +kernel)

private theorem checked18736_18752 : ∀ i, 18736 ≤ i → i < 18752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18736_18744 checked18744_18752

private theorem checked18720_18752 : ∀ i, 18720 ≤ i → i < 18752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18720_18736 checked18736_18752

private theorem checked18688_18752 : ∀ i, 18688 ≤ i → i < 18752 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18688_18720 checked18720_18752

set_option maxHeartbeats 2000000 in
private theorem checked18752_18760 : ∀ i, 18752 ≤ i → i < 18760 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18752) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18760_18768 : ∀ i, 18760 ≤ i → i < 18768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18760) (count := 8) (by decide +kernel)

private theorem checked18752_18768 : ∀ i, 18752 ≤ i → i < 18768 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18752_18760 checked18760_18768

set_option maxHeartbeats 2000000 in
private theorem checked18768_18776 : ∀ i, 18768 ≤ i → i < 18776 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18768) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18776_18784 : ∀ i, 18776 ≤ i → i < 18784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18776) (count := 8) (by decide +kernel)

private theorem checked18768_18784 : ∀ i, 18768 ≤ i → i < 18784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18768_18776 checked18776_18784

private theorem checked18752_18784 : ∀ i, 18752 ≤ i → i < 18784 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18752_18768 checked18768_18784

set_option maxHeartbeats 2000000 in
private theorem checked18784_18792 : ∀ i, 18784 ≤ i → i < 18792 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18784) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18792_18800 : ∀ i, 18792 ≤ i → i < 18800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18792) (count := 8) (by decide +kernel)

private theorem checked18784_18800 : ∀ i, 18784 ≤ i → i < 18800 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18784_18792 checked18792_18800

set_option maxHeartbeats 2000000 in
private theorem checked18800_18808 : ∀ i, 18800 ≤ i → i < 18808 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18800) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18808_18816 : ∀ i, 18808 ≤ i → i < 18816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18808) (count := 8) (by decide +kernel)

private theorem checked18800_18816 : ∀ i, 18800 ≤ i → i < 18816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18800_18808 checked18808_18816

private theorem checked18784_18816 : ∀ i, 18784 ≤ i → i < 18816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18784_18800 checked18800_18816

private theorem checked18752_18816 : ∀ i, 18752 ≤ i → i < 18816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18752_18784 checked18784_18816

private theorem checked18688_18816 : ∀ i, 18688 ≤ i → i < 18816 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18688_18752 checked18752_18816

set_option maxHeartbeats 2000000 in
private theorem checked18816_18824 : ∀ i, 18816 ≤ i → i < 18824 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18816) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18824_18832 : ∀ i, 18824 ≤ i → i < 18832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18824) (count := 8) (by decide +kernel)

private theorem checked18816_18832 : ∀ i, 18816 ≤ i → i < 18832 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18816_18824 checked18824_18832

set_option maxHeartbeats 2000000 in
private theorem checked18832_18840 : ∀ i, 18832 ≤ i → i < 18840 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18832) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18840_18848 : ∀ i, 18840 ≤ i → i < 18848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18840) (count := 8) (by decide +kernel)

private theorem checked18832_18848 : ∀ i, 18832 ≤ i → i < 18848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18832_18840 checked18840_18848

private theorem checked18816_18848 : ∀ i, 18816 ≤ i → i < 18848 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18816_18832 checked18832_18848

set_option maxHeartbeats 2000000 in
private theorem checked18848_18856 : ∀ i, 18848 ≤ i → i < 18856 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18848) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18856_18864 : ∀ i, 18856 ≤ i → i < 18864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18856) (count := 8) (by decide +kernel)

private theorem checked18848_18864 : ∀ i, 18848 ≤ i → i < 18864 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18848_18856 checked18856_18864

set_option maxHeartbeats 2000000 in
private theorem checked18864_18872 : ∀ i, 18864 ≤ i → i < 18872 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18864) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18872_18880 : ∀ i, 18872 ≤ i → i < 18880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18872) (count := 8) (by decide +kernel)

private theorem checked18864_18880 : ∀ i, 18864 ≤ i → i < 18880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18864_18872 checked18872_18880

private theorem checked18848_18880 : ∀ i, 18848 ≤ i → i < 18880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18848_18864 checked18864_18880

private theorem checked18816_18880 : ∀ i, 18816 ≤ i → i < 18880 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18816_18848 checked18848_18880

set_option maxHeartbeats 2000000 in
private theorem checked18880_18888 : ∀ i, 18880 ≤ i → i < 18888 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18880) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18888_18896 : ∀ i, 18888 ≤ i → i < 18896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18888) (count := 8) (by decide +kernel)

private theorem checked18880_18896 : ∀ i, 18880 ≤ i → i < 18896 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18880_18888 checked18888_18896

set_option maxHeartbeats 2000000 in
private theorem checked18896_18904 : ∀ i, 18896 ≤ i → i < 18904 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18896) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18904_18912 : ∀ i, 18904 ≤ i → i < 18912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18904) (count := 8) (by decide +kernel)

private theorem checked18896_18912 : ∀ i, 18896 ≤ i → i < 18912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18896_18904 checked18904_18912

private theorem checked18880_18912 : ∀ i, 18880 ≤ i → i < 18912 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18880_18896 checked18896_18912

set_option maxHeartbeats 2000000 in
private theorem checked18912_18920 : ∀ i, 18912 ≤ i → i < 18920 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18912) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18920_18928 : ∀ i, 18920 ≤ i → i < 18928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18920) (count := 8) (by decide +kernel)

private theorem checked18912_18928 : ∀ i, 18912 ≤ i → i < 18928 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18912_18920 checked18920_18928

set_option maxHeartbeats 2000000 in
private theorem checked18928_18936 : ∀ i, 18928 ≤ i → i < 18936 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18928) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18936_18944 : ∀ i, 18936 ≤ i → i < 18944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18936) (count := 8) (by decide +kernel)

private theorem checked18928_18944 : ∀ i, 18928 ≤ i → i < 18944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18928_18936 checked18936_18944

private theorem checked18912_18944 : ∀ i, 18912 ≤ i → i < 18944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18912_18928 checked18928_18944

private theorem checked18880_18944 : ∀ i, 18880 ≤ i → i < 18944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18880_18912 checked18912_18944

private theorem checked18816_18944 : ∀ i, 18816 ≤ i → i < 18944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18816_18880 checked18880_18944

private theorem checked18688_18944 : ∀ i, 18688 ≤ i → i < 18944 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18688_18816 checked18816_18944

end Part18688

namespace Part18944

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked18944_18952 : ∀ i, 18944 ≤ i → i < 18952 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18944) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18952_18960 : ∀ i, 18952 ≤ i → i < 18960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18952) (count := 8) (by decide +kernel)

private theorem checked18944_18960 : ∀ i, 18944 ≤ i → i < 18960 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18944_18952 checked18952_18960

set_option maxHeartbeats 2000000 in
private theorem checked18960_18968 : ∀ i, 18960 ≤ i → i < 18968 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18960) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18968_18976 : ∀ i, 18968 ≤ i → i < 18976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18968) (count := 8) (by decide +kernel)

private theorem checked18960_18976 : ∀ i, 18960 ≤ i → i < 18976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18960_18968 checked18968_18976

private theorem checked18944_18976 : ∀ i, 18944 ≤ i → i < 18976 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18944_18960 checked18960_18976

set_option maxHeartbeats 2000000 in
private theorem checked18976_18984 : ∀ i, 18976 ≤ i → i < 18984 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18976) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked18984_18992 : ∀ i, 18984 ≤ i → i < 18992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18984) (count := 8) (by decide +kernel)

private theorem checked18976_18992 : ∀ i, 18976 ≤ i → i < 18992 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18976_18984 checked18984_18992

set_option maxHeartbeats 2000000 in
private theorem checked18992_19000 : ∀ i, 18992 ≤ i → i < 19000 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 18992) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19000_19008 : ∀ i, 19000 ≤ i → i < 19008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19000) (count := 8) (by decide +kernel)

private theorem checked18992_19008 : ∀ i, 18992 ≤ i → i < 19008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18992_19000 checked19000_19008

private theorem checked18976_19008 : ∀ i, 18976 ≤ i → i < 19008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18976_18992 checked18992_19008

private theorem checked18944_19008 : ∀ i, 18944 ≤ i → i < 19008 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18944_18976 checked18976_19008

set_option maxHeartbeats 2000000 in
private theorem checked19008_19016 : ∀ i, 19008 ≤ i → i < 19016 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19008) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19016_19024 : ∀ i, 19016 ≤ i → i < 19024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19016) (count := 8) (by decide +kernel)

private theorem checked19008_19024 : ∀ i, 19008 ≤ i → i < 19024 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19008_19016 checked19016_19024

set_option maxHeartbeats 2000000 in
private theorem checked19024_19032 : ∀ i, 19024 ≤ i → i < 19032 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19024) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19032_19040 : ∀ i, 19032 ≤ i → i < 19040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19032) (count := 8) (by decide +kernel)

private theorem checked19024_19040 : ∀ i, 19024 ≤ i → i < 19040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19024_19032 checked19032_19040

private theorem checked19008_19040 : ∀ i, 19008 ≤ i → i < 19040 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19008_19024 checked19024_19040

set_option maxHeartbeats 2000000 in
private theorem checked19040_19048 : ∀ i, 19040 ≤ i → i < 19048 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19040) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19048_19056 : ∀ i, 19048 ≤ i → i < 19056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19048) (count := 8) (by decide +kernel)

private theorem checked19040_19056 : ∀ i, 19040 ≤ i → i < 19056 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19040_19048 checked19048_19056

set_option maxHeartbeats 2000000 in
private theorem checked19056_19064 : ∀ i, 19056 ≤ i → i < 19064 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19056) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19064_19072 : ∀ i, 19064 ≤ i → i < 19072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19064) (count := 8) (by decide +kernel)

private theorem checked19056_19072 : ∀ i, 19056 ≤ i → i < 19072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19056_19064 checked19064_19072

private theorem checked19040_19072 : ∀ i, 19040 ≤ i → i < 19072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19040_19056 checked19056_19072

private theorem checked19008_19072 : ∀ i, 19008 ≤ i → i < 19072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19008_19040 checked19040_19072

private theorem checked18944_19072 : ∀ i, 18944 ≤ i → i < 19072 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18944_19008 checked19008_19072

set_option maxHeartbeats 2000000 in
private theorem checked19072_19080 : ∀ i, 19072 ≤ i → i < 19080 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19072) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19080_19088 : ∀ i, 19080 ≤ i → i < 19088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19080) (count := 8) (by decide +kernel)

private theorem checked19072_19088 : ∀ i, 19072 ≤ i → i < 19088 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19072_19080 checked19080_19088

set_option maxHeartbeats 2000000 in
private theorem checked19088_19096 : ∀ i, 19088 ≤ i → i < 19096 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19088) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19096_19104 : ∀ i, 19096 ≤ i → i < 19104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19096) (count := 8) (by decide +kernel)

private theorem checked19088_19104 : ∀ i, 19088 ≤ i → i < 19104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19088_19096 checked19096_19104

private theorem checked19072_19104 : ∀ i, 19072 ≤ i → i < 19104 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19072_19088 checked19088_19104

set_option maxHeartbeats 2000000 in
private theorem checked19104_19112 : ∀ i, 19104 ≤ i → i < 19112 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19104) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19112_19120 : ∀ i, 19112 ≤ i → i < 19120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19112) (count := 8) (by decide +kernel)

private theorem checked19104_19120 : ∀ i, 19104 ≤ i → i < 19120 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19104_19112 checked19112_19120

set_option maxHeartbeats 2000000 in
private theorem checked19120_19128 : ∀ i, 19120 ≤ i → i < 19128 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19120) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19128_19136 : ∀ i, 19128 ≤ i → i < 19136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19128) (count := 8) (by decide +kernel)

private theorem checked19120_19136 : ∀ i, 19120 ≤ i → i < 19136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19120_19128 checked19128_19136

private theorem checked19104_19136 : ∀ i, 19104 ≤ i → i < 19136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19104_19120 checked19120_19136

private theorem checked19072_19136 : ∀ i, 19072 ≤ i → i < 19136 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19072_19104 checked19104_19136

set_option maxHeartbeats 2000000 in
private theorem checked19136_19144 : ∀ i, 19136 ≤ i → i < 19144 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19136) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19144_19152 : ∀ i, 19144 ≤ i → i < 19152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19144) (count := 8) (by decide +kernel)

private theorem checked19136_19152 : ∀ i, 19136 ≤ i → i < 19152 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19136_19144 checked19144_19152

set_option maxHeartbeats 2000000 in
private theorem checked19152_19160 : ∀ i, 19152 ≤ i → i < 19160 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19152) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19160_19168 : ∀ i, 19160 ≤ i → i < 19168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19160) (count := 8) (by decide +kernel)

private theorem checked19152_19168 : ∀ i, 19152 ≤ i → i < 19168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19152_19160 checked19160_19168

private theorem checked19136_19168 : ∀ i, 19136 ≤ i → i < 19168 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19136_19152 checked19152_19168

set_option maxHeartbeats 2000000 in
private theorem checked19168_19176 : ∀ i, 19168 ≤ i → i < 19176 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19168) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19176_19184 : ∀ i, 19176 ≤ i → i < 19184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19176) (count := 8) (by decide +kernel)

private theorem checked19168_19184 : ∀ i, 19168 ≤ i → i < 19184 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19168_19176 checked19176_19184

set_option maxHeartbeats 2000000 in
private theorem checked19184_19192 : ∀ i, 19184 ≤ i → i < 19192 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19184) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19192_19200 : ∀ i, 19192 ≤ i → i < 19200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19192) (count := 8) (by decide +kernel)

private theorem checked19184_19200 : ∀ i, 19184 ≤ i → i < 19200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19184_19192 checked19192_19200

private theorem checked19168_19200 : ∀ i, 19168 ≤ i → i < 19200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19168_19184 checked19184_19200

private theorem checked19136_19200 : ∀ i, 19136 ≤ i → i < 19200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19136_19168 checked19168_19200

private theorem checked19072_19200 : ∀ i, 19072 ≤ i → i < 19200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19072_19136 checked19136_19200

private theorem checked18944_19200 : ∀ i, 18944 ≤ i → i < 19200 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked18944_19072 checked19072_19200

end Part18944

namespace Part19200

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked19200_19208 : ∀ i, 19200 ≤ i → i < 19208 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19200) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19208_19216 : ∀ i, 19208 ≤ i → i < 19216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19208) (count := 8) (by decide +kernel)

private theorem checked19200_19216 : ∀ i, 19200 ≤ i → i < 19216 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19200_19208 checked19208_19216

set_option maxHeartbeats 2000000 in
private theorem checked19216_19224 : ∀ i, 19216 ≤ i → i < 19224 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19224_19232 : ∀ i, 19224 ≤ i → i < 19232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19224) (count := 8) (by decide +kernel)

private theorem checked19216_19232 : ∀ i, 19216 ≤ i → i < 19232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19216_19224 checked19224_19232

private theorem checked19200_19232 : ∀ i, 19200 ≤ i → i < 19232 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19200_19216 checked19216_19232

set_option maxHeartbeats 2000000 in
private theorem checked19232_19240 : ∀ i, 19232 ≤ i → i < 19240 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19240_19248 : ∀ i, 19240 ≤ i → i < 19248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19240) (count := 8) (by decide +kernel)

private theorem checked19232_19248 : ∀ i, 19232 ≤ i → i < 19248 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19232_19240 checked19240_19248

set_option maxHeartbeats 2000000 in
private theorem checked19248_19256 : ∀ i, 19248 ≤ i → i < 19256 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19256_19264 : ∀ i, 19256 ≤ i → i < 19264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19256) (count := 8) (by decide +kernel)

private theorem checked19248_19264 : ∀ i, 19248 ≤ i → i < 19264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19248_19256 checked19256_19264

private theorem checked19232_19264 : ∀ i, 19232 ≤ i → i < 19264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19232_19248 checked19248_19264

private theorem checked19200_19264 : ∀ i, 19200 ≤ i → i < 19264 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19200_19232 checked19232_19264

set_option maxHeartbeats 2000000 in
private theorem checked19264_19272 : ∀ i, 19264 ≤ i → i < 19272 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19272_19280 : ∀ i, 19272 ≤ i → i < 19280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19272) (count := 8) (by decide +kernel)

private theorem checked19264_19280 : ∀ i, 19264 ≤ i → i < 19280 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19264_19272 checked19272_19280

set_option maxHeartbeats 2000000 in
private theorem checked19280_19288 : ∀ i, 19280 ≤ i → i < 19288 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19288_19296 : ∀ i, 19288 ≤ i → i < 19296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19288) (count := 8) (by decide +kernel)

private theorem checked19280_19296 : ∀ i, 19280 ≤ i → i < 19296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19280_19288 checked19288_19296

private theorem checked19264_19296 : ∀ i, 19264 ≤ i → i < 19296 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19264_19280 checked19280_19296

set_option maxHeartbeats 2000000 in
private theorem checked19296_19304 : ∀ i, 19296 ≤ i → i < 19304 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19304_19312 : ∀ i, 19304 ≤ i → i < 19312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19304) (count := 8) (by decide +kernel)

private theorem checked19296_19312 : ∀ i, 19296 ≤ i → i < 19312 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19296_19304 checked19304_19312

set_option maxHeartbeats 2000000 in
private theorem checked19312_19320 : ∀ i, 19312 ≤ i → i < 19320 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19320_19328 : ∀ i, 19320 ≤ i → i < 19328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19320) (count := 8) (by decide +kernel)

private theorem checked19312_19328 : ∀ i, 19312 ≤ i → i < 19328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19312_19320 checked19320_19328

private theorem checked19296_19328 : ∀ i, 19296 ≤ i → i < 19328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19296_19312 checked19312_19328

private theorem checked19264_19328 : ∀ i, 19264 ≤ i → i < 19328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19264_19296 checked19296_19328

private theorem checked19200_19328 : ∀ i, 19200 ≤ i → i < 19328 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19200_19264 checked19264_19328

set_option maxHeartbeats 2000000 in
private theorem checked19328_19336 : ∀ i, 19328 ≤ i → i < 19336 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19336_19344 : ∀ i, 19336 ≤ i → i < 19344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19336) (count := 8) (by decide +kernel)

private theorem checked19328_19344 : ∀ i, 19328 ≤ i → i < 19344 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19328_19336 checked19336_19344

set_option maxHeartbeats 2000000 in
private theorem checked19344_19352 : ∀ i, 19344 ≤ i → i < 19352 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19352_19360 : ∀ i, 19352 ≤ i → i < 19360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19352) (count := 8) (by decide +kernel)

private theorem checked19344_19360 : ∀ i, 19344 ≤ i → i < 19360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19344_19352 checked19352_19360

private theorem checked19328_19360 : ∀ i, 19328 ≤ i → i < 19360 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19328_19344 checked19344_19360

set_option maxHeartbeats 2000000 in
private theorem checked19360_19368 : ∀ i, 19360 ≤ i → i < 19368 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19368_19376 : ∀ i, 19368 ≤ i → i < 19376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19368) (count := 8) (by decide +kernel)

private theorem checked19360_19376 : ∀ i, 19360 ≤ i → i < 19376 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19360_19368 checked19368_19376

set_option maxHeartbeats 2000000 in
private theorem checked19376_19384 : ∀ i, 19376 ≤ i → i < 19384 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19384_19392 : ∀ i, 19384 ≤ i → i < 19392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19384) (count := 8) (by decide +kernel)

private theorem checked19376_19392 : ∀ i, 19376 ≤ i → i < 19392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19376_19384 checked19384_19392

private theorem checked19360_19392 : ∀ i, 19360 ≤ i → i < 19392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19360_19376 checked19376_19392

private theorem checked19328_19392 : ∀ i, 19328 ≤ i → i < 19392 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19328_19360 checked19360_19392

set_option maxHeartbeats 2000000 in
private theorem checked19392_19400 : ∀ i, 19392 ≤ i → i < 19400 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19400_19408 : ∀ i, 19400 ≤ i → i < 19408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19400) (count := 8) (by decide +kernel)

private theorem checked19392_19408 : ∀ i, 19392 ≤ i → i < 19408 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19392_19400 checked19400_19408

set_option maxHeartbeats 2000000 in
private theorem checked19408_19416 : ∀ i, 19408 ≤ i → i < 19416 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19416_19424 : ∀ i, 19416 ≤ i → i < 19424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19416) (count := 8) (by decide +kernel)

private theorem checked19408_19424 : ∀ i, 19408 ≤ i → i < 19424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19408_19416 checked19416_19424

private theorem checked19392_19424 : ∀ i, 19392 ≤ i → i < 19424 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19392_19408 checked19408_19424

set_option maxHeartbeats 2000000 in
private theorem checked19424_19432 : ∀ i, 19424 ≤ i → i < 19432 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19432_19440 : ∀ i, 19432 ≤ i → i < 19440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19432) (count := 8) (by decide +kernel)

private theorem checked19424_19440 : ∀ i, 19424 ≤ i → i < 19440 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19424_19432 checked19432_19440

set_option maxHeartbeats 2000000 in
private theorem checked19440_19448 : ∀ i, 19440 ≤ i → i < 19448 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked19448_19456 : ∀ i, 19448 ≤ i → i < 19456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 19448) (count := 8) (by decide +kernel)

private theorem checked19440_19456 : ∀ i, 19440 ≤ i → i < 19456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19440_19448 checked19448_19456

private theorem checked19424_19456 : ∀ i, 19424 ≤ i → i < 19456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19424_19440 checked19440_19456

private theorem checked19392_19456 : ∀ i, 19392 ≤ i → i < 19456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19392_19424 checked19424_19456

private theorem checked19328_19456 : ∀ i, 19328 ≤ i → i < 19456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19328_19392 checked19392_19456

private theorem checked19200_19456 : ∀ i, 19200 ≤ i → i < 19456 → checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked19200_19328 checked19328_19456

end Part19200

theorem checked (i : Nat) (lo : 18432 ≤ i) (hi : i < 19456) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split Part18432.checked18432_18688
  Part18688.checked18688_18944)
  (replay_split Part18944.checked18944_19200
  Part19200.checked19200_19456)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order9From18432
