/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns10From14336
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 14336 through 16383. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From14336

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part14336

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked14336_14344 : ∀ i, 14336 ≤ i → i < 14344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14344_14352 : ∀ i, 14344 ≤ i → i < 14352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14344) (count := 8) rfl

private theorem checked14336_14352 : ∀ i, 14336 ≤ i → i < 14352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14336_14344 checked14344_14352

set_option maxHeartbeats 2000000 in
private theorem checked14352_14360 : ∀ i, 14352 ≤ i → i < 14360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14360_14368 : ∀ i, 14360 ≤ i → i < 14368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14360) (count := 8) rfl

private theorem checked14352_14368 : ∀ i, 14352 ≤ i → i < 14368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14352_14360 checked14360_14368

private theorem checked14336_14368 : ∀ i, 14336 ≤ i → i < 14368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14336_14352 checked14352_14368

set_option maxHeartbeats 2000000 in
private theorem checked14368_14376 : ∀ i, 14368 ≤ i → i < 14376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14376_14384 : ∀ i, 14376 ≤ i → i < 14384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14376) (count := 8) rfl

private theorem checked14368_14384 : ∀ i, 14368 ≤ i → i < 14384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14368_14376 checked14376_14384

set_option maxHeartbeats 2000000 in
private theorem checked14384_14392 : ∀ i, 14384 ≤ i → i < 14392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14392_14400 : ∀ i, 14392 ≤ i → i < 14400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14392) (count := 8) rfl

private theorem checked14384_14400 : ∀ i, 14384 ≤ i → i < 14400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14384_14392 checked14392_14400

private theorem checked14368_14400 : ∀ i, 14368 ≤ i → i < 14400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14368_14384 checked14384_14400

private theorem checked14336_14400 : ∀ i, 14336 ≤ i → i < 14400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14336_14368 checked14368_14400

set_option maxHeartbeats 2000000 in
private theorem checked14400_14408 : ∀ i, 14400 ≤ i → i < 14408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14408_14416 : ∀ i, 14408 ≤ i → i < 14416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14408) (count := 8) rfl

private theorem checked14400_14416 : ∀ i, 14400 ≤ i → i < 14416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14400_14408 checked14408_14416

set_option maxHeartbeats 2000000 in
private theorem checked14416_14424 : ∀ i, 14416 ≤ i → i < 14424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14424_14432 : ∀ i, 14424 ≤ i → i < 14432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14424) (count := 8) rfl

private theorem checked14416_14432 : ∀ i, 14416 ≤ i → i < 14432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14416_14424 checked14424_14432

private theorem checked14400_14432 : ∀ i, 14400 ≤ i → i < 14432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14400_14416 checked14416_14432

set_option maxHeartbeats 2000000 in
private theorem checked14432_14440 : ∀ i, 14432 ≤ i → i < 14440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14440_14448 : ∀ i, 14440 ≤ i → i < 14448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14440) (count := 8) rfl

private theorem checked14432_14448 : ∀ i, 14432 ≤ i → i < 14448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14432_14440 checked14440_14448

set_option maxHeartbeats 2000000 in
private theorem checked14448_14456 : ∀ i, 14448 ≤ i → i < 14456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14456_14464 : ∀ i, 14456 ≤ i → i < 14464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14456) (count := 8) rfl

private theorem checked14448_14464 : ∀ i, 14448 ≤ i → i < 14464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14448_14456 checked14456_14464

private theorem checked14432_14464 : ∀ i, 14432 ≤ i → i < 14464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14432_14448 checked14448_14464

private theorem checked14400_14464 : ∀ i, 14400 ≤ i → i < 14464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14400_14432 checked14432_14464

private theorem checked14336_14464 : ∀ i, 14336 ≤ i → i < 14464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14336_14400 checked14400_14464

set_option maxHeartbeats 2000000 in
private theorem checked14464_14472 : ∀ i, 14464 ≤ i → i < 14472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14472_14480 : ∀ i, 14472 ≤ i → i < 14480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14472) (count := 8) rfl

private theorem checked14464_14480 : ∀ i, 14464 ≤ i → i < 14480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14464_14472 checked14472_14480

set_option maxHeartbeats 2000000 in
private theorem checked14480_14488 : ∀ i, 14480 ≤ i → i < 14488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14488_14496 : ∀ i, 14488 ≤ i → i < 14496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14488) (count := 8) rfl

private theorem checked14480_14496 : ∀ i, 14480 ≤ i → i < 14496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14480_14488 checked14488_14496

private theorem checked14464_14496 : ∀ i, 14464 ≤ i → i < 14496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14464_14480 checked14480_14496

set_option maxHeartbeats 2000000 in
private theorem checked14496_14504 : ∀ i, 14496 ≤ i → i < 14504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14504_14512 : ∀ i, 14504 ≤ i → i < 14512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14504) (count := 8) rfl

private theorem checked14496_14512 : ∀ i, 14496 ≤ i → i < 14512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14496_14504 checked14504_14512

set_option maxHeartbeats 2000000 in
private theorem checked14512_14520 : ∀ i, 14512 ≤ i → i < 14520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14520_14528 : ∀ i, 14520 ≤ i → i < 14528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14520) (count := 8) rfl

private theorem checked14512_14528 : ∀ i, 14512 ≤ i → i < 14528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14512_14520 checked14520_14528

private theorem checked14496_14528 : ∀ i, 14496 ≤ i → i < 14528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14496_14512 checked14512_14528

private theorem checked14464_14528 : ∀ i, 14464 ≤ i → i < 14528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14464_14496 checked14496_14528

set_option maxHeartbeats 2000000 in
private theorem checked14528_14536 : ∀ i, 14528 ≤ i → i < 14536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14536_14544 : ∀ i, 14536 ≤ i → i < 14544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14536) (count := 8) rfl

private theorem checked14528_14544 : ∀ i, 14528 ≤ i → i < 14544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14528_14536 checked14536_14544

set_option maxHeartbeats 2000000 in
private theorem checked14544_14552 : ∀ i, 14544 ≤ i → i < 14552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14552_14560 : ∀ i, 14552 ≤ i → i < 14560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14552) (count := 8) rfl

private theorem checked14544_14560 : ∀ i, 14544 ≤ i → i < 14560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14544_14552 checked14552_14560

private theorem checked14528_14560 : ∀ i, 14528 ≤ i → i < 14560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14528_14544 checked14544_14560

set_option maxHeartbeats 2000000 in
private theorem checked14560_14568 : ∀ i, 14560 ≤ i → i < 14568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14568_14576 : ∀ i, 14568 ≤ i → i < 14576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14568) (count := 8) rfl

private theorem checked14560_14576 : ∀ i, 14560 ≤ i → i < 14576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14560_14568 checked14568_14576

set_option maxHeartbeats 2000000 in
private theorem checked14576_14584 : ∀ i, 14576 ≤ i → i < 14584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14584_14592 : ∀ i, 14584 ≤ i → i < 14592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14584) (count := 8) rfl

private theorem checked14576_14592 : ∀ i, 14576 ≤ i → i < 14592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14576_14584 checked14584_14592

private theorem checked14560_14592 : ∀ i, 14560 ≤ i → i < 14592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14560_14576 checked14576_14592

private theorem checked14528_14592 : ∀ i, 14528 ≤ i → i < 14592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14528_14560 checked14560_14592

private theorem checked14464_14592 : ∀ i, 14464 ≤ i → i < 14592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14464_14528 checked14528_14592

private theorem checked14336_14592 : ∀ i, 14336 ≤ i → i < 14592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14336_14464 checked14464_14592

end Part14336

namespace Part14592

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked14592_14600 : ∀ i, 14592 ≤ i → i < 14600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14600_14608 : ∀ i, 14600 ≤ i → i < 14608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14600) (count := 8) rfl

private theorem checked14592_14608 : ∀ i, 14592 ≤ i → i < 14608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14592_14600 checked14600_14608

set_option maxHeartbeats 2000000 in
private theorem checked14608_14616 : ∀ i, 14608 ≤ i → i < 14616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14616_14624 : ∀ i, 14616 ≤ i → i < 14624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14616) (count := 8) rfl

private theorem checked14608_14624 : ∀ i, 14608 ≤ i → i < 14624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14608_14616 checked14616_14624

private theorem checked14592_14624 : ∀ i, 14592 ≤ i → i < 14624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14592_14608 checked14608_14624

set_option maxHeartbeats 2000000 in
private theorem checked14624_14632 : ∀ i, 14624 ≤ i → i < 14632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14632_14640 : ∀ i, 14632 ≤ i → i < 14640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14632) (count := 8) rfl

private theorem checked14624_14640 : ∀ i, 14624 ≤ i → i < 14640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14624_14632 checked14632_14640

set_option maxHeartbeats 2000000 in
private theorem checked14640_14648 : ∀ i, 14640 ≤ i → i < 14648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14648_14656 : ∀ i, 14648 ≤ i → i < 14656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14648) (count := 8) rfl

private theorem checked14640_14656 : ∀ i, 14640 ≤ i → i < 14656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14640_14648 checked14648_14656

private theorem checked14624_14656 : ∀ i, 14624 ≤ i → i < 14656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14624_14640 checked14640_14656

private theorem checked14592_14656 : ∀ i, 14592 ≤ i → i < 14656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14592_14624 checked14624_14656

set_option maxHeartbeats 2000000 in
private theorem checked14656_14664 : ∀ i, 14656 ≤ i → i < 14664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14664_14672 : ∀ i, 14664 ≤ i → i < 14672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14664) (count := 8) rfl

private theorem checked14656_14672 : ∀ i, 14656 ≤ i → i < 14672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14656_14664 checked14664_14672

set_option maxHeartbeats 2000000 in
private theorem checked14672_14680 : ∀ i, 14672 ≤ i → i < 14680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14680_14688 : ∀ i, 14680 ≤ i → i < 14688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14680) (count := 8) rfl

private theorem checked14672_14688 : ∀ i, 14672 ≤ i → i < 14688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14672_14680 checked14680_14688

private theorem checked14656_14688 : ∀ i, 14656 ≤ i → i < 14688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14656_14672 checked14672_14688

set_option maxHeartbeats 2000000 in
private theorem checked14688_14696 : ∀ i, 14688 ≤ i → i < 14696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14696_14704 : ∀ i, 14696 ≤ i → i < 14704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14696) (count := 8) rfl

private theorem checked14688_14704 : ∀ i, 14688 ≤ i → i < 14704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14688_14696 checked14696_14704

set_option maxHeartbeats 2000000 in
private theorem checked14704_14712 : ∀ i, 14704 ≤ i → i < 14712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14712_14720 : ∀ i, 14712 ≤ i → i < 14720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14712) (count := 8) rfl

private theorem checked14704_14720 : ∀ i, 14704 ≤ i → i < 14720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14704_14712 checked14712_14720

private theorem checked14688_14720 : ∀ i, 14688 ≤ i → i < 14720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14688_14704 checked14704_14720

private theorem checked14656_14720 : ∀ i, 14656 ≤ i → i < 14720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14656_14688 checked14688_14720

private theorem checked14592_14720 : ∀ i, 14592 ≤ i → i < 14720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14592_14656 checked14656_14720

set_option maxHeartbeats 2000000 in
private theorem checked14720_14728 : ∀ i, 14720 ≤ i → i < 14728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14728_14736 : ∀ i, 14728 ≤ i → i < 14736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14728) (count := 8) rfl

private theorem checked14720_14736 : ∀ i, 14720 ≤ i → i < 14736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14720_14728 checked14728_14736

set_option maxHeartbeats 2000000 in
private theorem checked14736_14744 : ∀ i, 14736 ≤ i → i < 14744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14744_14752 : ∀ i, 14744 ≤ i → i < 14752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14744) (count := 8) rfl

private theorem checked14736_14752 : ∀ i, 14736 ≤ i → i < 14752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14736_14744 checked14744_14752

private theorem checked14720_14752 : ∀ i, 14720 ≤ i → i < 14752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14720_14736 checked14736_14752

set_option maxHeartbeats 2000000 in
private theorem checked14752_14760 : ∀ i, 14752 ≤ i → i < 14760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14760_14768 : ∀ i, 14760 ≤ i → i < 14768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14760) (count := 8) rfl

private theorem checked14752_14768 : ∀ i, 14752 ≤ i → i < 14768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14752_14760 checked14760_14768

set_option maxHeartbeats 2000000 in
private theorem checked14768_14776 : ∀ i, 14768 ≤ i → i < 14776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14776_14784 : ∀ i, 14776 ≤ i → i < 14784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14776) (count := 8) rfl

private theorem checked14768_14784 : ∀ i, 14768 ≤ i → i < 14784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14768_14776 checked14776_14784

private theorem checked14752_14784 : ∀ i, 14752 ≤ i → i < 14784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14752_14768 checked14768_14784

private theorem checked14720_14784 : ∀ i, 14720 ≤ i → i < 14784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14720_14752 checked14752_14784

set_option maxHeartbeats 2000000 in
private theorem checked14784_14792 : ∀ i, 14784 ≤ i → i < 14792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14792_14800 : ∀ i, 14792 ≤ i → i < 14800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14792) (count := 8) rfl

private theorem checked14784_14800 : ∀ i, 14784 ≤ i → i < 14800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14784_14792 checked14792_14800

set_option maxHeartbeats 2000000 in
private theorem checked14800_14808 : ∀ i, 14800 ≤ i → i < 14808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14808_14816 : ∀ i, 14808 ≤ i → i < 14816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14808) (count := 8) rfl

private theorem checked14800_14816 : ∀ i, 14800 ≤ i → i < 14816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14800_14808 checked14808_14816

private theorem checked14784_14816 : ∀ i, 14784 ≤ i → i < 14816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14784_14800 checked14800_14816

set_option maxHeartbeats 2000000 in
private theorem checked14816_14824 : ∀ i, 14816 ≤ i → i < 14824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14824_14832 : ∀ i, 14824 ≤ i → i < 14832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14824) (count := 8) rfl

private theorem checked14816_14832 : ∀ i, 14816 ≤ i → i < 14832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14816_14824 checked14824_14832

set_option maxHeartbeats 2000000 in
private theorem checked14832_14840 : ∀ i, 14832 ≤ i → i < 14840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14840_14848 : ∀ i, 14840 ≤ i → i < 14848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14840) (count := 8) rfl

private theorem checked14832_14848 : ∀ i, 14832 ≤ i → i < 14848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14832_14840 checked14840_14848

private theorem checked14816_14848 : ∀ i, 14816 ≤ i → i < 14848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14816_14832 checked14832_14848

private theorem checked14784_14848 : ∀ i, 14784 ≤ i → i < 14848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14784_14816 checked14816_14848

private theorem checked14720_14848 : ∀ i, 14720 ≤ i → i < 14848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14720_14784 checked14784_14848

private theorem checked14592_14848 : ∀ i, 14592 ≤ i → i < 14848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14592_14720 checked14720_14848

end Part14592

namespace Part14848

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked14848_14856 : ∀ i, 14848 ≤ i → i < 14856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14856_14864 : ∀ i, 14856 ≤ i → i < 14864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14856) (count := 8) rfl

private theorem checked14848_14864 : ∀ i, 14848 ≤ i → i < 14864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14848_14856 checked14856_14864

set_option maxHeartbeats 2000000 in
private theorem checked14864_14872 : ∀ i, 14864 ≤ i → i < 14872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14872_14880 : ∀ i, 14872 ≤ i → i < 14880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14872) (count := 8) rfl

private theorem checked14864_14880 : ∀ i, 14864 ≤ i → i < 14880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14864_14872 checked14872_14880

private theorem checked14848_14880 : ∀ i, 14848 ≤ i → i < 14880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14848_14864 checked14864_14880

set_option maxHeartbeats 2000000 in
private theorem checked14880_14888 : ∀ i, 14880 ≤ i → i < 14888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14888_14896 : ∀ i, 14888 ≤ i → i < 14896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14888) (count := 8) rfl

private theorem checked14880_14896 : ∀ i, 14880 ≤ i → i < 14896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14880_14888 checked14888_14896

set_option maxHeartbeats 2000000 in
private theorem checked14896_14904 : ∀ i, 14896 ≤ i → i < 14904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14904_14912 : ∀ i, 14904 ≤ i → i < 14912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14904) (count := 8) rfl

private theorem checked14896_14912 : ∀ i, 14896 ≤ i → i < 14912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14896_14904 checked14904_14912

private theorem checked14880_14912 : ∀ i, 14880 ≤ i → i < 14912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14880_14896 checked14896_14912

private theorem checked14848_14912 : ∀ i, 14848 ≤ i → i < 14912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14848_14880 checked14880_14912

set_option maxHeartbeats 2000000 in
private theorem checked14912_14920 : ∀ i, 14912 ≤ i → i < 14920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14920_14928 : ∀ i, 14920 ≤ i → i < 14928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14920) (count := 8) rfl

private theorem checked14912_14928 : ∀ i, 14912 ≤ i → i < 14928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14912_14920 checked14920_14928

set_option maxHeartbeats 2000000 in
private theorem checked14928_14936 : ∀ i, 14928 ≤ i → i < 14936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14936_14944 : ∀ i, 14936 ≤ i → i < 14944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14936) (count := 8) rfl

private theorem checked14928_14944 : ∀ i, 14928 ≤ i → i < 14944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14928_14936 checked14936_14944

private theorem checked14912_14944 : ∀ i, 14912 ≤ i → i < 14944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14912_14928 checked14928_14944

set_option maxHeartbeats 2000000 in
private theorem checked14944_14952 : ∀ i, 14944 ≤ i → i < 14952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14952_14960 : ∀ i, 14952 ≤ i → i < 14960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14952) (count := 8) rfl

private theorem checked14944_14960 : ∀ i, 14944 ≤ i → i < 14960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14944_14952 checked14952_14960

set_option maxHeartbeats 2000000 in
private theorem checked14960_14968 : ∀ i, 14960 ≤ i → i < 14968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14968_14976 : ∀ i, 14968 ≤ i → i < 14976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14968) (count := 8) rfl

private theorem checked14960_14976 : ∀ i, 14960 ≤ i → i < 14976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14960_14968 checked14968_14976

private theorem checked14944_14976 : ∀ i, 14944 ≤ i → i < 14976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14944_14960 checked14960_14976

private theorem checked14912_14976 : ∀ i, 14912 ≤ i → i < 14976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14912_14944 checked14944_14976

private theorem checked14848_14976 : ∀ i, 14848 ≤ i → i < 14976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14848_14912 checked14912_14976

set_option maxHeartbeats 2000000 in
private theorem checked14976_14984 : ∀ i, 14976 ≤ i → i < 14984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked14984_14992 : ∀ i, 14984 ≤ i → i < 14992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14984) (count := 8) rfl

private theorem checked14976_14992 : ∀ i, 14976 ≤ i → i < 14992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14976_14984 checked14984_14992

set_option maxHeartbeats 2000000 in
private theorem checked14992_15000 : ∀ i, 14992 ≤ i → i < 15000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 14992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15000_15008 : ∀ i, 15000 ≤ i → i < 15008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15000) (count := 8) rfl

private theorem checked14992_15008 : ∀ i, 14992 ≤ i → i < 15008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14992_15000 checked15000_15008

private theorem checked14976_15008 : ∀ i, 14976 ≤ i → i < 15008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14976_14992 checked14992_15008

set_option maxHeartbeats 2000000 in
private theorem checked15008_15016 : ∀ i, 15008 ≤ i → i < 15016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15016_15024 : ∀ i, 15016 ≤ i → i < 15024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15016) (count := 8) rfl

private theorem checked15008_15024 : ∀ i, 15008 ≤ i → i < 15024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15008_15016 checked15016_15024

set_option maxHeartbeats 2000000 in
private theorem checked15024_15032 : ∀ i, 15024 ≤ i → i < 15032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15032_15040 : ∀ i, 15032 ≤ i → i < 15040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15032) (count := 8) rfl

private theorem checked15024_15040 : ∀ i, 15024 ≤ i → i < 15040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15024_15032 checked15032_15040

private theorem checked15008_15040 : ∀ i, 15008 ≤ i → i < 15040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15008_15024 checked15024_15040

private theorem checked14976_15040 : ∀ i, 14976 ≤ i → i < 15040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14976_15008 checked15008_15040

set_option maxHeartbeats 2000000 in
private theorem checked15040_15048 : ∀ i, 15040 ≤ i → i < 15048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15048_15056 : ∀ i, 15048 ≤ i → i < 15056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15048) (count := 8) rfl

private theorem checked15040_15056 : ∀ i, 15040 ≤ i → i < 15056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15040_15048 checked15048_15056

set_option maxHeartbeats 2000000 in
private theorem checked15056_15064 : ∀ i, 15056 ≤ i → i < 15064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15064_15072 : ∀ i, 15064 ≤ i → i < 15072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15064) (count := 8) rfl

private theorem checked15056_15072 : ∀ i, 15056 ≤ i → i < 15072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15056_15064 checked15064_15072

private theorem checked15040_15072 : ∀ i, 15040 ≤ i → i < 15072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15040_15056 checked15056_15072

set_option maxHeartbeats 2000000 in
private theorem checked15072_15080 : ∀ i, 15072 ≤ i → i < 15080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15080_15088 : ∀ i, 15080 ≤ i → i < 15088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15080) (count := 8) rfl

private theorem checked15072_15088 : ∀ i, 15072 ≤ i → i < 15088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15072_15080 checked15080_15088

set_option maxHeartbeats 2000000 in
private theorem checked15088_15096 : ∀ i, 15088 ≤ i → i < 15096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15096_15104 : ∀ i, 15096 ≤ i → i < 15104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15096) (count := 8) rfl

private theorem checked15088_15104 : ∀ i, 15088 ≤ i → i < 15104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15088_15096 checked15096_15104

private theorem checked15072_15104 : ∀ i, 15072 ≤ i → i < 15104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15072_15088 checked15088_15104

private theorem checked15040_15104 : ∀ i, 15040 ≤ i → i < 15104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15040_15072 checked15072_15104

private theorem checked14976_15104 : ∀ i, 14976 ≤ i → i < 15104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14976_15040 checked15040_15104

private theorem checked14848_15104 : ∀ i, 14848 ≤ i → i < 15104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked14848_14976 checked14976_15104

end Part14848

namespace Part15104

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked15104_15112 : ∀ i, 15104 ≤ i → i < 15112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15112_15120 : ∀ i, 15112 ≤ i → i < 15120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15112) (count := 8) rfl

private theorem checked15104_15120 : ∀ i, 15104 ≤ i → i < 15120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15104_15112 checked15112_15120

set_option maxHeartbeats 2000000 in
private theorem checked15120_15128 : ∀ i, 15120 ≤ i → i < 15128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15128_15136 : ∀ i, 15128 ≤ i → i < 15136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15128) (count := 8) rfl

private theorem checked15120_15136 : ∀ i, 15120 ≤ i → i < 15136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15120_15128 checked15128_15136

private theorem checked15104_15136 : ∀ i, 15104 ≤ i → i < 15136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15104_15120 checked15120_15136

set_option maxHeartbeats 2000000 in
private theorem checked15136_15144 : ∀ i, 15136 ≤ i → i < 15144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15144_15152 : ∀ i, 15144 ≤ i → i < 15152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15144) (count := 8) rfl

private theorem checked15136_15152 : ∀ i, 15136 ≤ i → i < 15152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15136_15144 checked15144_15152

set_option maxHeartbeats 2000000 in
private theorem checked15152_15160 : ∀ i, 15152 ≤ i → i < 15160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15160_15168 : ∀ i, 15160 ≤ i → i < 15168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15160) (count := 8) rfl

private theorem checked15152_15168 : ∀ i, 15152 ≤ i → i < 15168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15152_15160 checked15160_15168

private theorem checked15136_15168 : ∀ i, 15136 ≤ i → i < 15168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15136_15152 checked15152_15168

private theorem checked15104_15168 : ∀ i, 15104 ≤ i → i < 15168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15104_15136 checked15136_15168

set_option maxHeartbeats 2000000 in
private theorem checked15168_15176 : ∀ i, 15168 ≤ i → i < 15176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15176_15184 : ∀ i, 15176 ≤ i → i < 15184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15176) (count := 8) rfl

private theorem checked15168_15184 : ∀ i, 15168 ≤ i → i < 15184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15168_15176 checked15176_15184

set_option maxHeartbeats 2000000 in
private theorem checked15184_15192 : ∀ i, 15184 ≤ i → i < 15192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15192_15200 : ∀ i, 15192 ≤ i → i < 15200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15192) (count := 8) rfl

private theorem checked15184_15200 : ∀ i, 15184 ≤ i → i < 15200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15184_15192 checked15192_15200

private theorem checked15168_15200 : ∀ i, 15168 ≤ i → i < 15200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15168_15184 checked15184_15200

set_option maxHeartbeats 2000000 in
private theorem checked15200_15208 : ∀ i, 15200 ≤ i → i < 15208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15208_15216 : ∀ i, 15208 ≤ i → i < 15216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15208) (count := 8) rfl

private theorem checked15200_15216 : ∀ i, 15200 ≤ i → i < 15216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15200_15208 checked15208_15216

set_option maxHeartbeats 2000000 in
private theorem checked15216_15224 : ∀ i, 15216 ≤ i → i < 15224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15224_15232 : ∀ i, 15224 ≤ i → i < 15232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15224) (count := 8) rfl

private theorem checked15216_15232 : ∀ i, 15216 ≤ i → i < 15232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15216_15224 checked15224_15232

private theorem checked15200_15232 : ∀ i, 15200 ≤ i → i < 15232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15200_15216 checked15216_15232

private theorem checked15168_15232 : ∀ i, 15168 ≤ i → i < 15232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15168_15200 checked15200_15232

private theorem checked15104_15232 : ∀ i, 15104 ≤ i → i < 15232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15104_15168 checked15168_15232

set_option maxHeartbeats 2000000 in
private theorem checked15232_15240 : ∀ i, 15232 ≤ i → i < 15240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15240_15248 : ∀ i, 15240 ≤ i → i < 15248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15240) (count := 8) rfl

private theorem checked15232_15248 : ∀ i, 15232 ≤ i → i < 15248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15232_15240 checked15240_15248

set_option maxHeartbeats 2000000 in
private theorem checked15248_15256 : ∀ i, 15248 ≤ i → i < 15256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15256_15264 : ∀ i, 15256 ≤ i → i < 15264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15256) (count := 8) rfl

private theorem checked15248_15264 : ∀ i, 15248 ≤ i → i < 15264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15248_15256 checked15256_15264

private theorem checked15232_15264 : ∀ i, 15232 ≤ i → i < 15264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15232_15248 checked15248_15264

set_option maxHeartbeats 2000000 in
private theorem checked15264_15272 : ∀ i, 15264 ≤ i → i < 15272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15272_15280 : ∀ i, 15272 ≤ i → i < 15280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15272) (count := 8) rfl

private theorem checked15264_15280 : ∀ i, 15264 ≤ i → i < 15280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15264_15272 checked15272_15280

set_option maxHeartbeats 2000000 in
private theorem checked15280_15288 : ∀ i, 15280 ≤ i → i < 15288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15288_15296 : ∀ i, 15288 ≤ i → i < 15296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15288) (count := 8) rfl

private theorem checked15280_15296 : ∀ i, 15280 ≤ i → i < 15296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15280_15288 checked15288_15296

private theorem checked15264_15296 : ∀ i, 15264 ≤ i → i < 15296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15264_15280 checked15280_15296

private theorem checked15232_15296 : ∀ i, 15232 ≤ i → i < 15296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15232_15264 checked15264_15296

set_option maxHeartbeats 2000000 in
private theorem checked15296_15304 : ∀ i, 15296 ≤ i → i < 15304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15304_15312 : ∀ i, 15304 ≤ i → i < 15312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15304) (count := 8) rfl

private theorem checked15296_15312 : ∀ i, 15296 ≤ i → i < 15312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15296_15304 checked15304_15312

set_option maxHeartbeats 2000000 in
private theorem checked15312_15320 : ∀ i, 15312 ≤ i → i < 15320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15320_15328 : ∀ i, 15320 ≤ i → i < 15328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15320) (count := 8) rfl

private theorem checked15312_15328 : ∀ i, 15312 ≤ i → i < 15328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15312_15320 checked15320_15328

private theorem checked15296_15328 : ∀ i, 15296 ≤ i → i < 15328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15296_15312 checked15312_15328

set_option maxHeartbeats 2000000 in
private theorem checked15328_15336 : ∀ i, 15328 ≤ i → i < 15336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15336_15344 : ∀ i, 15336 ≤ i → i < 15344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15336) (count := 8) rfl

private theorem checked15328_15344 : ∀ i, 15328 ≤ i → i < 15344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15328_15336 checked15336_15344

set_option maxHeartbeats 2000000 in
private theorem checked15344_15352 : ∀ i, 15344 ≤ i → i < 15352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15352_15360 : ∀ i, 15352 ≤ i → i < 15360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15352) (count := 8) rfl

private theorem checked15344_15360 : ∀ i, 15344 ≤ i → i < 15360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15344_15352 checked15352_15360

private theorem checked15328_15360 : ∀ i, 15328 ≤ i → i < 15360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15328_15344 checked15344_15360

private theorem checked15296_15360 : ∀ i, 15296 ≤ i → i < 15360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15296_15328 checked15328_15360

private theorem checked15232_15360 : ∀ i, 15232 ≤ i → i < 15360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15232_15296 checked15296_15360

private theorem checked15104_15360 : ∀ i, 15104 ≤ i → i < 15360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15104_15232 checked15232_15360

end Part15104

namespace Part15360

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked15360_15368 : ∀ i, 15360 ≤ i → i < 15368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15368_15376 : ∀ i, 15368 ≤ i → i < 15376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15368) (count := 8) rfl

private theorem checked15360_15376 : ∀ i, 15360 ≤ i → i < 15376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15360_15368 checked15368_15376

set_option maxHeartbeats 2000000 in
private theorem checked15376_15384 : ∀ i, 15376 ≤ i → i < 15384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15384_15392 : ∀ i, 15384 ≤ i → i < 15392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15384) (count := 8) rfl

private theorem checked15376_15392 : ∀ i, 15376 ≤ i → i < 15392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15376_15384 checked15384_15392

private theorem checked15360_15392 : ∀ i, 15360 ≤ i → i < 15392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15360_15376 checked15376_15392

set_option maxHeartbeats 2000000 in
private theorem checked15392_15400 : ∀ i, 15392 ≤ i → i < 15400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15400_15408 : ∀ i, 15400 ≤ i → i < 15408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15400) (count := 8) rfl

private theorem checked15392_15408 : ∀ i, 15392 ≤ i → i < 15408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15392_15400 checked15400_15408

set_option maxHeartbeats 2000000 in
private theorem checked15408_15416 : ∀ i, 15408 ≤ i → i < 15416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15416_15424 : ∀ i, 15416 ≤ i → i < 15424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15416) (count := 8) rfl

private theorem checked15408_15424 : ∀ i, 15408 ≤ i → i < 15424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15408_15416 checked15416_15424

private theorem checked15392_15424 : ∀ i, 15392 ≤ i → i < 15424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15392_15408 checked15408_15424

private theorem checked15360_15424 : ∀ i, 15360 ≤ i → i < 15424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15360_15392 checked15392_15424

set_option maxHeartbeats 2000000 in
private theorem checked15424_15432 : ∀ i, 15424 ≤ i → i < 15432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15432_15440 : ∀ i, 15432 ≤ i → i < 15440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15432) (count := 8) rfl

private theorem checked15424_15440 : ∀ i, 15424 ≤ i → i < 15440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15424_15432 checked15432_15440

set_option maxHeartbeats 2000000 in
private theorem checked15440_15448 : ∀ i, 15440 ≤ i → i < 15448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15448_15456 : ∀ i, 15448 ≤ i → i < 15456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15448) (count := 8) rfl

private theorem checked15440_15456 : ∀ i, 15440 ≤ i → i < 15456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15440_15448 checked15448_15456

private theorem checked15424_15456 : ∀ i, 15424 ≤ i → i < 15456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15424_15440 checked15440_15456

set_option maxHeartbeats 2000000 in
private theorem checked15456_15464 : ∀ i, 15456 ≤ i → i < 15464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15464_15472 : ∀ i, 15464 ≤ i → i < 15472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15464) (count := 8) rfl

private theorem checked15456_15472 : ∀ i, 15456 ≤ i → i < 15472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15456_15464 checked15464_15472

set_option maxHeartbeats 2000000 in
private theorem checked15472_15480 : ∀ i, 15472 ≤ i → i < 15480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15480_15488 : ∀ i, 15480 ≤ i → i < 15488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15480) (count := 8) rfl

private theorem checked15472_15488 : ∀ i, 15472 ≤ i → i < 15488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15472_15480 checked15480_15488

private theorem checked15456_15488 : ∀ i, 15456 ≤ i → i < 15488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15456_15472 checked15472_15488

private theorem checked15424_15488 : ∀ i, 15424 ≤ i → i < 15488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15424_15456 checked15456_15488

private theorem checked15360_15488 : ∀ i, 15360 ≤ i → i < 15488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15360_15424 checked15424_15488

set_option maxHeartbeats 2000000 in
private theorem checked15488_15496 : ∀ i, 15488 ≤ i → i < 15496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15496_15504 : ∀ i, 15496 ≤ i → i < 15504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15496) (count := 8) rfl

private theorem checked15488_15504 : ∀ i, 15488 ≤ i → i < 15504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15488_15496 checked15496_15504

set_option maxHeartbeats 2000000 in
private theorem checked15504_15512 : ∀ i, 15504 ≤ i → i < 15512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15512_15520 : ∀ i, 15512 ≤ i → i < 15520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15512) (count := 8) rfl

private theorem checked15504_15520 : ∀ i, 15504 ≤ i → i < 15520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15504_15512 checked15512_15520

private theorem checked15488_15520 : ∀ i, 15488 ≤ i → i < 15520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15488_15504 checked15504_15520

set_option maxHeartbeats 2000000 in
private theorem checked15520_15528 : ∀ i, 15520 ≤ i → i < 15528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15528_15536 : ∀ i, 15528 ≤ i → i < 15536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15528) (count := 8) rfl

private theorem checked15520_15536 : ∀ i, 15520 ≤ i → i < 15536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15520_15528 checked15528_15536

set_option maxHeartbeats 2000000 in
private theorem checked15536_15544 : ∀ i, 15536 ≤ i → i < 15544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15544_15552 : ∀ i, 15544 ≤ i → i < 15552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15544) (count := 8) rfl

private theorem checked15536_15552 : ∀ i, 15536 ≤ i → i < 15552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15536_15544 checked15544_15552

private theorem checked15520_15552 : ∀ i, 15520 ≤ i → i < 15552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15520_15536 checked15536_15552

private theorem checked15488_15552 : ∀ i, 15488 ≤ i → i < 15552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15488_15520 checked15520_15552

set_option maxHeartbeats 2000000 in
private theorem checked15552_15560 : ∀ i, 15552 ≤ i → i < 15560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15560_15568 : ∀ i, 15560 ≤ i → i < 15568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15560) (count := 8) rfl

private theorem checked15552_15568 : ∀ i, 15552 ≤ i → i < 15568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15552_15560 checked15560_15568

set_option maxHeartbeats 2000000 in
private theorem checked15568_15576 : ∀ i, 15568 ≤ i → i < 15576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15576_15584 : ∀ i, 15576 ≤ i → i < 15584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15576) (count := 8) rfl

private theorem checked15568_15584 : ∀ i, 15568 ≤ i → i < 15584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15568_15576 checked15576_15584

private theorem checked15552_15584 : ∀ i, 15552 ≤ i → i < 15584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15552_15568 checked15568_15584

set_option maxHeartbeats 2000000 in
private theorem checked15584_15592 : ∀ i, 15584 ≤ i → i < 15592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15592_15600 : ∀ i, 15592 ≤ i → i < 15600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15592) (count := 8) rfl

private theorem checked15584_15600 : ∀ i, 15584 ≤ i → i < 15600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15584_15592 checked15592_15600

set_option maxHeartbeats 2000000 in
private theorem checked15600_15608 : ∀ i, 15600 ≤ i → i < 15608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15608_15616 : ∀ i, 15608 ≤ i → i < 15616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15608) (count := 8) rfl

private theorem checked15600_15616 : ∀ i, 15600 ≤ i → i < 15616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15600_15608 checked15608_15616

private theorem checked15584_15616 : ∀ i, 15584 ≤ i → i < 15616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15584_15600 checked15600_15616

private theorem checked15552_15616 : ∀ i, 15552 ≤ i → i < 15616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15552_15584 checked15584_15616

private theorem checked15488_15616 : ∀ i, 15488 ≤ i → i < 15616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15488_15552 checked15552_15616

private theorem checked15360_15616 : ∀ i, 15360 ≤ i → i < 15616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15360_15488 checked15488_15616

end Part15360

namespace Part15616

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked15616_15624 : ∀ i, 15616 ≤ i → i < 15624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15624_15632 : ∀ i, 15624 ≤ i → i < 15632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15624) (count := 8) rfl

private theorem checked15616_15632 : ∀ i, 15616 ≤ i → i < 15632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15616_15624 checked15624_15632

set_option maxHeartbeats 2000000 in
private theorem checked15632_15640 : ∀ i, 15632 ≤ i → i < 15640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15640_15648 : ∀ i, 15640 ≤ i → i < 15648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15640) (count := 8) rfl

private theorem checked15632_15648 : ∀ i, 15632 ≤ i → i < 15648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15632_15640 checked15640_15648

private theorem checked15616_15648 : ∀ i, 15616 ≤ i → i < 15648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15616_15632 checked15632_15648

set_option maxHeartbeats 2000000 in
private theorem checked15648_15656 : ∀ i, 15648 ≤ i → i < 15656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15656_15664 : ∀ i, 15656 ≤ i → i < 15664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15656) (count := 8) rfl

private theorem checked15648_15664 : ∀ i, 15648 ≤ i → i < 15664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15648_15656 checked15656_15664

set_option maxHeartbeats 2000000 in
private theorem checked15664_15672 : ∀ i, 15664 ≤ i → i < 15672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15672_15680 : ∀ i, 15672 ≤ i → i < 15680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15672) (count := 8) rfl

private theorem checked15664_15680 : ∀ i, 15664 ≤ i → i < 15680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15664_15672 checked15672_15680

private theorem checked15648_15680 : ∀ i, 15648 ≤ i → i < 15680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15648_15664 checked15664_15680

private theorem checked15616_15680 : ∀ i, 15616 ≤ i → i < 15680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15616_15648 checked15648_15680

set_option maxHeartbeats 2000000 in
private theorem checked15680_15688 : ∀ i, 15680 ≤ i → i < 15688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15688_15696 : ∀ i, 15688 ≤ i → i < 15696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15688) (count := 8) rfl

private theorem checked15680_15696 : ∀ i, 15680 ≤ i → i < 15696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15680_15688 checked15688_15696

set_option maxHeartbeats 2000000 in
private theorem checked15696_15704 : ∀ i, 15696 ≤ i → i < 15704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15704_15712 : ∀ i, 15704 ≤ i → i < 15712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15704) (count := 8) rfl

private theorem checked15696_15712 : ∀ i, 15696 ≤ i → i < 15712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15696_15704 checked15704_15712

private theorem checked15680_15712 : ∀ i, 15680 ≤ i → i < 15712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15680_15696 checked15696_15712

set_option maxHeartbeats 2000000 in
private theorem checked15712_15720 : ∀ i, 15712 ≤ i → i < 15720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15720_15728 : ∀ i, 15720 ≤ i → i < 15728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15720) (count := 8) rfl

private theorem checked15712_15728 : ∀ i, 15712 ≤ i → i < 15728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15712_15720 checked15720_15728

set_option maxHeartbeats 2000000 in
private theorem checked15728_15736 : ∀ i, 15728 ≤ i → i < 15736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15736_15744 : ∀ i, 15736 ≤ i → i < 15744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15736) (count := 8) rfl

private theorem checked15728_15744 : ∀ i, 15728 ≤ i → i < 15744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15728_15736 checked15736_15744

private theorem checked15712_15744 : ∀ i, 15712 ≤ i → i < 15744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15712_15728 checked15728_15744

private theorem checked15680_15744 : ∀ i, 15680 ≤ i → i < 15744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15680_15712 checked15712_15744

private theorem checked15616_15744 : ∀ i, 15616 ≤ i → i < 15744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15616_15680 checked15680_15744

set_option maxHeartbeats 2000000 in
private theorem checked15744_15752 : ∀ i, 15744 ≤ i → i < 15752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15752_15760 : ∀ i, 15752 ≤ i → i < 15760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15752) (count := 8) rfl

private theorem checked15744_15760 : ∀ i, 15744 ≤ i → i < 15760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15744_15752 checked15752_15760

set_option maxHeartbeats 2000000 in
private theorem checked15760_15768 : ∀ i, 15760 ≤ i → i < 15768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15768_15776 : ∀ i, 15768 ≤ i → i < 15776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15768) (count := 8) rfl

private theorem checked15760_15776 : ∀ i, 15760 ≤ i → i < 15776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15760_15768 checked15768_15776

private theorem checked15744_15776 : ∀ i, 15744 ≤ i → i < 15776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15744_15760 checked15760_15776

set_option maxHeartbeats 2000000 in
private theorem checked15776_15784 : ∀ i, 15776 ≤ i → i < 15784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15784_15792 : ∀ i, 15784 ≤ i → i < 15792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15784) (count := 8) rfl

private theorem checked15776_15792 : ∀ i, 15776 ≤ i → i < 15792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15776_15784 checked15784_15792

set_option maxHeartbeats 2000000 in
private theorem checked15792_15800 : ∀ i, 15792 ≤ i → i < 15800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15800_15808 : ∀ i, 15800 ≤ i → i < 15808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15800) (count := 8) rfl

private theorem checked15792_15808 : ∀ i, 15792 ≤ i → i < 15808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15792_15800 checked15800_15808

private theorem checked15776_15808 : ∀ i, 15776 ≤ i → i < 15808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15776_15792 checked15792_15808

private theorem checked15744_15808 : ∀ i, 15744 ≤ i → i < 15808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15744_15776 checked15776_15808

set_option maxHeartbeats 2000000 in
private theorem checked15808_15816 : ∀ i, 15808 ≤ i → i < 15816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15816_15824 : ∀ i, 15816 ≤ i → i < 15824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15816) (count := 8) rfl

private theorem checked15808_15824 : ∀ i, 15808 ≤ i → i < 15824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15808_15816 checked15816_15824

set_option maxHeartbeats 2000000 in
private theorem checked15824_15832 : ∀ i, 15824 ≤ i → i < 15832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15832_15840 : ∀ i, 15832 ≤ i → i < 15840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15832) (count := 8) rfl

private theorem checked15824_15840 : ∀ i, 15824 ≤ i → i < 15840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15824_15832 checked15832_15840

private theorem checked15808_15840 : ∀ i, 15808 ≤ i → i < 15840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15808_15824 checked15824_15840

set_option maxHeartbeats 2000000 in
private theorem checked15840_15848 : ∀ i, 15840 ≤ i → i < 15848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15848_15856 : ∀ i, 15848 ≤ i → i < 15856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15848) (count := 8) rfl

private theorem checked15840_15856 : ∀ i, 15840 ≤ i → i < 15856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15840_15848 checked15848_15856

set_option maxHeartbeats 2000000 in
private theorem checked15856_15864 : ∀ i, 15856 ≤ i → i < 15864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15864_15872 : ∀ i, 15864 ≤ i → i < 15872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15864) (count := 8) rfl

private theorem checked15856_15872 : ∀ i, 15856 ≤ i → i < 15872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15856_15864 checked15864_15872

private theorem checked15840_15872 : ∀ i, 15840 ≤ i → i < 15872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15840_15856 checked15856_15872

private theorem checked15808_15872 : ∀ i, 15808 ≤ i → i < 15872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15808_15840 checked15840_15872

private theorem checked15744_15872 : ∀ i, 15744 ≤ i → i < 15872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15744_15808 checked15808_15872

private theorem checked15616_15872 : ∀ i, 15616 ≤ i → i < 15872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15616_15744 checked15744_15872

end Part15616

namespace Part15872

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked15872_15880 : ∀ i, 15872 ≤ i → i < 15880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15880_15888 : ∀ i, 15880 ≤ i → i < 15888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15880) (count := 8) rfl

private theorem checked15872_15888 : ∀ i, 15872 ≤ i → i < 15888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15872_15880 checked15880_15888

set_option maxHeartbeats 2000000 in
private theorem checked15888_15896 : ∀ i, 15888 ≤ i → i < 15896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15896_15904 : ∀ i, 15896 ≤ i → i < 15904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15896) (count := 8) rfl

private theorem checked15888_15904 : ∀ i, 15888 ≤ i → i < 15904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15888_15896 checked15896_15904

private theorem checked15872_15904 : ∀ i, 15872 ≤ i → i < 15904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15872_15888 checked15888_15904

set_option maxHeartbeats 2000000 in
private theorem checked15904_15912 : ∀ i, 15904 ≤ i → i < 15912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15912_15920 : ∀ i, 15912 ≤ i → i < 15920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15912) (count := 8) rfl

private theorem checked15904_15920 : ∀ i, 15904 ≤ i → i < 15920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15904_15912 checked15912_15920

set_option maxHeartbeats 2000000 in
private theorem checked15920_15928 : ∀ i, 15920 ≤ i → i < 15928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15928_15936 : ∀ i, 15928 ≤ i → i < 15936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15928) (count := 8) rfl

private theorem checked15920_15936 : ∀ i, 15920 ≤ i → i < 15936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15920_15928 checked15928_15936

private theorem checked15904_15936 : ∀ i, 15904 ≤ i → i < 15936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15904_15920 checked15920_15936

private theorem checked15872_15936 : ∀ i, 15872 ≤ i → i < 15936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15872_15904 checked15904_15936

set_option maxHeartbeats 2000000 in
private theorem checked15936_15944 : ∀ i, 15936 ≤ i → i < 15944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15944_15952 : ∀ i, 15944 ≤ i → i < 15952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15944) (count := 8) rfl

private theorem checked15936_15952 : ∀ i, 15936 ≤ i → i < 15952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15936_15944 checked15944_15952

set_option maxHeartbeats 2000000 in
private theorem checked15952_15960 : ∀ i, 15952 ≤ i → i < 15960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15960_15968 : ∀ i, 15960 ≤ i → i < 15968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15960) (count := 8) rfl

private theorem checked15952_15968 : ∀ i, 15952 ≤ i → i < 15968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15952_15960 checked15960_15968

private theorem checked15936_15968 : ∀ i, 15936 ≤ i → i < 15968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15936_15952 checked15952_15968

set_option maxHeartbeats 2000000 in
private theorem checked15968_15976 : ∀ i, 15968 ≤ i → i < 15976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15976_15984 : ∀ i, 15976 ≤ i → i < 15984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15976) (count := 8) rfl

private theorem checked15968_15984 : ∀ i, 15968 ≤ i → i < 15984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15968_15976 checked15976_15984

set_option maxHeartbeats 2000000 in
private theorem checked15984_15992 : ∀ i, 15984 ≤ i → i < 15992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked15992_16000 : ∀ i, 15992 ≤ i → i < 16000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 15992) (count := 8) rfl

private theorem checked15984_16000 : ∀ i, 15984 ≤ i → i < 16000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15984_15992 checked15992_16000

private theorem checked15968_16000 : ∀ i, 15968 ≤ i → i < 16000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15968_15984 checked15984_16000

private theorem checked15936_16000 : ∀ i, 15936 ≤ i → i < 16000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15936_15968 checked15968_16000

private theorem checked15872_16000 : ∀ i, 15872 ≤ i → i < 16000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15872_15936 checked15936_16000

set_option maxHeartbeats 2000000 in
private theorem checked16000_16008 : ∀ i, 16000 ≤ i → i < 16008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16008_16016 : ∀ i, 16008 ≤ i → i < 16016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16008) (count := 8) rfl

private theorem checked16000_16016 : ∀ i, 16000 ≤ i → i < 16016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16000_16008 checked16008_16016

set_option maxHeartbeats 2000000 in
private theorem checked16016_16024 : ∀ i, 16016 ≤ i → i < 16024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16024_16032 : ∀ i, 16024 ≤ i → i < 16032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16024) (count := 8) rfl

private theorem checked16016_16032 : ∀ i, 16016 ≤ i → i < 16032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16016_16024 checked16024_16032

private theorem checked16000_16032 : ∀ i, 16000 ≤ i → i < 16032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16000_16016 checked16016_16032

set_option maxHeartbeats 2000000 in
private theorem checked16032_16040 : ∀ i, 16032 ≤ i → i < 16040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16040_16048 : ∀ i, 16040 ≤ i → i < 16048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16040) (count := 8) rfl

private theorem checked16032_16048 : ∀ i, 16032 ≤ i → i < 16048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16032_16040 checked16040_16048

set_option maxHeartbeats 2000000 in
private theorem checked16048_16056 : ∀ i, 16048 ≤ i → i < 16056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16056_16064 : ∀ i, 16056 ≤ i → i < 16064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16056) (count := 8) rfl

private theorem checked16048_16064 : ∀ i, 16048 ≤ i → i < 16064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16048_16056 checked16056_16064

private theorem checked16032_16064 : ∀ i, 16032 ≤ i → i < 16064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16032_16048 checked16048_16064

private theorem checked16000_16064 : ∀ i, 16000 ≤ i → i < 16064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16000_16032 checked16032_16064

set_option maxHeartbeats 2000000 in
private theorem checked16064_16072 : ∀ i, 16064 ≤ i → i < 16072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16072_16080 : ∀ i, 16072 ≤ i → i < 16080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16072) (count := 8) rfl

private theorem checked16064_16080 : ∀ i, 16064 ≤ i → i < 16080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16064_16072 checked16072_16080

set_option maxHeartbeats 2000000 in
private theorem checked16080_16088 : ∀ i, 16080 ≤ i → i < 16088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16088_16096 : ∀ i, 16088 ≤ i → i < 16096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16088) (count := 8) rfl

private theorem checked16080_16096 : ∀ i, 16080 ≤ i → i < 16096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16080_16088 checked16088_16096

private theorem checked16064_16096 : ∀ i, 16064 ≤ i → i < 16096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16064_16080 checked16080_16096

set_option maxHeartbeats 2000000 in
private theorem checked16096_16104 : ∀ i, 16096 ≤ i → i < 16104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16104_16112 : ∀ i, 16104 ≤ i → i < 16112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16104) (count := 8) rfl

private theorem checked16096_16112 : ∀ i, 16096 ≤ i → i < 16112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16096_16104 checked16104_16112

set_option maxHeartbeats 2000000 in
private theorem checked16112_16120 : ∀ i, 16112 ≤ i → i < 16120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16120_16128 : ∀ i, 16120 ≤ i → i < 16128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16120) (count := 8) rfl

private theorem checked16112_16128 : ∀ i, 16112 ≤ i → i < 16128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16112_16120 checked16120_16128

private theorem checked16096_16128 : ∀ i, 16096 ≤ i → i < 16128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16096_16112 checked16112_16128

private theorem checked16064_16128 : ∀ i, 16064 ≤ i → i < 16128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16064_16096 checked16096_16128

private theorem checked16000_16128 : ∀ i, 16000 ≤ i → i < 16128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16000_16064 checked16064_16128

private theorem checked15872_16128 : ∀ i, 15872 ≤ i → i < 16128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked15872_16000 checked16000_16128

end Part15872

namespace Part16128

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked16128_16136 : ∀ i, 16128 ≤ i → i < 16136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16136_16144 : ∀ i, 16136 ≤ i → i < 16144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16136) (count := 8) rfl

private theorem checked16128_16144 : ∀ i, 16128 ≤ i → i < 16144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16128_16136 checked16136_16144

set_option maxHeartbeats 2000000 in
private theorem checked16144_16152 : ∀ i, 16144 ≤ i → i < 16152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16152_16160 : ∀ i, 16152 ≤ i → i < 16160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16152) (count := 8) rfl

private theorem checked16144_16160 : ∀ i, 16144 ≤ i → i < 16160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16144_16152 checked16152_16160

private theorem checked16128_16160 : ∀ i, 16128 ≤ i → i < 16160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16128_16144 checked16144_16160

set_option maxHeartbeats 2000000 in
private theorem checked16160_16168 : ∀ i, 16160 ≤ i → i < 16168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16168_16176 : ∀ i, 16168 ≤ i → i < 16176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16168) (count := 8) rfl

private theorem checked16160_16176 : ∀ i, 16160 ≤ i → i < 16176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16160_16168 checked16168_16176

set_option maxHeartbeats 2000000 in
private theorem checked16176_16184 : ∀ i, 16176 ≤ i → i < 16184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16184_16192 : ∀ i, 16184 ≤ i → i < 16192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16184) (count := 8) rfl

private theorem checked16176_16192 : ∀ i, 16176 ≤ i → i < 16192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16176_16184 checked16184_16192

private theorem checked16160_16192 : ∀ i, 16160 ≤ i → i < 16192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16160_16176 checked16176_16192

private theorem checked16128_16192 : ∀ i, 16128 ≤ i → i < 16192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16128_16160 checked16160_16192

set_option maxHeartbeats 2000000 in
private theorem checked16192_16200 : ∀ i, 16192 ≤ i → i < 16200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16200_16208 : ∀ i, 16200 ≤ i → i < 16208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16200) (count := 8) rfl

private theorem checked16192_16208 : ∀ i, 16192 ≤ i → i < 16208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16192_16200 checked16200_16208

set_option maxHeartbeats 2000000 in
private theorem checked16208_16216 : ∀ i, 16208 ≤ i → i < 16216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16216_16224 : ∀ i, 16216 ≤ i → i < 16224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16216) (count := 8) rfl

private theorem checked16208_16224 : ∀ i, 16208 ≤ i → i < 16224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16208_16216 checked16216_16224

private theorem checked16192_16224 : ∀ i, 16192 ≤ i → i < 16224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16192_16208 checked16208_16224

set_option maxHeartbeats 2000000 in
private theorem checked16224_16232 : ∀ i, 16224 ≤ i → i < 16232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16232_16240 : ∀ i, 16232 ≤ i → i < 16240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16232) (count := 8) rfl

private theorem checked16224_16240 : ∀ i, 16224 ≤ i → i < 16240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16224_16232 checked16232_16240

set_option maxHeartbeats 2000000 in
private theorem checked16240_16248 : ∀ i, 16240 ≤ i → i < 16248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16248_16256 : ∀ i, 16248 ≤ i → i < 16256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16248) (count := 8) rfl

private theorem checked16240_16256 : ∀ i, 16240 ≤ i → i < 16256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16240_16248 checked16248_16256

private theorem checked16224_16256 : ∀ i, 16224 ≤ i → i < 16256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16224_16240 checked16240_16256

private theorem checked16192_16256 : ∀ i, 16192 ≤ i → i < 16256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16192_16224 checked16224_16256

private theorem checked16128_16256 : ∀ i, 16128 ≤ i → i < 16256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16128_16192 checked16192_16256

set_option maxHeartbeats 2000000 in
private theorem checked16256_16264 : ∀ i, 16256 ≤ i → i < 16264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16264_16272 : ∀ i, 16264 ≤ i → i < 16272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16264) (count := 8) rfl

private theorem checked16256_16272 : ∀ i, 16256 ≤ i → i < 16272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16256_16264 checked16264_16272

set_option maxHeartbeats 2000000 in
private theorem checked16272_16280 : ∀ i, 16272 ≤ i → i < 16280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16280_16288 : ∀ i, 16280 ≤ i → i < 16288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16280) (count := 8) rfl

private theorem checked16272_16288 : ∀ i, 16272 ≤ i → i < 16288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16272_16280 checked16280_16288

private theorem checked16256_16288 : ∀ i, 16256 ≤ i → i < 16288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16256_16272 checked16272_16288

set_option maxHeartbeats 2000000 in
private theorem checked16288_16296 : ∀ i, 16288 ≤ i → i < 16296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16296_16304 : ∀ i, 16296 ≤ i → i < 16304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16296) (count := 8) rfl

private theorem checked16288_16304 : ∀ i, 16288 ≤ i → i < 16304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16288_16296 checked16296_16304

set_option maxHeartbeats 2000000 in
private theorem checked16304_16312 : ∀ i, 16304 ≤ i → i < 16312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16312_16320 : ∀ i, 16312 ≤ i → i < 16320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16312) (count := 8) rfl

private theorem checked16304_16320 : ∀ i, 16304 ≤ i → i < 16320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16304_16312 checked16312_16320

private theorem checked16288_16320 : ∀ i, 16288 ≤ i → i < 16320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16288_16304 checked16304_16320

private theorem checked16256_16320 : ∀ i, 16256 ≤ i → i < 16320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16256_16288 checked16288_16320

set_option maxHeartbeats 2000000 in
private theorem checked16320_16328 : ∀ i, 16320 ≤ i → i < 16328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16328_16336 : ∀ i, 16328 ≤ i → i < 16336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16328) (count := 8) rfl

private theorem checked16320_16336 : ∀ i, 16320 ≤ i → i < 16336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16320_16328 checked16328_16336

set_option maxHeartbeats 2000000 in
private theorem checked16336_16344 : ∀ i, 16336 ≤ i → i < 16344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16344_16352 : ∀ i, 16344 ≤ i → i < 16352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16344) (count := 8) rfl

private theorem checked16336_16352 : ∀ i, 16336 ≤ i → i < 16352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16336_16344 checked16344_16352

private theorem checked16320_16352 : ∀ i, 16320 ≤ i → i < 16352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16320_16336 checked16336_16352

set_option maxHeartbeats 2000000 in
private theorem checked16352_16360 : ∀ i, 16352 ≤ i → i < 16360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16360_16368 : ∀ i, 16360 ≤ i → i < 16368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16360) (count := 8) rfl

private theorem checked16352_16368 : ∀ i, 16352 ≤ i → i < 16368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16352_16360 checked16360_16368

set_option maxHeartbeats 2000000 in
private theorem checked16368_16376 : ∀ i, 16368 ≤ i → i < 16376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked16376_16384 : ∀ i, 16376 ≤ i → i < 16384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 16376) (count := 8) rfl

private theorem checked16368_16384 : ∀ i, 16368 ≤ i → i < 16384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16368_16376 checked16376_16384

private theorem checked16352_16384 : ∀ i, 16352 ≤ i → i < 16384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16352_16368 checked16368_16384

private theorem checked16320_16384 : ∀ i, 16320 ≤ i → i < 16384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16320_16352 checked16352_16384

private theorem checked16256_16384 : ∀ i, 16256 ≤ i → i < 16384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16256_16320 checked16320_16384

private theorem checked16128_16384 : ∀ i, 16128 ≤ i → i < 16384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked16128_16256 checked16256_16384

end Part16128

theorem checked (i : Nat) (lo : 14336 ≤ i) (hi : i < 16384) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split (replay_split Part14336.checked14336_14592
  Part14592.checked14592_14848)
  (replay_split Part14848.checked14848_15104
  Part15104.checked15104_15360))
  (replay_split (replay_split Part15360.checked15360_15616
  Part15616.checked15616_15872)
  (replay_split Part15872.checked15872_16128
  Part16128.checked16128_16384))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From14336
