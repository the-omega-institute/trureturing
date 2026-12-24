/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns97424
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns97424.checked7424_7680
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns97424

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7424_7432 : ∀ i, 7424 ≤ i → i < 7432 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7432_7440 : ∀ i, 7432 ≤ i → i < 7440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7432) (count := 8) rfl

private theorem checked7424_7440 : ∀ i, 7424 ≤ i → i < 7440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7424_7432 checked7432_7440

set_option maxHeartbeats 2000000 in
private theorem checked7440_7448 : ∀ i, 7440 ≤ i → i < 7448 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7448_7456 : ∀ i, 7448 ≤ i → i < 7456 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7448) (count := 8) rfl

private theorem checked7440_7456 : ∀ i, 7440 ≤ i → i < 7456 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7440_7448 checked7448_7456

private theorem checked7424_7456 : ∀ i, 7424 ≤ i → i < 7456 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7424_7440 checked7440_7456

set_option maxHeartbeats 2000000 in
private theorem checked7456_7464 : ∀ i, 7456 ≤ i → i < 7464 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7464_7472 : ∀ i, 7464 ≤ i → i < 7472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7464) (count := 8) rfl

private theorem checked7456_7472 : ∀ i, 7456 ≤ i → i < 7472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7456_7464 checked7464_7472

set_option maxHeartbeats 2000000 in
private theorem checked7472_7480 : ∀ i, 7472 ≤ i → i < 7480 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7480_7488 : ∀ i, 7480 ≤ i → i < 7488 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7480) (count := 8) rfl

private theorem checked7472_7488 : ∀ i, 7472 ≤ i → i < 7488 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7472_7480 checked7480_7488

private theorem checked7456_7488 : ∀ i, 7456 ≤ i → i < 7488 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7456_7472 checked7472_7488

private theorem checked7424_7488 : ∀ i, 7424 ≤ i → i < 7488 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7424_7456 checked7456_7488

set_option maxHeartbeats 2000000 in
private theorem checked7488_7496 : ∀ i, 7488 ≤ i → i < 7496 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7496_7504 : ∀ i, 7496 ≤ i → i < 7504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7496) (count := 8) rfl

private theorem checked7488_7504 : ∀ i, 7488 ≤ i → i < 7504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7488_7496 checked7496_7504

set_option maxHeartbeats 2000000 in
private theorem checked7504_7512 : ∀ i, 7504 ≤ i → i < 7512 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7512_7520 : ∀ i, 7512 ≤ i → i < 7520 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7512) (count := 8) rfl

private theorem checked7504_7520 : ∀ i, 7504 ≤ i → i < 7520 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7504_7512 checked7512_7520

private theorem checked7488_7520 : ∀ i, 7488 ≤ i → i < 7520 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7488_7504 checked7504_7520

set_option maxHeartbeats 2000000 in
private theorem checked7520_7528 : ∀ i, 7520 ≤ i → i < 7528 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7528_7536 : ∀ i, 7528 ≤ i → i < 7536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7528) (count := 8) rfl

private theorem checked7520_7536 : ∀ i, 7520 ≤ i → i < 7536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7520_7528 checked7528_7536

set_option maxHeartbeats 2000000 in
private theorem checked7536_7544 : ∀ i, 7536 ≤ i → i < 7544 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7544_7552 : ∀ i, 7544 ≤ i → i < 7552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7544) (count := 8) rfl

private theorem checked7536_7552 : ∀ i, 7536 ≤ i → i < 7552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7536_7544 checked7544_7552

private theorem checked7520_7552 : ∀ i, 7520 ≤ i → i < 7552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7520_7536 checked7536_7552

private theorem checked7488_7552 : ∀ i, 7488 ≤ i → i < 7552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7488_7520 checked7520_7552

private theorem checked7424_7552 : ∀ i, 7424 ≤ i → i < 7552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7424_7488 checked7488_7552

set_option maxHeartbeats 2000000 in
private theorem checked7552_7560 : ∀ i, 7552 ≤ i → i < 7560 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7560_7568 : ∀ i, 7560 ≤ i → i < 7568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7560) (count := 8) rfl

private theorem checked7552_7568 : ∀ i, 7552 ≤ i → i < 7568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7552_7560 checked7560_7568

set_option maxHeartbeats 2000000 in
private theorem checked7568_7576 : ∀ i, 7568 ≤ i → i < 7576 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7576_7584 : ∀ i, 7576 ≤ i → i < 7584 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7576) (count := 8) rfl

private theorem checked7568_7584 : ∀ i, 7568 ≤ i → i < 7584 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7568_7576 checked7576_7584

private theorem checked7552_7584 : ∀ i, 7552 ≤ i → i < 7584 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7552_7568 checked7568_7584

set_option maxHeartbeats 2000000 in
private theorem checked7584_7592 : ∀ i, 7584 ≤ i → i < 7592 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7592_7600 : ∀ i, 7592 ≤ i → i < 7600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7592) (count := 8) rfl

private theorem checked7584_7600 : ∀ i, 7584 ≤ i → i < 7600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7584_7592 checked7592_7600

set_option maxHeartbeats 2000000 in
private theorem checked7600_7608 : ∀ i, 7600 ≤ i → i < 7608 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7608_7616 : ∀ i, 7608 ≤ i → i < 7616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7608) (count := 8) rfl

private theorem checked7600_7616 : ∀ i, 7600 ≤ i → i < 7616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7600_7608 checked7608_7616

private theorem checked7584_7616 : ∀ i, 7584 ≤ i → i < 7616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7584_7600 checked7600_7616

private theorem checked7552_7616 : ∀ i, 7552 ≤ i → i < 7616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7552_7584 checked7584_7616

set_option maxHeartbeats 2000000 in
private theorem checked7616_7624 : ∀ i, 7616 ≤ i → i < 7624 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7624_7632 : ∀ i, 7624 ≤ i → i < 7632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7624) (count := 8) rfl

private theorem checked7616_7632 : ∀ i, 7616 ≤ i → i < 7632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7616_7624 checked7624_7632

set_option maxHeartbeats 2000000 in
private theorem checked7632_7640 : ∀ i, 7632 ≤ i → i < 7640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7640_7648 : ∀ i, 7640 ≤ i → i < 7648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7640) (count := 8) rfl

private theorem checked7632_7648 : ∀ i, 7632 ≤ i → i < 7648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7632_7640 checked7640_7648

private theorem checked7616_7648 : ∀ i, 7616 ≤ i → i < 7648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7616_7632 checked7632_7648

set_option maxHeartbeats 2000000 in
private theorem checked7648_7656 : ∀ i, 7648 ≤ i → i < 7656 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7656_7664 : ∀ i, 7656 ≤ i → i < 7664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7656) (count := 8) rfl

private theorem checked7648_7664 : ∀ i, 7648 ≤ i → i < 7664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7648_7656 checked7656_7664

set_option maxHeartbeats 2000000 in
private theorem checked7664_7672 : ∀ i, 7664 ≤ i → i < 7672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7672_7680 : ∀ i, 7672 ≤ i → i < 7680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7672) (count := 8) rfl

private theorem checked7664_7680 : ∀ i, 7664 ≤ i → i < 7680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7664_7672 checked7672_7680

private theorem checked7648_7680 : ∀ i, 7648 ≤ i → i < 7680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7648_7664 checked7664_7680

private theorem checked7616_7680 : ∀ i, 7616 ≤ i → i < 7680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7616_7648 checked7648_7680

private theorem checked7552_7680 : ∀ i, 7552 ≤ i → i < 7680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7552_7616 checked7616_7680

theorem checked7424_7680 : ∀ i, 7424 ≤ i → i < 7680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7424_7552 checked7552_7680

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns97424
