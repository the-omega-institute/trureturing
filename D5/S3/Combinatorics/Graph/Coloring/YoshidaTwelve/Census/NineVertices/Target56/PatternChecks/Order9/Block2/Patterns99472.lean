/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns99472
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns99472.checked9472_9728
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns99472

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9472_9480 : ∀ i, 9472 ≤ i → i < 9480 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9480_9488 : ∀ i, 9480 ≤ i → i < 9488 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9480) (count := 8) rfl

private theorem checked9472_9488 : ∀ i, 9472 ≤ i → i < 9488 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9472_9480 checked9480_9488

set_option maxHeartbeats 2000000 in
private theorem checked9488_9496 : ∀ i, 9488 ≤ i → i < 9496 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9496_9504 : ∀ i, 9496 ≤ i → i < 9504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9496) (count := 8) rfl

private theorem checked9488_9504 : ∀ i, 9488 ≤ i → i < 9504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9488_9496 checked9496_9504

private theorem checked9472_9504 : ∀ i, 9472 ≤ i → i < 9504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9472_9488 checked9488_9504

set_option maxHeartbeats 2000000 in
private theorem checked9504_9512 : ∀ i, 9504 ≤ i → i < 9512 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9512_9520 : ∀ i, 9512 ≤ i → i < 9520 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9512) (count := 8) rfl

private theorem checked9504_9520 : ∀ i, 9504 ≤ i → i < 9520 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9504_9512 checked9512_9520

set_option maxHeartbeats 2000000 in
private theorem checked9520_9528 : ∀ i, 9520 ≤ i → i < 9528 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9528_9536 : ∀ i, 9528 ≤ i → i < 9536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9528) (count := 8) rfl

private theorem checked9520_9536 : ∀ i, 9520 ≤ i → i < 9536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9520_9528 checked9528_9536

private theorem checked9504_9536 : ∀ i, 9504 ≤ i → i < 9536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9504_9520 checked9520_9536

private theorem checked9472_9536 : ∀ i, 9472 ≤ i → i < 9536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9472_9504 checked9504_9536

set_option maxHeartbeats 2000000 in
private theorem checked9536_9544 : ∀ i, 9536 ≤ i → i < 9544 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9544_9552 : ∀ i, 9544 ≤ i → i < 9552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9544) (count := 8) rfl

private theorem checked9536_9552 : ∀ i, 9536 ≤ i → i < 9552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9536_9544 checked9544_9552

set_option maxHeartbeats 2000000 in
private theorem checked9552_9560 : ∀ i, 9552 ≤ i → i < 9560 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9560_9568 : ∀ i, 9560 ≤ i → i < 9568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9560) (count := 8) rfl

private theorem checked9552_9568 : ∀ i, 9552 ≤ i → i < 9568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9552_9560 checked9560_9568

private theorem checked9536_9568 : ∀ i, 9536 ≤ i → i < 9568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9536_9552 checked9552_9568

set_option maxHeartbeats 2000000 in
private theorem checked9568_9576 : ∀ i, 9568 ≤ i → i < 9576 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9576_9584 : ∀ i, 9576 ≤ i → i < 9584 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9576) (count := 8) rfl

private theorem checked9568_9584 : ∀ i, 9568 ≤ i → i < 9584 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9568_9576 checked9576_9584

set_option maxHeartbeats 2000000 in
private theorem checked9584_9592 : ∀ i, 9584 ≤ i → i < 9592 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9592_9600 : ∀ i, 9592 ≤ i → i < 9600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9592) (count := 8) rfl

private theorem checked9584_9600 : ∀ i, 9584 ≤ i → i < 9600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9584_9592 checked9592_9600

private theorem checked9568_9600 : ∀ i, 9568 ≤ i → i < 9600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9568_9584 checked9584_9600

private theorem checked9536_9600 : ∀ i, 9536 ≤ i → i < 9600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9536_9568 checked9568_9600

private theorem checked9472_9600 : ∀ i, 9472 ≤ i → i < 9600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9472_9536 checked9536_9600

set_option maxHeartbeats 2000000 in
private theorem checked9600_9608 : ∀ i, 9600 ≤ i → i < 9608 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9608_9616 : ∀ i, 9608 ≤ i → i < 9616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9608) (count := 8) rfl

private theorem checked9600_9616 : ∀ i, 9600 ≤ i → i < 9616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9600_9608 checked9608_9616

set_option maxHeartbeats 2000000 in
private theorem checked9616_9624 : ∀ i, 9616 ≤ i → i < 9624 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9624_9632 : ∀ i, 9624 ≤ i → i < 9632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9624) (count := 8) rfl

private theorem checked9616_9632 : ∀ i, 9616 ≤ i → i < 9632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9616_9624 checked9624_9632

private theorem checked9600_9632 : ∀ i, 9600 ≤ i → i < 9632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9600_9616 checked9616_9632

set_option maxHeartbeats 2000000 in
private theorem checked9632_9640 : ∀ i, 9632 ≤ i → i < 9640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9640_9648 : ∀ i, 9640 ≤ i → i < 9648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9640) (count := 8) rfl

private theorem checked9632_9648 : ∀ i, 9632 ≤ i → i < 9648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9632_9640 checked9640_9648

set_option maxHeartbeats 2000000 in
private theorem checked9648_9656 : ∀ i, 9648 ≤ i → i < 9656 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9656_9664 : ∀ i, 9656 ≤ i → i < 9664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9656) (count := 8) rfl

private theorem checked9648_9664 : ∀ i, 9648 ≤ i → i < 9664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9648_9656 checked9656_9664

private theorem checked9632_9664 : ∀ i, 9632 ≤ i → i < 9664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9632_9648 checked9648_9664

private theorem checked9600_9664 : ∀ i, 9600 ≤ i → i < 9664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9600_9632 checked9632_9664

set_option maxHeartbeats 2000000 in
private theorem checked9664_9672 : ∀ i, 9664 ≤ i → i < 9672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9672_9680 : ∀ i, 9672 ≤ i → i < 9680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9672) (count := 8) rfl

private theorem checked9664_9680 : ∀ i, 9664 ≤ i → i < 9680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9664_9672 checked9672_9680

set_option maxHeartbeats 2000000 in
private theorem checked9680_9688 : ∀ i, 9680 ≤ i → i < 9688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9688_9696 : ∀ i, 9688 ≤ i → i < 9696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9688) (count := 8) rfl

private theorem checked9680_9696 : ∀ i, 9680 ≤ i → i < 9696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9680_9688 checked9688_9696

private theorem checked9664_9696 : ∀ i, 9664 ≤ i → i < 9696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9664_9680 checked9680_9696

set_option maxHeartbeats 2000000 in
private theorem checked9696_9704 : ∀ i, 9696 ≤ i → i < 9704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9704_9712 : ∀ i, 9704 ≤ i → i < 9712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9704) (count := 8) rfl

private theorem checked9696_9712 : ∀ i, 9696 ≤ i → i < 9712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9696_9704 checked9704_9712

set_option maxHeartbeats 2000000 in
private theorem checked9712_9720 : ∀ i, 9712 ≤ i → i < 9720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9720_9728 : ∀ i, 9720 ≤ i → i < 9728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9720) (count := 8) rfl

private theorem checked9712_9728 : ∀ i, 9712 ≤ i → i < 9728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9712_9720 checked9720_9728

private theorem checked9696_9728 : ∀ i, 9696 ≤ i → i < 9728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9696_9712 checked9712_9728

private theorem checked9664_9728 : ∀ i, 9664 ≤ i → i < 9728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9664_9696 checked9696_9728

private theorem checked9600_9728 : ∀ i, 9600 ≤ i → i < 9728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9600_9664 checked9664_9728

theorem checked9472_9728 : ∀ i, 9472 ≤ i → i < 9728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9472_9600 checked9600_9728

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns99472
