/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns98448
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns98448.checked8448_8704
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns98448

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked8448_8456 : ∀ i, 8448 ≤ i → i < 8456 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8456_8464 : ∀ i, 8456 ≤ i → i < 8464 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8456) (count := 8) rfl

private theorem checked8448_8464 : ∀ i, 8448 ≤ i → i < 8464 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8448_8456 checked8456_8464

set_option maxHeartbeats 2000000 in
private theorem checked8464_8472 : ∀ i, 8464 ≤ i → i < 8472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8472_8480 : ∀ i, 8472 ≤ i → i < 8480 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8472) (count := 8) rfl

private theorem checked8464_8480 : ∀ i, 8464 ≤ i → i < 8480 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8464_8472 checked8472_8480

private theorem checked8448_8480 : ∀ i, 8448 ≤ i → i < 8480 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8448_8464 checked8464_8480

set_option maxHeartbeats 2000000 in
private theorem checked8480_8488 : ∀ i, 8480 ≤ i → i < 8488 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8488_8496 : ∀ i, 8488 ≤ i → i < 8496 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8488) (count := 8) rfl

private theorem checked8480_8496 : ∀ i, 8480 ≤ i → i < 8496 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8480_8488 checked8488_8496

set_option maxHeartbeats 2000000 in
private theorem checked8496_8504 : ∀ i, 8496 ≤ i → i < 8504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8504_8512 : ∀ i, 8504 ≤ i → i < 8512 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8504) (count := 8) rfl

private theorem checked8496_8512 : ∀ i, 8496 ≤ i → i < 8512 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8496_8504 checked8504_8512

private theorem checked8480_8512 : ∀ i, 8480 ≤ i → i < 8512 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8480_8496 checked8496_8512

private theorem checked8448_8512 : ∀ i, 8448 ≤ i → i < 8512 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8448_8480 checked8480_8512

set_option maxHeartbeats 2000000 in
private theorem checked8512_8520 : ∀ i, 8512 ≤ i → i < 8520 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8520_8528 : ∀ i, 8520 ≤ i → i < 8528 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8520) (count := 8) rfl

private theorem checked8512_8528 : ∀ i, 8512 ≤ i → i < 8528 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8512_8520 checked8520_8528

set_option maxHeartbeats 2000000 in
private theorem checked8528_8536 : ∀ i, 8528 ≤ i → i < 8536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8536_8544 : ∀ i, 8536 ≤ i → i < 8544 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8536) (count := 8) rfl

private theorem checked8528_8544 : ∀ i, 8528 ≤ i → i < 8544 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8528_8536 checked8536_8544

private theorem checked8512_8544 : ∀ i, 8512 ≤ i → i < 8544 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8512_8528 checked8528_8544

set_option maxHeartbeats 2000000 in
private theorem checked8544_8552 : ∀ i, 8544 ≤ i → i < 8552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8552_8560 : ∀ i, 8552 ≤ i → i < 8560 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8552) (count := 8) rfl

private theorem checked8544_8560 : ∀ i, 8544 ≤ i → i < 8560 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8544_8552 checked8552_8560

set_option maxHeartbeats 2000000 in
private theorem checked8560_8568 : ∀ i, 8560 ≤ i → i < 8568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8568_8576 : ∀ i, 8568 ≤ i → i < 8576 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8568) (count := 8) rfl

private theorem checked8560_8576 : ∀ i, 8560 ≤ i → i < 8576 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8560_8568 checked8568_8576

private theorem checked8544_8576 : ∀ i, 8544 ≤ i → i < 8576 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8544_8560 checked8560_8576

private theorem checked8512_8576 : ∀ i, 8512 ≤ i → i < 8576 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8512_8544 checked8544_8576

private theorem checked8448_8576 : ∀ i, 8448 ≤ i → i < 8576 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8448_8512 checked8512_8576

set_option maxHeartbeats 2000000 in
private theorem checked8576_8584 : ∀ i, 8576 ≤ i → i < 8584 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8584_8592 : ∀ i, 8584 ≤ i → i < 8592 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8584) (count := 8) rfl

private theorem checked8576_8592 : ∀ i, 8576 ≤ i → i < 8592 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8576_8584 checked8584_8592

set_option maxHeartbeats 2000000 in
private theorem checked8592_8600 : ∀ i, 8592 ≤ i → i < 8600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8600_8608 : ∀ i, 8600 ≤ i → i < 8608 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8600) (count := 8) rfl

private theorem checked8592_8608 : ∀ i, 8592 ≤ i → i < 8608 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8592_8600 checked8600_8608

private theorem checked8576_8608 : ∀ i, 8576 ≤ i → i < 8608 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8576_8592 checked8592_8608

set_option maxHeartbeats 2000000 in
private theorem checked8608_8616 : ∀ i, 8608 ≤ i → i < 8616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8616_8624 : ∀ i, 8616 ≤ i → i < 8624 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8616) (count := 8) rfl

private theorem checked8608_8624 : ∀ i, 8608 ≤ i → i < 8624 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8608_8616 checked8616_8624

set_option maxHeartbeats 2000000 in
private theorem checked8624_8632 : ∀ i, 8624 ≤ i → i < 8632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8632_8640 : ∀ i, 8632 ≤ i → i < 8640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8632) (count := 8) rfl

private theorem checked8624_8640 : ∀ i, 8624 ≤ i → i < 8640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8624_8632 checked8632_8640

private theorem checked8608_8640 : ∀ i, 8608 ≤ i → i < 8640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8608_8624 checked8624_8640

private theorem checked8576_8640 : ∀ i, 8576 ≤ i → i < 8640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8576_8608 checked8608_8640

set_option maxHeartbeats 2000000 in
private theorem checked8640_8648 : ∀ i, 8640 ≤ i → i < 8648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8648_8656 : ∀ i, 8648 ≤ i → i < 8656 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8648) (count := 8) rfl

private theorem checked8640_8656 : ∀ i, 8640 ≤ i → i < 8656 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8640_8648 checked8648_8656

set_option maxHeartbeats 2000000 in
private theorem checked8656_8664 : ∀ i, 8656 ≤ i → i < 8664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8664_8672 : ∀ i, 8664 ≤ i → i < 8672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8664) (count := 8) rfl

private theorem checked8656_8672 : ∀ i, 8656 ≤ i → i < 8672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8656_8664 checked8664_8672

private theorem checked8640_8672 : ∀ i, 8640 ≤ i → i < 8672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8640_8656 checked8656_8672

set_option maxHeartbeats 2000000 in
private theorem checked8672_8680 : ∀ i, 8672 ≤ i → i < 8680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8680_8688 : ∀ i, 8680 ≤ i → i < 8688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8680) (count := 8) rfl

private theorem checked8672_8688 : ∀ i, 8672 ≤ i → i < 8688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8672_8680 checked8680_8688

set_option maxHeartbeats 2000000 in
private theorem checked8688_8696 : ∀ i, 8688 ≤ i → i < 8696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8696_8704 : ∀ i, 8696 ≤ i → i < 8704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8696) (count := 8) rfl

private theorem checked8688_8704 : ∀ i, 8688 ≤ i → i < 8704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8688_8696 checked8696_8704

private theorem checked8672_8704 : ∀ i, 8672 ≤ i → i < 8704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8672_8688 checked8688_8704

private theorem checked8640_8704 : ∀ i, 8640 ≤ i → i < 8704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8640_8672 checked8672_8704

private theorem checked8576_8704 : ∀ i, 8576 ≤ i → i < 8704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8576_8640 checked8640_8704

theorem checked8448_8704 : ∀ i, 8448 ≤ i → i < 8704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8448_8576 checked8576_8704

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns98448
