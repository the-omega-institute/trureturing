/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block0/Patterns93584
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block0/Patterns93584.checked3584_3840
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns93584

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked3584_3592 : ∀ i, 3584 ≤ i → i < 3592 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3592_3600 : ∀ i, 3592 ≤ i → i < 3600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3592) (count := 8) rfl

private theorem checked3584_3600 : ∀ i, 3584 ≤ i → i < 3600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3584_3592 checked3592_3600

set_option maxHeartbeats 2000000 in
private theorem checked3600_3608 : ∀ i, 3600 ≤ i → i < 3608 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3608_3616 : ∀ i, 3608 ≤ i → i < 3616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3608) (count := 8) rfl

private theorem checked3600_3616 : ∀ i, 3600 ≤ i → i < 3616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3600_3608 checked3608_3616

private theorem checked3584_3616 : ∀ i, 3584 ≤ i → i < 3616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3584_3600 checked3600_3616

set_option maxHeartbeats 2000000 in
private theorem checked3616_3624 : ∀ i, 3616 ≤ i → i < 3624 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3624_3632 : ∀ i, 3624 ≤ i → i < 3632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3624) (count := 8) rfl

private theorem checked3616_3632 : ∀ i, 3616 ≤ i → i < 3632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3616_3624 checked3624_3632

set_option maxHeartbeats 2000000 in
private theorem checked3632_3640 : ∀ i, 3632 ≤ i → i < 3640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3640_3648 : ∀ i, 3640 ≤ i → i < 3648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3640) (count := 8) rfl

private theorem checked3632_3648 : ∀ i, 3632 ≤ i → i < 3648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3632_3640 checked3640_3648

private theorem checked3616_3648 : ∀ i, 3616 ≤ i → i < 3648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3616_3632 checked3632_3648

private theorem checked3584_3648 : ∀ i, 3584 ≤ i → i < 3648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3584_3616 checked3616_3648

set_option maxHeartbeats 2000000 in
private theorem checked3648_3656 : ∀ i, 3648 ≤ i → i < 3656 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3656_3664 : ∀ i, 3656 ≤ i → i < 3664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3656) (count := 8) rfl

private theorem checked3648_3664 : ∀ i, 3648 ≤ i → i < 3664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3648_3656 checked3656_3664

set_option maxHeartbeats 2000000 in
private theorem checked3664_3672 : ∀ i, 3664 ≤ i → i < 3672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3672_3680 : ∀ i, 3672 ≤ i → i < 3680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3672) (count := 8) rfl

private theorem checked3664_3680 : ∀ i, 3664 ≤ i → i < 3680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3664_3672 checked3672_3680

private theorem checked3648_3680 : ∀ i, 3648 ≤ i → i < 3680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3648_3664 checked3664_3680

set_option maxHeartbeats 2000000 in
private theorem checked3680_3688 : ∀ i, 3680 ≤ i → i < 3688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3688_3696 : ∀ i, 3688 ≤ i → i < 3696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3688) (count := 8) rfl

private theorem checked3680_3696 : ∀ i, 3680 ≤ i → i < 3696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3680_3688 checked3688_3696

set_option maxHeartbeats 2000000 in
private theorem checked3696_3704 : ∀ i, 3696 ≤ i → i < 3704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3704_3712 : ∀ i, 3704 ≤ i → i < 3712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3704) (count := 8) rfl

private theorem checked3696_3712 : ∀ i, 3696 ≤ i → i < 3712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3696_3704 checked3704_3712

private theorem checked3680_3712 : ∀ i, 3680 ≤ i → i < 3712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3680_3696 checked3696_3712

private theorem checked3648_3712 : ∀ i, 3648 ≤ i → i < 3712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3648_3680 checked3680_3712

private theorem checked3584_3712 : ∀ i, 3584 ≤ i → i < 3712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3584_3648 checked3648_3712

set_option maxHeartbeats 2000000 in
private theorem checked3712_3720 : ∀ i, 3712 ≤ i → i < 3720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3720_3728 : ∀ i, 3720 ≤ i → i < 3728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3720) (count := 8) rfl

private theorem checked3712_3728 : ∀ i, 3712 ≤ i → i < 3728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3712_3720 checked3720_3728

set_option maxHeartbeats 2000000 in
private theorem checked3728_3736 : ∀ i, 3728 ≤ i → i < 3736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3736_3744 : ∀ i, 3736 ≤ i → i < 3744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3736) (count := 8) rfl

private theorem checked3728_3744 : ∀ i, 3728 ≤ i → i < 3744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3728_3736 checked3736_3744

private theorem checked3712_3744 : ∀ i, 3712 ≤ i → i < 3744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3712_3728 checked3728_3744

set_option maxHeartbeats 2000000 in
private theorem checked3744_3752 : ∀ i, 3744 ≤ i → i < 3752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3752_3760 : ∀ i, 3752 ≤ i → i < 3760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3752) (count := 8) rfl

private theorem checked3744_3760 : ∀ i, 3744 ≤ i → i < 3760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3744_3752 checked3752_3760

set_option maxHeartbeats 2000000 in
private theorem checked3760_3768 : ∀ i, 3760 ≤ i → i < 3768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3768_3776 : ∀ i, 3768 ≤ i → i < 3776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3768) (count := 8) rfl

private theorem checked3760_3776 : ∀ i, 3760 ≤ i → i < 3776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3760_3768 checked3768_3776

private theorem checked3744_3776 : ∀ i, 3744 ≤ i → i < 3776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3744_3760 checked3760_3776

private theorem checked3712_3776 : ∀ i, 3712 ≤ i → i < 3776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3712_3744 checked3744_3776

set_option maxHeartbeats 2000000 in
private theorem checked3776_3784 : ∀ i, 3776 ≤ i → i < 3784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3784_3792 : ∀ i, 3784 ≤ i → i < 3792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3784) (count := 8) rfl

private theorem checked3776_3792 : ∀ i, 3776 ≤ i → i < 3792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3776_3784 checked3784_3792

set_option maxHeartbeats 2000000 in
private theorem checked3792_3800 : ∀ i, 3792 ≤ i → i < 3800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3800_3808 : ∀ i, 3800 ≤ i → i < 3808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3800) (count := 8) rfl

private theorem checked3792_3808 : ∀ i, 3792 ≤ i → i < 3808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3792_3800 checked3800_3808

private theorem checked3776_3808 : ∀ i, 3776 ≤ i → i < 3808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3776_3792 checked3792_3808

set_option maxHeartbeats 2000000 in
private theorem checked3808_3816 : ∀ i, 3808 ≤ i → i < 3816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3816_3824 : ∀ i, 3816 ≤ i → i < 3824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3816) (count := 8) rfl

private theorem checked3808_3824 : ∀ i, 3808 ≤ i → i < 3824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3808_3816 checked3816_3824

set_option maxHeartbeats 2000000 in
private theorem checked3824_3832 : ∀ i, 3824 ≤ i → i < 3832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3832_3840 : ∀ i, 3832 ≤ i → i < 3840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 3832) (count := 8) rfl

private theorem checked3824_3840 : ∀ i, 3824 ≤ i → i < 3840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3824_3832 checked3832_3840

private theorem checked3808_3840 : ∀ i, 3808 ≤ i → i < 3840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3808_3824 checked3824_3840

private theorem checked3776_3840 : ∀ i, 3776 ≤ i → i < 3840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3776_3808 checked3808_3840

private theorem checked3712_3840 : ∀ i, 3712 ≤ i → i < 3840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3712_3776 checked3776_3840

theorem checked3584_3840 : ∀ i, 3584 ≤ i → i < 3840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked3584_3712 checked3712_3840

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns93584
