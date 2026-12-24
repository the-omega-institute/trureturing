/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns94608
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns94608.checked4608_4864
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns94608

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked4608_4616 : ∀ i, 4608 ≤ i → i < 4616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4616_4624 : ∀ i, 4616 ≤ i → i < 4624 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4616) (count := 8) rfl

private theorem checked4608_4624 : ∀ i, 4608 ≤ i → i < 4624 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4608_4616 checked4616_4624

set_option maxHeartbeats 2000000 in
private theorem checked4624_4632 : ∀ i, 4624 ≤ i → i < 4632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4632_4640 : ∀ i, 4632 ≤ i → i < 4640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4632) (count := 8) rfl

private theorem checked4624_4640 : ∀ i, 4624 ≤ i → i < 4640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4624_4632 checked4632_4640

private theorem checked4608_4640 : ∀ i, 4608 ≤ i → i < 4640 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4608_4624 checked4624_4640

set_option maxHeartbeats 2000000 in
private theorem checked4640_4648 : ∀ i, 4640 ≤ i → i < 4648 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4648_4656 : ∀ i, 4648 ≤ i → i < 4656 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4648) (count := 8) rfl

private theorem checked4640_4656 : ∀ i, 4640 ≤ i → i < 4656 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4640_4648 checked4648_4656

set_option maxHeartbeats 2000000 in
private theorem checked4656_4664 : ∀ i, 4656 ≤ i → i < 4664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4664_4672 : ∀ i, 4664 ≤ i → i < 4672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4664) (count := 8) rfl

private theorem checked4656_4672 : ∀ i, 4656 ≤ i → i < 4672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4656_4664 checked4664_4672

private theorem checked4640_4672 : ∀ i, 4640 ≤ i → i < 4672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4640_4656 checked4656_4672

private theorem checked4608_4672 : ∀ i, 4608 ≤ i → i < 4672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4608_4640 checked4640_4672

set_option maxHeartbeats 2000000 in
private theorem checked4672_4680 : ∀ i, 4672 ≤ i → i < 4680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4680_4688 : ∀ i, 4680 ≤ i → i < 4688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4680) (count := 8) rfl

private theorem checked4672_4688 : ∀ i, 4672 ≤ i → i < 4688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4672_4680 checked4680_4688

set_option maxHeartbeats 2000000 in
private theorem checked4688_4696 : ∀ i, 4688 ≤ i → i < 4696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4696_4704 : ∀ i, 4696 ≤ i → i < 4704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4696) (count := 8) rfl

private theorem checked4688_4704 : ∀ i, 4688 ≤ i → i < 4704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4688_4696 checked4696_4704

private theorem checked4672_4704 : ∀ i, 4672 ≤ i → i < 4704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4672_4688 checked4688_4704

set_option maxHeartbeats 2000000 in
private theorem checked4704_4712 : ∀ i, 4704 ≤ i → i < 4712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4712_4720 : ∀ i, 4712 ≤ i → i < 4720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4712) (count := 8) rfl

private theorem checked4704_4720 : ∀ i, 4704 ≤ i → i < 4720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4704_4712 checked4712_4720

set_option maxHeartbeats 2000000 in
private theorem checked4720_4728 : ∀ i, 4720 ≤ i → i < 4728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4728_4736 : ∀ i, 4728 ≤ i → i < 4736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4728) (count := 8) rfl

private theorem checked4720_4736 : ∀ i, 4720 ≤ i → i < 4736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4720_4728 checked4728_4736

private theorem checked4704_4736 : ∀ i, 4704 ≤ i → i < 4736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4704_4720 checked4720_4736

private theorem checked4672_4736 : ∀ i, 4672 ≤ i → i < 4736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4672_4704 checked4704_4736

private theorem checked4608_4736 : ∀ i, 4608 ≤ i → i < 4736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4608_4672 checked4672_4736

set_option maxHeartbeats 2000000 in
private theorem checked4736_4744 : ∀ i, 4736 ≤ i → i < 4744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4744_4752 : ∀ i, 4744 ≤ i → i < 4752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4744) (count := 8) rfl

private theorem checked4736_4752 : ∀ i, 4736 ≤ i → i < 4752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4736_4744 checked4744_4752

set_option maxHeartbeats 2000000 in
private theorem checked4752_4760 : ∀ i, 4752 ≤ i → i < 4760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4760_4768 : ∀ i, 4760 ≤ i → i < 4768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4760) (count := 8) rfl

private theorem checked4752_4768 : ∀ i, 4752 ≤ i → i < 4768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4752_4760 checked4760_4768

private theorem checked4736_4768 : ∀ i, 4736 ≤ i → i < 4768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4736_4752 checked4752_4768

set_option maxHeartbeats 2000000 in
private theorem checked4768_4776 : ∀ i, 4768 ≤ i → i < 4776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4776_4784 : ∀ i, 4776 ≤ i → i < 4784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4776) (count := 8) rfl

private theorem checked4768_4784 : ∀ i, 4768 ≤ i → i < 4784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4768_4776 checked4776_4784

set_option maxHeartbeats 2000000 in
private theorem checked4784_4792 : ∀ i, 4784 ≤ i → i < 4792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4792_4800 : ∀ i, 4792 ≤ i → i < 4800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4792) (count := 8) rfl

private theorem checked4784_4800 : ∀ i, 4784 ≤ i → i < 4800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4784_4792 checked4792_4800

private theorem checked4768_4800 : ∀ i, 4768 ≤ i → i < 4800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4768_4784 checked4784_4800

private theorem checked4736_4800 : ∀ i, 4736 ≤ i → i < 4800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4736_4768 checked4768_4800

set_option maxHeartbeats 2000000 in
private theorem checked4800_4808 : ∀ i, 4800 ≤ i → i < 4808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4808_4816 : ∀ i, 4808 ≤ i → i < 4816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4808) (count := 8) rfl

private theorem checked4800_4816 : ∀ i, 4800 ≤ i → i < 4816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4800_4808 checked4808_4816

set_option maxHeartbeats 2000000 in
private theorem checked4816_4824 : ∀ i, 4816 ≤ i → i < 4824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4824_4832 : ∀ i, 4824 ≤ i → i < 4832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4824) (count := 8) rfl

private theorem checked4816_4832 : ∀ i, 4816 ≤ i → i < 4832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4816_4824 checked4824_4832

private theorem checked4800_4832 : ∀ i, 4800 ≤ i → i < 4832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4800_4816 checked4816_4832

set_option maxHeartbeats 2000000 in
private theorem checked4832_4840 : ∀ i, 4832 ≤ i → i < 4840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4840_4848 : ∀ i, 4840 ≤ i → i < 4848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4840) (count := 8) rfl

private theorem checked4832_4848 : ∀ i, 4832 ≤ i → i < 4848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4832_4840 checked4840_4848

set_option maxHeartbeats 2000000 in
private theorem checked4848_4856 : ∀ i, 4848 ≤ i → i < 4856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4856_4864 : ∀ i, 4856 ≤ i → i < 4864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 4856) (count := 8) rfl

private theorem checked4848_4864 : ∀ i, 4848 ≤ i → i < 4864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4848_4856 checked4856_4864

private theorem checked4832_4864 : ∀ i, 4832 ≤ i → i < 4864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4832_4848 checked4848_4864

private theorem checked4800_4864 : ∀ i, 4800 ≤ i → i < 4864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4800_4832 checked4832_4864

private theorem checked4736_4864 : ∀ i, 4736 ≤ i → i < 4864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4736_4800 checked4800_4864

theorem checked4608_4864 : ∀ i, 4608 ≤ i → i < 4864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked4608_4736 checked4736_4864

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns94608
