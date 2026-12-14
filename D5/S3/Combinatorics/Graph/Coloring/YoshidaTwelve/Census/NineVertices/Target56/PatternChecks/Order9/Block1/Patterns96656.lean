/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns96656
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns96656.checked6656_6912
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns96656

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked6656_6664 : ∀ i, 6656 ≤ i → i < 6664 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6664_6672 : ∀ i, 6664 ≤ i → i < 6672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6664) (count := 8) rfl

private theorem checked6656_6672 : ∀ i, 6656 ≤ i → i < 6672 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6656_6664 checked6664_6672

set_option maxHeartbeats 2000000 in
private theorem checked6672_6680 : ∀ i, 6672 ≤ i → i < 6680 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6680_6688 : ∀ i, 6680 ≤ i → i < 6688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6680) (count := 8) rfl

private theorem checked6672_6688 : ∀ i, 6672 ≤ i → i < 6688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6672_6680 checked6680_6688

private theorem checked6656_6688 : ∀ i, 6656 ≤ i → i < 6688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6656_6672 checked6672_6688

set_option maxHeartbeats 2000000 in
private theorem checked6688_6696 : ∀ i, 6688 ≤ i → i < 6696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6696_6704 : ∀ i, 6696 ≤ i → i < 6704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6696) (count := 8) rfl

private theorem checked6688_6704 : ∀ i, 6688 ≤ i → i < 6704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6688_6696 checked6696_6704

set_option maxHeartbeats 2000000 in
private theorem checked6704_6712 : ∀ i, 6704 ≤ i → i < 6712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6712_6720 : ∀ i, 6712 ≤ i → i < 6720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6712) (count := 8) rfl

private theorem checked6704_6720 : ∀ i, 6704 ≤ i → i < 6720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6704_6712 checked6712_6720

private theorem checked6688_6720 : ∀ i, 6688 ≤ i → i < 6720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6688_6704 checked6704_6720

private theorem checked6656_6720 : ∀ i, 6656 ≤ i → i < 6720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6656_6688 checked6688_6720

set_option maxHeartbeats 2000000 in
private theorem checked6720_6728 : ∀ i, 6720 ≤ i → i < 6728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6728_6736 : ∀ i, 6728 ≤ i → i < 6736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6728) (count := 8) rfl

private theorem checked6720_6736 : ∀ i, 6720 ≤ i → i < 6736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6720_6728 checked6728_6736

set_option maxHeartbeats 2000000 in
private theorem checked6736_6744 : ∀ i, 6736 ≤ i → i < 6744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6744_6752 : ∀ i, 6744 ≤ i → i < 6752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6744) (count := 8) rfl

private theorem checked6736_6752 : ∀ i, 6736 ≤ i → i < 6752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6736_6744 checked6744_6752

private theorem checked6720_6752 : ∀ i, 6720 ≤ i → i < 6752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6720_6736 checked6736_6752

set_option maxHeartbeats 2000000 in
private theorem checked6752_6760 : ∀ i, 6752 ≤ i → i < 6760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6760_6768 : ∀ i, 6760 ≤ i → i < 6768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6760) (count := 8) rfl

private theorem checked6752_6768 : ∀ i, 6752 ≤ i → i < 6768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6752_6760 checked6760_6768

set_option maxHeartbeats 2000000 in
private theorem checked6768_6776 : ∀ i, 6768 ≤ i → i < 6776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6776_6784 : ∀ i, 6776 ≤ i → i < 6784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6776) (count := 8) rfl

private theorem checked6768_6784 : ∀ i, 6768 ≤ i → i < 6784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6768_6776 checked6776_6784

private theorem checked6752_6784 : ∀ i, 6752 ≤ i → i < 6784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6752_6768 checked6768_6784

private theorem checked6720_6784 : ∀ i, 6720 ≤ i → i < 6784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6720_6752 checked6752_6784

private theorem checked6656_6784 : ∀ i, 6656 ≤ i → i < 6784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6656_6720 checked6720_6784

set_option maxHeartbeats 2000000 in
private theorem checked6784_6792 : ∀ i, 6784 ≤ i → i < 6792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6792_6800 : ∀ i, 6792 ≤ i → i < 6800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6792) (count := 8) rfl

private theorem checked6784_6800 : ∀ i, 6784 ≤ i → i < 6800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6784_6792 checked6792_6800

set_option maxHeartbeats 2000000 in
private theorem checked6800_6808 : ∀ i, 6800 ≤ i → i < 6808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6808_6816 : ∀ i, 6808 ≤ i → i < 6816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6808) (count := 8) rfl

private theorem checked6800_6816 : ∀ i, 6800 ≤ i → i < 6816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6800_6808 checked6808_6816

private theorem checked6784_6816 : ∀ i, 6784 ≤ i → i < 6816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6784_6800 checked6800_6816

set_option maxHeartbeats 2000000 in
private theorem checked6816_6824 : ∀ i, 6816 ≤ i → i < 6824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6824_6832 : ∀ i, 6824 ≤ i → i < 6832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6824) (count := 8) rfl

private theorem checked6816_6832 : ∀ i, 6816 ≤ i → i < 6832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6816_6824 checked6824_6832

set_option maxHeartbeats 2000000 in
private theorem checked6832_6840 : ∀ i, 6832 ≤ i → i < 6840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6840_6848 : ∀ i, 6840 ≤ i → i < 6848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6840) (count := 8) rfl

private theorem checked6832_6848 : ∀ i, 6832 ≤ i → i < 6848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6832_6840 checked6840_6848

private theorem checked6816_6848 : ∀ i, 6816 ≤ i → i < 6848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6816_6832 checked6832_6848

private theorem checked6784_6848 : ∀ i, 6784 ≤ i → i < 6848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6784_6816 checked6816_6848

set_option maxHeartbeats 2000000 in
private theorem checked6848_6856 : ∀ i, 6848 ≤ i → i < 6856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6856_6864 : ∀ i, 6856 ≤ i → i < 6864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6856) (count := 8) rfl

private theorem checked6848_6864 : ∀ i, 6848 ≤ i → i < 6864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6848_6856 checked6856_6864

set_option maxHeartbeats 2000000 in
private theorem checked6864_6872 : ∀ i, 6864 ≤ i → i < 6872 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6872_6880 : ∀ i, 6872 ≤ i → i < 6880 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6872) (count := 8) rfl

private theorem checked6864_6880 : ∀ i, 6864 ≤ i → i < 6880 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6864_6872 checked6872_6880

private theorem checked6848_6880 : ∀ i, 6848 ≤ i → i < 6880 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6848_6864 checked6864_6880

set_option maxHeartbeats 2000000 in
private theorem checked6880_6888 : ∀ i, 6880 ≤ i → i < 6888 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6888_6896 : ∀ i, 6888 ≤ i → i < 6896 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6888) (count := 8) rfl

private theorem checked6880_6896 : ∀ i, 6880 ≤ i → i < 6896 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6880_6888 checked6888_6896

set_option maxHeartbeats 2000000 in
private theorem checked6896_6904 : ∀ i, 6896 ≤ i → i < 6904 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6904_6912 : ∀ i, 6904 ≤ i → i < 6912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6904) (count := 8) rfl

private theorem checked6896_6912 : ∀ i, 6896 ≤ i → i < 6912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6896_6904 checked6904_6912

private theorem checked6880_6912 : ∀ i, 6880 ≤ i → i < 6912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6880_6896 checked6896_6912

private theorem checked6848_6912 : ∀ i, 6848 ≤ i → i < 6912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6848_6880 checked6880_6912

private theorem checked6784_6912 : ∀ i, 6784 ≤ i → i < 6912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6784_6848 checked6848_6912

theorem checked6656_6912 : ∀ i, 6656 ≤ i → i < 6912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6656_6784 checked6784_6912

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns96656
