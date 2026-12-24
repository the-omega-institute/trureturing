/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns97680
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns97680.checked7680_7936
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns97680

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7680_7688 : ∀ i, 7680 ≤ i → i < 7688 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7688_7696 : ∀ i, 7688 ≤ i → i < 7696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7688) (count := 8) rfl

private theorem checked7680_7696 : ∀ i, 7680 ≤ i → i < 7696 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7680_7688 checked7688_7696

set_option maxHeartbeats 2000000 in
private theorem checked7696_7704 : ∀ i, 7696 ≤ i → i < 7704 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7704_7712 : ∀ i, 7704 ≤ i → i < 7712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7704) (count := 8) rfl

private theorem checked7696_7712 : ∀ i, 7696 ≤ i → i < 7712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7696_7704 checked7704_7712

private theorem checked7680_7712 : ∀ i, 7680 ≤ i → i < 7712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7680_7696 checked7696_7712

set_option maxHeartbeats 2000000 in
private theorem checked7712_7720 : ∀ i, 7712 ≤ i → i < 7720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7720_7728 : ∀ i, 7720 ≤ i → i < 7728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7720) (count := 8) rfl

private theorem checked7712_7728 : ∀ i, 7712 ≤ i → i < 7728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7712_7720 checked7720_7728

set_option maxHeartbeats 2000000 in
private theorem checked7728_7736 : ∀ i, 7728 ≤ i → i < 7736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7736_7744 : ∀ i, 7736 ≤ i → i < 7744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7736) (count := 8) rfl

private theorem checked7728_7744 : ∀ i, 7728 ≤ i → i < 7744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7728_7736 checked7736_7744

private theorem checked7712_7744 : ∀ i, 7712 ≤ i → i < 7744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7712_7728 checked7728_7744

private theorem checked7680_7744 : ∀ i, 7680 ≤ i → i < 7744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7680_7712 checked7712_7744

set_option maxHeartbeats 2000000 in
private theorem checked7744_7752 : ∀ i, 7744 ≤ i → i < 7752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7752_7760 : ∀ i, 7752 ≤ i → i < 7760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7752) (count := 8) rfl

private theorem checked7744_7760 : ∀ i, 7744 ≤ i → i < 7760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7744_7752 checked7752_7760

set_option maxHeartbeats 2000000 in
private theorem checked7760_7768 : ∀ i, 7760 ≤ i → i < 7768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7768_7776 : ∀ i, 7768 ≤ i → i < 7776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7768) (count := 8) rfl

private theorem checked7760_7776 : ∀ i, 7760 ≤ i → i < 7776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7760_7768 checked7768_7776

private theorem checked7744_7776 : ∀ i, 7744 ≤ i → i < 7776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7744_7760 checked7760_7776

set_option maxHeartbeats 2000000 in
private theorem checked7776_7784 : ∀ i, 7776 ≤ i → i < 7784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7784_7792 : ∀ i, 7784 ≤ i → i < 7792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7784) (count := 8) rfl

private theorem checked7776_7792 : ∀ i, 7776 ≤ i → i < 7792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7776_7784 checked7784_7792

set_option maxHeartbeats 2000000 in
private theorem checked7792_7800 : ∀ i, 7792 ≤ i → i < 7800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7800_7808 : ∀ i, 7800 ≤ i → i < 7808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7800) (count := 8) rfl

private theorem checked7792_7808 : ∀ i, 7792 ≤ i → i < 7808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7792_7800 checked7800_7808

private theorem checked7776_7808 : ∀ i, 7776 ≤ i → i < 7808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7776_7792 checked7792_7808

private theorem checked7744_7808 : ∀ i, 7744 ≤ i → i < 7808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7744_7776 checked7776_7808

private theorem checked7680_7808 : ∀ i, 7680 ≤ i → i < 7808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7680_7744 checked7744_7808

set_option maxHeartbeats 2000000 in
private theorem checked7808_7816 : ∀ i, 7808 ≤ i → i < 7816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7816_7824 : ∀ i, 7816 ≤ i → i < 7824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7816) (count := 8) rfl

private theorem checked7808_7824 : ∀ i, 7808 ≤ i → i < 7824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7808_7816 checked7816_7824

set_option maxHeartbeats 2000000 in
private theorem checked7824_7832 : ∀ i, 7824 ≤ i → i < 7832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7832_7840 : ∀ i, 7832 ≤ i → i < 7840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7832) (count := 8) rfl

private theorem checked7824_7840 : ∀ i, 7824 ≤ i → i < 7840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7824_7832 checked7832_7840

private theorem checked7808_7840 : ∀ i, 7808 ≤ i → i < 7840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7808_7824 checked7824_7840

set_option maxHeartbeats 2000000 in
private theorem checked7840_7848 : ∀ i, 7840 ≤ i → i < 7848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7848_7856 : ∀ i, 7848 ≤ i → i < 7856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7848) (count := 8) rfl

private theorem checked7840_7856 : ∀ i, 7840 ≤ i → i < 7856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7840_7848 checked7848_7856

set_option maxHeartbeats 2000000 in
private theorem checked7856_7864 : ∀ i, 7856 ≤ i → i < 7864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7864_7872 : ∀ i, 7864 ≤ i → i < 7872 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7864) (count := 8) rfl

private theorem checked7856_7872 : ∀ i, 7856 ≤ i → i < 7872 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7856_7864 checked7864_7872

private theorem checked7840_7872 : ∀ i, 7840 ≤ i → i < 7872 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7840_7856 checked7856_7872

private theorem checked7808_7872 : ∀ i, 7808 ≤ i → i < 7872 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7808_7840 checked7840_7872

set_option maxHeartbeats 2000000 in
private theorem checked7872_7880 : ∀ i, 7872 ≤ i → i < 7880 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7880_7888 : ∀ i, 7880 ≤ i → i < 7888 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7880) (count := 8) rfl

private theorem checked7872_7888 : ∀ i, 7872 ≤ i → i < 7888 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7872_7880 checked7880_7888

set_option maxHeartbeats 2000000 in
private theorem checked7888_7896 : ∀ i, 7888 ≤ i → i < 7896 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7896_7904 : ∀ i, 7896 ≤ i → i < 7904 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7896) (count := 8) rfl

private theorem checked7888_7904 : ∀ i, 7888 ≤ i → i < 7904 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7888_7896 checked7896_7904

private theorem checked7872_7904 : ∀ i, 7872 ≤ i → i < 7904 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7872_7888 checked7888_7904

set_option maxHeartbeats 2000000 in
private theorem checked7904_7912 : ∀ i, 7904 ≤ i → i < 7912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7912_7920 : ∀ i, 7912 ≤ i → i < 7920 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7912) (count := 8) rfl

private theorem checked7904_7920 : ∀ i, 7904 ≤ i → i < 7920 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7904_7912 checked7912_7920

set_option maxHeartbeats 2000000 in
private theorem checked7920_7928 : ∀ i, 7920 ≤ i → i < 7928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7928_7936 : ∀ i, 7928 ≤ i → i < 7936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7928) (count := 8) rfl

private theorem checked7920_7936 : ∀ i, 7920 ≤ i → i < 7936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7920_7928 checked7928_7936

private theorem checked7904_7936 : ∀ i, 7904 ≤ i → i < 7936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7904_7920 checked7920_7936

private theorem checked7872_7936 : ∀ i, 7872 ≤ i → i < 7936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7872_7904 checked7904_7936

private theorem checked7808_7936 : ∀ i, 7808 ≤ i → i < 7936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7808_7872 checked7872_7936

theorem checked7680_7936 : ∀ i, 7680 ≤ i → i < 7936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7680_7808 checked7808_7936

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns97680
