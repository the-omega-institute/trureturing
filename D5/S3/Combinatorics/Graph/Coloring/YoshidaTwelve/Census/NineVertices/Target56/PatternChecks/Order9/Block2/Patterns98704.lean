/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns98704
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns98704.checked8704_8960
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns98704

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked8704_8712 : ∀ i, 8704 ≤ i → i < 8712 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8712_8720 : ∀ i, 8712 ≤ i → i < 8720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8712) (count := 8) rfl

private theorem checked8704_8720 : ∀ i, 8704 ≤ i → i < 8720 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8704_8712 checked8712_8720

set_option maxHeartbeats 2000000 in
private theorem checked8720_8728 : ∀ i, 8720 ≤ i → i < 8728 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8728_8736 : ∀ i, 8728 ≤ i → i < 8736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8728) (count := 8) rfl

private theorem checked8720_8736 : ∀ i, 8720 ≤ i → i < 8736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8720_8728 checked8728_8736

private theorem checked8704_8736 : ∀ i, 8704 ≤ i → i < 8736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8704_8720 checked8720_8736

set_option maxHeartbeats 2000000 in
private theorem checked8736_8744 : ∀ i, 8736 ≤ i → i < 8744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8744_8752 : ∀ i, 8744 ≤ i → i < 8752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8744) (count := 8) rfl

private theorem checked8736_8752 : ∀ i, 8736 ≤ i → i < 8752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8736_8744 checked8744_8752

set_option maxHeartbeats 2000000 in
private theorem checked8752_8760 : ∀ i, 8752 ≤ i → i < 8760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8760_8768 : ∀ i, 8760 ≤ i → i < 8768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8760) (count := 8) rfl

private theorem checked8752_8768 : ∀ i, 8752 ≤ i → i < 8768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8752_8760 checked8760_8768

private theorem checked8736_8768 : ∀ i, 8736 ≤ i → i < 8768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8736_8752 checked8752_8768

private theorem checked8704_8768 : ∀ i, 8704 ≤ i → i < 8768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8704_8736 checked8736_8768

set_option maxHeartbeats 2000000 in
private theorem checked8768_8776 : ∀ i, 8768 ≤ i → i < 8776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8776_8784 : ∀ i, 8776 ≤ i → i < 8784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8776) (count := 8) rfl

private theorem checked8768_8784 : ∀ i, 8768 ≤ i → i < 8784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8768_8776 checked8776_8784

set_option maxHeartbeats 2000000 in
private theorem checked8784_8792 : ∀ i, 8784 ≤ i → i < 8792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8792_8800 : ∀ i, 8792 ≤ i → i < 8800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8792) (count := 8) rfl

private theorem checked8784_8800 : ∀ i, 8784 ≤ i → i < 8800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8784_8792 checked8792_8800

private theorem checked8768_8800 : ∀ i, 8768 ≤ i → i < 8800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8768_8784 checked8784_8800

set_option maxHeartbeats 2000000 in
private theorem checked8800_8808 : ∀ i, 8800 ≤ i → i < 8808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8808_8816 : ∀ i, 8808 ≤ i → i < 8816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8808) (count := 8) rfl

private theorem checked8800_8816 : ∀ i, 8800 ≤ i → i < 8816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8800_8808 checked8808_8816

set_option maxHeartbeats 2000000 in
private theorem checked8816_8824 : ∀ i, 8816 ≤ i → i < 8824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8824_8832 : ∀ i, 8824 ≤ i → i < 8832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8824) (count := 8) rfl

private theorem checked8816_8832 : ∀ i, 8816 ≤ i → i < 8832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8816_8824 checked8824_8832

private theorem checked8800_8832 : ∀ i, 8800 ≤ i → i < 8832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8800_8816 checked8816_8832

private theorem checked8768_8832 : ∀ i, 8768 ≤ i → i < 8832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8768_8800 checked8800_8832

private theorem checked8704_8832 : ∀ i, 8704 ≤ i → i < 8832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8704_8768 checked8768_8832

set_option maxHeartbeats 2000000 in
private theorem checked8832_8840 : ∀ i, 8832 ≤ i → i < 8840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8840_8848 : ∀ i, 8840 ≤ i → i < 8848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8840) (count := 8) rfl

private theorem checked8832_8848 : ∀ i, 8832 ≤ i → i < 8848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8832_8840 checked8840_8848

set_option maxHeartbeats 2000000 in
private theorem checked8848_8856 : ∀ i, 8848 ≤ i → i < 8856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8856_8864 : ∀ i, 8856 ≤ i → i < 8864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8856) (count := 8) rfl

private theorem checked8848_8864 : ∀ i, 8848 ≤ i → i < 8864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8848_8856 checked8856_8864

private theorem checked8832_8864 : ∀ i, 8832 ≤ i → i < 8864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8832_8848 checked8848_8864

set_option maxHeartbeats 2000000 in
private theorem checked8864_8872 : ∀ i, 8864 ≤ i → i < 8872 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8872_8880 : ∀ i, 8872 ≤ i → i < 8880 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8872) (count := 8) rfl

private theorem checked8864_8880 : ∀ i, 8864 ≤ i → i < 8880 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8864_8872 checked8872_8880

set_option maxHeartbeats 2000000 in
private theorem checked8880_8888 : ∀ i, 8880 ≤ i → i < 8888 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8888_8896 : ∀ i, 8888 ≤ i → i < 8896 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8888) (count := 8) rfl

private theorem checked8880_8896 : ∀ i, 8880 ≤ i → i < 8896 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8880_8888 checked8888_8896

private theorem checked8864_8896 : ∀ i, 8864 ≤ i → i < 8896 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8864_8880 checked8880_8896

private theorem checked8832_8896 : ∀ i, 8832 ≤ i → i < 8896 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8832_8864 checked8864_8896

set_option maxHeartbeats 2000000 in
private theorem checked8896_8904 : ∀ i, 8896 ≤ i → i < 8904 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8904_8912 : ∀ i, 8904 ≤ i → i < 8912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8904) (count := 8) rfl

private theorem checked8896_8912 : ∀ i, 8896 ≤ i → i < 8912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8896_8904 checked8904_8912

set_option maxHeartbeats 2000000 in
private theorem checked8912_8920 : ∀ i, 8912 ≤ i → i < 8920 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8920_8928 : ∀ i, 8920 ≤ i → i < 8928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8920) (count := 8) rfl

private theorem checked8912_8928 : ∀ i, 8912 ≤ i → i < 8928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8912_8920 checked8920_8928

private theorem checked8896_8928 : ∀ i, 8896 ≤ i → i < 8928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8896_8912 checked8912_8928

set_option maxHeartbeats 2000000 in
private theorem checked8928_8936 : ∀ i, 8928 ≤ i → i < 8936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8936_8944 : ∀ i, 8936 ≤ i → i < 8944 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8936) (count := 8) rfl

private theorem checked8928_8944 : ∀ i, 8928 ≤ i → i < 8944 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8928_8936 checked8936_8944

set_option maxHeartbeats 2000000 in
private theorem checked8944_8952 : ∀ i, 8944 ≤ i → i < 8952 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8952_8960 : ∀ i, 8952 ≤ i → i < 8960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8952) (count := 8) rfl

private theorem checked8944_8960 : ∀ i, 8944 ≤ i → i < 8960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8944_8952 checked8952_8960

private theorem checked8928_8960 : ∀ i, 8928 ≤ i → i < 8960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8928_8944 checked8944_8960

private theorem checked8896_8960 : ∀ i, 8896 ≤ i → i < 8960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8896_8928 checked8928_8960

private theorem checked8832_8960 : ∀ i, 8832 ≤ i → i < 8960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8832_8896 checked8896_8960

theorem checked8704_8960 : ∀ i, 8704 ≤ i → i < 8960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8704_8832 checked8832_8960

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns98704
