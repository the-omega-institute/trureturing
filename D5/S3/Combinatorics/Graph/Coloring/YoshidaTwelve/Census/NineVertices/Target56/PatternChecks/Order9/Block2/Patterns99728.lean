/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns99728
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns99728.checked9728_9984
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns99728

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9728_9736 : ∀ i, 9728 ≤ i → i < 9736 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9736_9744 : ∀ i, 9736 ≤ i → i < 9744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9736) (count := 8) rfl

private theorem checked9728_9744 : ∀ i, 9728 ≤ i → i < 9744 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9728_9736 checked9736_9744

set_option maxHeartbeats 2000000 in
private theorem checked9744_9752 : ∀ i, 9744 ≤ i → i < 9752 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9752_9760 : ∀ i, 9752 ≤ i → i < 9760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9752) (count := 8) rfl

private theorem checked9744_9760 : ∀ i, 9744 ≤ i → i < 9760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9744_9752 checked9752_9760

private theorem checked9728_9760 : ∀ i, 9728 ≤ i → i < 9760 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9728_9744 checked9744_9760

set_option maxHeartbeats 2000000 in
private theorem checked9760_9768 : ∀ i, 9760 ≤ i → i < 9768 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9768_9776 : ∀ i, 9768 ≤ i → i < 9776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9768) (count := 8) rfl

private theorem checked9760_9776 : ∀ i, 9760 ≤ i → i < 9776 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9760_9768 checked9768_9776

set_option maxHeartbeats 2000000 in
private theorem checked9776_9784 : ∀ i, 9776 ≤ i → i < 9784 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9784_9792 : ∀ i, 9784 ≤ i → i < 9792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9784) (count := 8) rfl

private theorem checked9776_9792 : ∀ i, 9776 ≤ i → i < 9792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9776_9784 checked9784_9792

private theorem checked9760_9792 : ∀ i, 9760 ≤ i → i < 9792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9760_9776 checked9776_9792

private theorem checked9728_9792 : ∀ i, 9728 ≤ i → i < 9792 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9728_9760 checked9760_9792

set_option maxHeartbeats 2000000 in
private theorem checked9792_9800 : ∀ i, 9792 ≤ i → i < 9800 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9800_9808 : ∀ i, 9800 ≤ i → i < 9808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9800) (count := 8) rfl

private theorem checked9792_9808 : ∀ i, 9792 ≤ i → i < 9808 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9792_9800 checked9800_9808

set_option maxHeartbeats 2000000 in
private theorem checked9808_9816 : ∀ i, 9808 ≤ i → i < 9816 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9816_9824 : ∀ i, 9816 ≤ i → i < 9824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9816) (count := 8) rfl

private theorem checked9808_9824 : ∀ i, 9808 ≤ i → i < 9824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9808_9816 checked9816_9824

private theorem checked9792_9824 : ∀ i, 9792 ≤ i → i < 9824 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9792_9808 checked9808_9824

set_option maxHeartbeats 2000000 in
private theorem checked9824_9832 : ∀ i, 9824 ≤ i → i < 9832 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9832_9840 : ∀ i, 9832 ≤ i → i < 9840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9832) (count := 8) rfl

private theorem checked9824_9840 : ∀ i, 9824 ≤ i → i < 9840 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9824_9832 checked9832_9840

set_option maxHeartbeats 2000000 in
private theorem checked9840_9848 : ∀ i, 9840 ≤ i → i < 9848 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9848_9856 : ∀ i, 9848 ≤ i → i < 9856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9848) (count := 8) rfl

private theorem checked9840_9856 : ∀ i, 9840 ≤ i → i < 9856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9840_9848 checked9848_9856

private theorem checked9824_9856 : ∀ i, 9824 ≤ i → i < 9856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9824_9840 checked9840_9856

private theorem checked9792_9856 : ∀ i, 9792 ≤ i → i < 9856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9792_9824 checked9824_9856

private theorem checked9728_9856 : ∀ i, 9728 ≤ i → i < 9856 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9728_9792 checked9792_9856

set_option maxHeartbeats 2000000 in
private theorem checked9856_9864 : ∀ i, 9856 ≤ i → i < 9864 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9864_9872 : ∀ i, 9864 ≤ i → i < 9872 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9864) (count := 8) rfl

private theorem checked9856_9872 : ∀ i, 9856 ≤ i → i < 9872 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9856_9864 checked9864_9872

set_option maxHeartbeats 2000000 in
private theorem checked9872_9880 : ∀ i, 9872 ≤ i → i < 9880 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9880_9888 : ∀ i, 9880 ≤ i → i < 9888 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9880) (count := 8) rfl

private theorem checked9872_9888 : ∀ i, 9872 ≤ i → i < 9888 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9872_9880 checked9880_9888

private theorem checked9856_9888 : ∀ i, 9856 ≤ i → i < 9888 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9856_9872 checked9872_9888

set_option maxHeartbeats 2000000 in
private theorem checked9888_9896 : ∀ i, 9888 ≤ i → i < 9896 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9896_9904 : ∀ i, 9896 ≤ i → i < 9904 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9896) (count := 8) rfl

private theorem checked9888_9904 : ∀ i, 9888 ≤ i → i < 9904 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9888_9896 checked9896_9904

set_option maxHeartbeats 2000000 in
private theorem checked9904_9912 : ∀ i, 9904 ≤ i → i < 9912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9912_9920 : ∀ i, 9912 ≤ i → i < 9920 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9912) (count := 8) rfl

private theorem checked9904_9920 : ∀ i, 9904 ≤ i → i < 9920 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9904_9912 checked9912_9920

private theorem checked9888_9920 : ∀ i, 9888 ≤ i → i < 9920 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9888_9904 checked9904_9920

private theorem checked9856_9920 : ∀ i, 9856 ≤ i → i < 9920 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9856_9888 checked9888_9920

set_option maxHeartbeats 2000000 in
private theorem checked9920_9928 : ∀ i, 9920 ≤ i → i < 9928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9928_9936 : ∀ i, 9928 ≤ i → i < 9936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9928) (count := 8) rfl

private theorem checked9920_9936 : ∀ i, 9920 ≤ i → i < 9936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9920_9928 checked9928_9936

set_option maxHeartbeats 2000000 in
private theorem checked9936_9944 : ∀ i, 9936 ≤ i → i < 9944 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9944_9952 : ∀ i, 9944 ≤ i → i < 9952 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9944) (count := 8) rfl

private theorem checked9936_9952 : ∀ i, 9936 ≤ i → i < 9952 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9936_9944 checked9944_9952

private theorem checked9920_9952 : ∀ i, 9920 ≤ i → i < 9952 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9920_9936 checked9936_9952

set_option maxHeartbeats 2000000 in
private theorem checked9952_9960 : ∀ i, 9952 ≤ i → i < 9960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9960_9968 : ∀ i, 9960 ≤ i → i < 9968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9960) (count := 8) rfl

private theorem checked9952_9968 : ∀ i, 9952 ≤ i → i < 9968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9952_9960 checked9960_9968

set_option maxHeartbeats 2000000 in
private theorem checked9968_9976 : ∀ i, 9968 ≤ i → i < 9976 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9976_9984 : ∀ i, 9976 ≤ i → i < 9984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9976) (count := 8) rfl

private theorem checked9968_9984 : ∀ i, 9968 ≤ i → i < 9984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9968_9976 checked9976_9984

private theorem checked9952_9984 : ∀ i, 9952 ≤ i → i < 9984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9952_9968 checked9968_9984

private theorem checked9920_9984 : ∀ i, 9920 ≤ i → i < 9984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9920_9952 checked9952_9984

private theorem checked9856_9984 : ∀ i, 9856 ≤ i → i < 9984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9856_9920 checked9920_9984

theorem checked9728_9984 : ∀ i, 9728 ≤ i → i < 9984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9728_9856 checked9856_9984

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns99728
