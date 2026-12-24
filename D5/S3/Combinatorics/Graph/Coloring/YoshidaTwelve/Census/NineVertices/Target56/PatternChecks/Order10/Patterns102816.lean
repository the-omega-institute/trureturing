/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order10/Patterns102816
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order10/Patterns102816.checked2816_2987
   digest: Check a block of order-10 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-10 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns102816

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked2816_2824 : ∀ i, 2816 ≤ i → i < 2824 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2824_2832 : ∀ i, 2824 ≤ i → i < 2832 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2824) (count := 8) rfl

private theorem checked2816_2832 : ∀ i, 2816 ≤ i → i < 2832 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2816_2824 checked2824_2832

set_option maxHeartbeats 2000000 in
private theorem checked2832_2840 : ∀ i, 2832 ≤ i → i < 2840 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2840_2848 : ∀ i, 2840 ≤ i → i < 2848 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2848_2856 : ∀ i, 2848 ≤ i → i < 2856 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2848) (count := 8) rfl

private theorem checked2840_2856 : ∀ i, 2840 ≤ i → i < 2856 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2840_2848 checked2848_2856

private theorem checked2832_2856 : ∀ i, 2832 ≤ i → i < 2856 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2832_2840 checked2840_2856

private theorem checked2816_2856 : ∀ i, 2816 ≤ i → i < 2856 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2816_2832 checked2832_2856

set_option maxHeartbeats 2000000 in
private theorem checked2856_2864 : ∀ i, 2856 ≤ i → i < 2864 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2864_2872 : ∀ i, 2864 ≤ i → i < 2872 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2872_2880 : ∀ i, 2872 ≤ i → i < 2880 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2872) (count := 8) rfl

private theorem checked2864_2880 : ∀ i, 2864 ≤ i → i < 2880 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2864_2872 checked2872_2880

private theorem checked2856_2880 : ∀ i, 2856 ≤ i → i < 2880 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2856_2864 checked2864_2880

set_option maxHeartbeats 2000000 in
private theorem checked2880_2888 : ∀ i, 2880 ≤ i → i < 2888 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2888_2896 : ∀ i, 2888 ≤ i → i < 2896 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2896_2904 : ∀ i, 2896 ≤ i → i < 2904 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2896) (count := 8) rfl

private theorem checked2888_2904 : ∀ i, 2888 ≤ i → i < 2904 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2888_2896 checked2896_2904

private theorem checked2880_2904 : ∀ i, 2880 ≤ i → i < 2904 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2880_2888 checked2888_2904

private theorem checked2856_2904 : ∀ i, 2856 ≤ i → i < 2904 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2856_2880 checked2880_2904

private theorem checked2816_2904 : ∀ i, 2816 ≤ i → i < 2904 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2816_2856 checked2856_2904

set_option maxHeartbeats 2000000 in
private theorem checked2904_2912 : ∀ i, 2904 ≤ i → i < 2912 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2912_2920 : ∀ i, 2912 ≤ i → i < 2920 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2912) (count := 8) rfl

private theorem checked2904_2920 : ∀ i, 2904 ≤ i → i < 2920 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2904_2912 checked2912_2920

set_option maxHeartbeats 2000000 in
private theorem checked2920_2928 : ∀ i, 2920 ≤ i → i < 2928 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2928_2936 : ∀ i, 2928 ≤ i → i < 2936 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2936_2944 : ∀ i, 2936 ≤ i → i < 2944 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2936) (count := 8) rfl

private theorem checked2928_2944 : ∀ i, 2928 ≤ i → i < 2944 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2928_2936 checked2936_2944

private theorem checked2920_2944 : ∀ i, 2920 ≤ i → i < 2944 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2920_2928 checked2928_2944

private theorem checked2904_2944 : ∀ i, 2904 ≤ i → i < 2944 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2904_2920 checked2920_2944

set_option maxHeartbeats 2000000 in
private theorem checked2944_2952 : ∀ i, 2944 ≤ i → i < 2952 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2952_2960 : ∀ i, 2952 ≤ i → i < 2960 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2960_2968 : ∀ i, 2960 ≤ i → i < 2968 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2960) (count := 8) rfl

private theorem checked2952_2968 : ∀ i, 2952 ≤ i → i < 2968 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2952_2960 checked2960_2968

private theorem checked2944_2968 : ∀ i, 2944 ≤ i → i < 2968 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2944_2952 checked2952_2968

set_option maxHeartbeats 2000000 in
private theorem checked2968_2976 : ∀ i, 2968 ≤ i → i < 2976 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2976_2984 : ∀ i, 2976 ≤ i → i < 2984 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2984_2987 : ∀ i, 2984 ≤ i → i < 2987 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2984) (count := 3) rfl

private theorem checked2976_2987 : ∀ i, 2976 ≤ i → i < 2987 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2976_2984 checked2984_2987

private theorem checked2968_2987 : ∀ i, 2968 ≤ i → i < 2987 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2968_2976 checked2976_2987

private theorem checked2944_2987 : ∀ i, 2944 ≤ i → i < 2987 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2944_2968 checked2968_2987

private theorem checked2904_2987 : ∀ i, 2904 ≤ i → i < 2987 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2904_2944 checked2944_2987

theorem checked2816_2987 : ∀ i, 2816 ≤ i → i < 2987 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2816_2904 checked2904_2987

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns102816
