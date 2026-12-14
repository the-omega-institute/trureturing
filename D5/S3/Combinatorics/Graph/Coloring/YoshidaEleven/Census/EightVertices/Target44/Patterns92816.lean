/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns92816
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92816

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked2816_2824 : ∀ i, 2816 ≤ i → i < 2824 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2816) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2824_2832 : ∀ i, 2824 ≤ i → i < 2832 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2824) (count := 8) rfl

private theorem checked2816_2832 : ∀ i, 2816 ≤ i → i < 2832 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2816_2824 checked2824_2832

set_option maxHeartbeats 1000000 in
private theorem checked2832_2840 : ∀ i, 2832 ≤ i → i < 2840 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2832) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2840_2848 : ∀ i, 2840 ≤ i → i < 2848 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2840) (count := 8) rfl

private theorem checked2832_2848 : ∀ i, 2832 ≤ i → i < 2848 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2832_2840 checked2840_2848

private theorem checked2816_2848 : ∀ i, 2816 ≤ i → i < 2848 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2816_2832 checked2832_2848

set_option maxHeartbeats 1000000 in
private theorem checked2848_2856 : ∀ i, 2848 ≤ i → i < 2856 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2848) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2856_2864 : ∀ i, 2856 ≤ i → i < 2864 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2856) (count := 8) rfl

private theorem checked2848_2864 : ∀ i, 2848 ≤ i → i < 2864 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2848_2856 checked2856_2864

set_option maxHeartbeats 1000000 in
private theorem checked2864_2872 : ∀ i, 2864 ≤ i → i < 2872 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2864) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2872_2880 : ∀ i, 2872 ≤ i → i < 2880 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2872) (count := 8) rfl

private theorem checked2864_2880 : ∀ i, 2864 ≤ i → i < 2880 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2864_2872 checked2872_2880

private theorem checked2848_2880 : ∀ i, 2848 ≤ i → i < 2880 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2848_2864 checked2864_2880

private theorem checked2816_2880 : ∀ i, 2816 ≤ i → i < 2880 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2816_2848 checked2848_2880

set_option maxHeartbeats 1000000 in
private theorem checked2880_2888 : ∀ i, 2880 ≤ i → i < 2888 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2880) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2888_2896 : ∀ i, 2888 ≤ i → i < 2896 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2888) (count := 8) rfl

private theorem checked2880_2896 : ∀ i, 2880 ≤ i → i < 2896 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2880_2888 checked2888_2896

set_option maxHeartbeats 1000000 in
private theorem checked2896_2904 : ∀ i, 2896 ≤ i → i < 2904 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2896) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2904_2912 : ∀ i, 2904 ≤ i → i < 2912 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2904) (count := 8) rfl

private theorem checked2896_2912 : ∀ i, 2896 ≤ i → i < 2912 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2896_2904 checked2904_2912

private theorem checked2880_2912 : ∀ i, 2880 ≤ i → i < 2912 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2880_2896 checked2896_2912

set_option maxHeartbeats 1000000 in
private theorem checked2912_2920 : ∀ i, 2912 ≤ i → i < 2920 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2912) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2920_2928 : ∀ i, 2920 ≤ i → i < 2928 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2920) (count := 8) rfl

private theorem checked2912_2928 : ∀ i, 2912 ≤ i → i < 2928 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2912_2920 checked2920_2928

set_option maxHeartbeats 1000000 in
private theorem checked2928_2936 : ∀ i, 2928 ≤ i → i < 2936 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2928) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2936_2944 : ∀ i, 2936 ≤ i → i < 2944 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2936) (count := 8) rfl

private theorem checked2928_2944 : ∀ i, 2928 ≤ i → i < 2944 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2928_2936 checked2936_2944

private theorem checked2912_2944 : ∀ i, 2912 ≤ i → i < 2944 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2912_2928 checked2928_2944

private theorem checked2880_2944 : ∀ i, 2880 ≤ i → i < 2944 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2880_2912 checked2912_2944

private theorem checked2816_2944 : ∀ i, 2816 ≤ i → i < 2944 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2816_2880 checked2880_2944

set_option maxHeartbeats 1000000 in
private theorem checked2944_2952 : ∀ i, 2944 ≤ i → i < 2952 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2944) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2952_2960 : ∀ i, 2952 ≤ i → i < 2960 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2952) (count := 8) rfl

private theorem checked2944_2960 : ∀ i, 2944 ≤ i → i < 2960 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2944_2952 checked2952_2960

set_option maxHeartbeats 1000000 in
private theorem checked2960_2968 : ∀ i, 2960 ≤ i → i < 2968 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2960) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2968_2976 : ∀ i, 2968 ≤ i → i < 2976 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2968) (count := 8) rfl

private theorem checked2960_2976 : ∀ i, 2960 ≤ i → i < 2976 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2960_2968 checked2968_2976

private theorem checked2944_2976 : ∀ i, 2944 ≤ i → i < 2976 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2944_2960 checked2960_2976

set_option maxHeartbeats 1000000 in
private theorem checked2976_2984 : ∀ i, 2976 ≤ i → i < 2984 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2976) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2984_2992 : ∀ i, 2984 ≤ i → i < 2992 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2984) (count := 8) rfl

private theorem checked2976_2992 : ∀ i, 2976 ≤ i → i < 2992 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2976_2984 checked2984_2992

set_option maxHeartbeats 1000000 in
private theorem checked2992_3000 : ∀ i, 2992 ≤ i → i < 3000 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2992) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3000_3008 : ∀ i, 3000 ≤ i → i < 3008 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3000) (count := 8) rfl

private theorem checked2992_3008 : ∀ i, 2992 ≤ i → i < 3008 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2992_3000 checked3000_3008

private theorem checked2976_3008 : ∀ i, 2976 ≤ i → i < 3008 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2976_2992 checked2992_3008

private theorem checked2944_3008 : ∀ i, 2944 ≤ i → i < 3008 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2944_2976 checked2976_3008

set_option maxHeartbeats 1000000 in
private theorem checked3008_3016 : ∀ i, 3008 ≤ i → i < 3016 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3008) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3016_3024 : ∀ i, 3016 ≤ i → i < 3024 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3016) (count := 8) rfl

private theorem checked3008_3024 : ∀ i, 3008 ≤ i → i < 3024 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked3008_3016 checked3016_3024

set_option maxHeartbeats 1000000 in
private theorem checked3024_3032 : ∀ i, 3024 ≤ i → i < 3032 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3024) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3032_3040 : ∀ i, 3032 ≤ i → i < 3040 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3032) (count := 8) rfl

private theorem checked3024_3040 : ∀ i, 3024 ≤ i → i < 3040 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked3024_3032 checked3032_3040

private theorem checked3008_3040 : ∀ i, 3008 ≤ i → i < 3040 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked3008_3024 checked3024_3040

set_option maxHeartbeats 1000000 in
private theorem checked3040_3048 : ∀ i, 3040 ≤ i → i < 3048 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3040) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3048_3056 : ∀ i, 3048 ≤ i → i < 3056 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3048) (count := 8) rfl

private theorem checked3040_3056 : ∀ i, 3040 ≤ i → i < 3056 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked3040_3048 checked3048_3056

set_option maxHeartbeats 1000000 in
private theorem checked3056_3064 : ∀ i, 3056 ≤ i → i < 3064 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3056) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3064_3072 : ∀ i, 3064 ≤ i → i < 3072 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3064) (count := 8) rfl

private theorem checked3056_3072 : ∀ i, 3056 ≤ i → i < 3072 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked3056_3064 checked3064_3072

private theorem checked3040_3072 : ∀ i, 3040 ≤ i → i < 3072 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked3040_3056 checked3056_3072

private theorem checked3008_3072 : ∀ i, 3008 ≤ i → i < 3072 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked3008_3040 checked3040_3072

private theorem checked2944_3072 : ∀ i, 2944 ≤ i → i < 3072 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2944_3008 checked3008_3072

theorem checked2816_3072 : ∀ i, 2816 ≤ i → i < 3072 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2816_2944 checked2944_3072

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92816
