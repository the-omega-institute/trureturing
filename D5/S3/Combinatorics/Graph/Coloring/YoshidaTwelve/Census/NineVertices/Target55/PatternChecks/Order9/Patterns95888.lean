/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/PatternChecks/Order9/Patterns95888
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/PatternChecks/Order9/Patterns95888.checked5888_6054
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns95888

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5888_5896 : ∀ i, 5888 ≤ i → i < 5896 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5896_5904 : ∀ i, 5896 ≤ i → i < 5904 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5896) (count := 8) rfl

private theorem checked5888_5904 : ∀ i, 5888 ≤ i → i < 5904 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5888_5896 checked5896_5904

set_option maxHeartbeats 2000000 in
private theorem checked5904_5912 : ∀ i, 5904 ≤ i → i < 5912 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5912_5920 : ∀ i, 5912 ≤ i → i < 5920 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5920_5928 : ∀ i, 5920 ≤ i → i < 5928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5920) (count := 8) rfl

private theorem checked5912_5928 : ∀ i, 5912 ≤ i → i < 5928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5912_5920 checked5920_5928

private theorem checked5904_5928 : ∀ i, 5904 ≤ i → i < 5928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5904_5912 checked5912_5928

private theorem checked5888_5928 : ∀ i, 5888 ≤ i → i < 5928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5888_5904 checked5904_5928

set_option maxHeartbeats 2000000 in
private theorem checked5928_5936 : ∀ i, 5928 ≤ i → i < 5936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5936_5944 : ∀ i, 5936 ≤ i → i < 5944 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5936) (count := 8) rfl

private theorem checked5928_5944 : ∀ i, 5928 ≤ i → i < 5944 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5928_5936 checked5936_5944

set_option maxHeartbeats 2000000 in
private theorem checked5944_5952 : ∀ i, 5944 ≤ i → i < 5952 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5952_5960 : ∀ i, 5952 ≤ i → i < 5960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5960_5968 : ∀ i, 5960 ≤ i → i < 5968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5960) (count := 8) rfl

private theorem checked5952_5968 : ∀ i, 5952 ≤ i → i < 5968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5952_5960 checked5960_5968

private theorem checked5944_5968 : ∀ i, 5944 ≤ i → i < 5968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5944_5952 checked5952_5968

private theorem checked5928_5968 : ∀ i, 5928 ≤ i → i < 5968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5928_5944 checked5944_5968

private theorem checked5888_5968 : ∀ i, 5888 ≤ i → i < 5968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5888_5928 checked5928_5968

set_option maxHeartbeats 2000000 in
private theorem checked5968_5976 : ∀ i, 5968 ≤ i → i < 5976 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5976_5984 : ∀ i, 5976 ≤ i → i < 5984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5976) (count := 8) rfl

private theorem checked5968_5984 : ∀ i, 5968 ≤ i → i < 5984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5968_5976 checked5976_5984

set_option maxHeartbeats 2000000 in
private theorem checked5984_5992 : ∀ i, 5984 ≤ i → i < 5992 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5992_6000 : ∀ i, 5992 ≤ i → i < 6000 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6000_6008 : ∀ i, 6000 ≤ i → i < 6008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6000) (count := 8) rfl

private theorem checked5992_6008 : ∀ i, 5992 ≤ i → i < 6008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5992_6000 checked6000_6008

private theorem checked5984_6008 : ∀ i, 5984 ≤ i → i < 6008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5984_5992 checked5992_6008

private theorem checked5968_6008 : ∀ i, 5968 ≤ i → i < 6008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5968_5984 checked5984_6008

set_option maxHeartbeats 2000000 in
private theorem checked6008_6016 : ∀ i, 6008 ≤ i → i < 6016 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6016_6024 : ∀ i, 6016 ≤ i → i < 6024 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6024_6032 : ∀ i, 6024 ≤ i → i < 6032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6024) (count := 8) rfl

private theorem checked6016_6032 : ∀ i, 6016 ≤ i → i < 6032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6016_6024 checked6024_6032

private theorem checked6008_6032 : ∀ i, 6008 ≤ i → i < 6032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6008_6016 checked6016_6032

set_option maxHeartbeats 2000000 in
private theorem checked6032_6040 : ∀ i, 6032 ≤ i → i < 6040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6040_6048 : ∀ i, 6040 ≤ i → i < 6048 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6048_6054 : ∀ i, 6048 ≤ i → i < 6054 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6048) (count := 6) rfl

private theorem checked6040_6054 : ∀ i, 6040 ≤ i → i < 6054 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6040_6048 checked6048_6054

private theorem checked6032_6054 : ∀ i, 6032 ≤ i → i < 6054 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6032_6040 checked6040_6054

private theorem checked6008_6054 : ∀ i, 6008 ≤ i → i < 6054 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6008_6032 checked6032_6054

private theorem checked5968_6054 : ∀ i, 5968 ≤ i → i < 6054 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5968_6008 checked6008_6054

theorem checked5888_6054 : ∀ i, 5888 ≤ i → i < 6054 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5888_5968 checked5968_6054

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns95888
