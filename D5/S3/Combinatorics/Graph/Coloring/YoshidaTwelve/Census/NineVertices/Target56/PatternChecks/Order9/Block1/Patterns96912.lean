/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns96912
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns96912.checked6912_7168
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns96912

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked6912_6920 : ∀ i, 6912 ≤ i → i < 6920 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6920_6928 : ∀ i, 6920 ≤ i → i < 6928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6920) (count := 8) rfl

private theorem checked6912_6928 : ∀ i, 6912 ≤ i → i < 6928 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6912_6920 checked6920_6928

set_option maxHeartbeats 2000000 in
private theorem checked6928_6936 : ∀ i, 6928 ≤ i → i < 6936 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6936_6944 : ∀ i, 6936 ≤ i → i < 6944 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6936) (count := 8) rfl

private theorem checked6928_6944 : ∀ i, 6928 ≤ i → i < 6944 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6928_6936 checked6936_6944

private theorem checked6912_6944 : ∀ i, 6912 ≤ i → i < 6944 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6912_6928 checked6928_6944

set_option maxHeartbeats 2000000 in
private theorem checked6944_6952 : ∀ i, 6944 ≤ i → i < 6952 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6952_6960 : ∀ i, 6952 ≤ i → i < 6960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6952) (count := 8) rfl

private theorem checked6944_6960 : ∀ i, 6944 ≤ i → i < 6960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6944_6952 checked6952_6960

set_option maxHeartbeats 2000000 in
private theorem checked6960_6968 : ∀ i, 6960 ≤ i → i < 6968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6968_6976 : ∀ i, 6968 ≤ i → i < 6976 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6968) (count := 8) rfl

private theorem checked6960_6976 : ∀ i, 6960 ≤ i → i < 6976 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6960_6968 checked6968_6976

private theorem checked6944_6976 : ∀ i, 6944 ≤ i → i < 6976 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6944_6960 checked6960_6976

private theorem checked6912_6976 : ∀ i, 6912 ≤ i → i < 6976 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6912_6944 checked6944_6976

set_option maxHeartbeats 2000000 in
private theorem checked6976_6984 : ∀ i, 6976 ≤ i → i < 6984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6984_6992 : ∀ i, 6984 ≤ i → i < 6992 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6984) (count := 8) rfl

private theorem checked6976_6992 : ∀ i, 6976 ≤ i → i < 6992 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6976_6984 checked6984_6992

set_option maxHeartbeats 2000000 in
private theorem checked6992_7000 : ∀ i, 6992 ≤ i → i < 7000 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 6992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7000_7008 : ∀ i, 7000 ≤ i → i < 7008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7000) (count := 8) rfl

private theorem checked6992_7008 : ∀ i, 6992 ≤ i → i < 7008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6992_7000 checked7000_7008

private theorem checked6976_7008 : ∀ i, 6976 ≤ i → i < 7008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6976_6992 checked6992_7008

set_option maxHeartbeats 2000000 in
private theorem checked7008_7016 : ∀ i, 7008 ≤ i → i < 7016 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7016_7024 : ∀ i, 7016 ≤ i → i < 7024 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7016) (count := 8) rfl

private theorem checked7008_7024 : ∀ i, 7008 ≤ i → i < 7024 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7008_7016 checked7016_7024

set_option maxHeartbeats 2000000 in
private theorem checked7024_7032 : ∀ i, 7024 ≤ i → i < 7032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7032_7040 : ∀ i, 7032 ≤ i → i < 7040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7032) (count := 8) rfl

private theorem checked7024_7040 : ∀ i, 7024 ≤ i → i < 7040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7024_7032 checked7032_7040

private theorem checked7008_7040 : ∀ i, 7008 ≤ i → i < 7040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7008_7024 checked7024_7040

private theorem checked6976_7040 : ∀ i, 6976 ≤ i → i < 7040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6976_7008 checked7008_7040

private theorem checked6912_7040 : ∀ i, 6912 ≤ i → i < 7040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6912_6976 checked6976_7040

set_option maxHeartbeats 2000000 in
private theorem checked7040_7048 : ∀ i, 7040 ≤ i → i < 7048 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7048_7056 : ∀ i, 7048 ≤ i → i < 7056 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7048) (count := 8) rfl

private theorem checked7040_7056 : ∀ i, 7040 ≤ i → i < 7056 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7040_7048 checked7048_7056

set_option maxHeartbeats 2000000 in
private theorem checked7056_7064 : ∀ i, 7056 ≤ i → i < 7064 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7064_7072 : ∀ i, 7064 ≤ i → i < 7072 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7064) (count := 8) rfl

private theorem checked7056_7072 : ∀ i, 7056 ≤ i → i < 7072 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7056_7064 checked7064_7072

private theorem checked7040_7072 : ∀ i, 7040 ≤ i → i < 7072 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7040_7056 checked7056_7072

set_option maxHeartbeats 2000000 in
private theorem checked7072_7080 : ∀ i, 7072 ≤ i → i < 7080 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7080_7088 : ∀ i, 7080 ≤ i → i < 7088 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7080) (count := 8) rfl

private theorem checked7072_7088 : ∀ i, 7072 ≤ i → i < 7088 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7072_7080 checked7080_7088

set_option maxHeartbeats 2000000 in
private theorem checked7088_7096 : ∀ i, 7088 ≤ i → i < 7096 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7096_7104 : ∀ i, 7096 ≤ i → i < 7104 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7096) (count := 8) rfl

private theorem checked7088_7104 : ∀ i, 7088 ≤ i → i < 7104 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7088_7096 checked7096_7104

private theorem checked7072_7104 : ∀ i, 7072 ≤ i → i < 7104 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7072_7088 checked7088_7104

private theorem checked7040_7104 : ∀ i, 7040 ≤ i → i < 7104 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7040_7072 checked7072_7104

set_option maxHeartbeats 2000000 in
private theorem checked7104_7112 : ∀ i, 7104 ≤ i → i < 7112 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7112_7120 : ∀ i, 7112 ≤ i → i < 7120 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7112) (count := 8) rfl

private theorem checked7104_7120 : ∀ i, 7104 ≤ i → i < 7120 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7104_7112 checked7112_7120

set_option maxHeartbeats 2000000 in
private theorem checked7120_7128 : ∀ i, 7120 ≤ i → i < 7128 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7128_7136 : ∀ i, 7128 ≤ i → i < 7136 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7128) (count := 8) rfl

private theorem checked7120_7136 : ∀ i, 7120 ≤ i → i < 7136 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7120_7128 checked7128_7136

private theorem checked7104_7136 : ∀ i, 7104 ≤ i → i < 7136 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7104_7120 checked7120_7136

set_option maxHeartbeats 2000000 in
private theorem checked7136_7144 : ∀ i, 7136 ≤ i → i < 7144 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7144_7152 : ∀ i, 7144 ≤ i → i < 7152 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7144) (count := 8) rfl

private theorem checked7136_7152 : ∀ i, 7136 ≤ i → i < 7152 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7136_7144 checked7144_7152

set_option maxHeartbeats 2000000 in
private theorem checked7152_7160 : ∀ i, 7152 ≤ i → i < 7160 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7160_7168 : ∀ i, 7160 ≤ i → i < 7168 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7160) (count := 8) rfl

private theorem checked7152_7168 : ∀ i, 7152 ≤ i → i < 7168 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7152_7160 checked7160_7168

private theorem checked7136_7168 : ∀ i, 7136 ≤ i → i < 7168 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7136_7152 checked7152_7168

private theorem checked7104_7168 : ∀ i, 7104 ≤ i → i < 7168 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7104_7136 checked7136_7168

private theorem checked7040_7168 : ∀ i, 7040 ≤ i → i < 7168 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7040_7104 checked7104_7168

theorem checked6912_7168 : ∀ i, 6912 ≤ i → i < 7168 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked6912_7040 checked7040_7168

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns96912
