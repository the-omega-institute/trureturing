/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns98960
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns98960.checked8960_9216
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns98960

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked8960_8968 : ∀ i, 8960 ≤ i → i < 8968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8968_8976 : ∀ i, 8968 ≤ i → i < 8976 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8968) (count := 8) rfl

private theorem checked8960_8976 : ∀ i, 8960 ≤ i → i < 8976 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8960_8968 checked8968_8976

set_option maxHeartbeats 2000000 in
private theorem checked8976_8984 : ∀ i, 8976 ≤ i → i < 8984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8984_8992 : ∀ i, 8984 ≤ i → i < 8992 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8984) (count := 8) rfl

private theorem checked8976_8992 : ∀ i, 8976 ≤ i → i < 8992 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8976_8984 checked8984_8992

private theorem checked8960_8992 : ∀ i, 8960 ≤ i → i < 8992 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8960_8976 checked8976_8992

set_option maxHeartbeats 2000000 in
private theorem checked8992_9000 : ∀ i, 8992 ≤ i → i < 9000 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9000_9008 : ∀ i, 9000 ≤ i → i < 9008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9000) (count := 8) rfl

private theorem checked8992_9008 : ∀ i, 8992 ≤ i → i < 9008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8992_9000 checked9000_9008

set_option maxHeartbeats 2000000 in
private theorem checked9008_9016 : ∀ i, 9008 ≤ i → i < 9016 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9016_9024 : ∀ i, 9016 ≤ i → i < 9024 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9016) (count := 8) rfl

private theorem checked9008_9024 : ∀ i, 9008 ≤ i → i < 9024 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9008_9016 checked9016_9024

private theorem checked8992_9024 : ∀ i, 8992 ≤ i → i < 9024 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8992_9008 checked9008_9024

private theorem checked8960_9024 : ∀ i, 8960 ≤ i → i < 9024 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8960_8992 checked8992_9024

set_option maxHeartbeats 2000000 in
private theorem checked9024_9032 : ∀ i, 9024 ≤ i → i < 9032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9032_9040 : ∀ i, 9032 ≤ i → i < 9040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9032) (count := 8) rfl

private theorem checked9024_9040 : ∀ i, 9024 ≤ i → i < 9040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9024_9032 checked9032_9040

set_option maxHeartbeats 2000000 in
private theorem checked9040_9048 : ∀ i, 9040 ≤ i → i < 9048 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9048_9056 : ∀ i, 9048 ≤ i → i < 9056 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9048) (count := 8) rfl

private theorem checked9040_9056 : ∀ i, 9040 ≤ i → i < 9056 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9040_9048 checked9048_9056

private theorem checked9024_9056 : ∀ i, 9024 ≤ i → i < 9056 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9024_9040 checked9040_9056

set_option maxHeartbeats 2000000 in
private theorem checked9056_9064 : ∀ i, 9056 ≤ i → i < 9064 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9064_9072 : ∀ i, 9064 ≤ i → i < 9072 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9064) (count := 8) rfl

private theorem checked9056_9072 : ∀ i, 9056 ≤ i → i < 9072 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9056_9064 checked9064_9072

set_option maxHeartbeats 2000000 in
private theorem checked9072_9080 : ∀ i, 9072 ≤ i → i < 9080 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9080_9088 : ∀ i, 9080 ≤ i → i < 9088 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9080) (count := 8) rfl

private theorem checked9072_9088 : ∀ i, 9072 ≤ i → i < 9088 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9072_9080 checked9080_9088

private theorem checked9056_9088 : ∀ i, 9056 ≤ i → i < 9088 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9056_9072 checked9072_9088

private theorem checked9024_9088 : ∀ i, 9024 ≤ i → i < 9088 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9024_9056 checked9056_9088

private theorem checked8960_9088 : ∀ i, 8960 ≤ i → i < 9088 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8960_9024 checked9024_9088

set_option maxHeartbeats 2000000 in
private theorem checked9088_9096 : ∀ i, 9088 ≤ i → i < 9096 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9096_9104 : ∀ i, 9096 ≤ i → i < 9104 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9096) (count := 8) rfl

private theorem checked9088_9104 : ∀ i, 9088 ≤ i → i < 9104 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9088_9096 checked9096_9104

set_option maxHeartbeats 2000000 in
private theorem checked9104_9112 : ∀ i, 9104 ≤ i → i < 9112 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9112_9120 : ∀ i, 9112 ≤ i → i < 9120 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9112) (count := 8) rfl

private theorem checked9104_9120 : ∀ i, 9104 ≤ i → i < 9120 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9104_9112 checked9112_9120

private theorem checked9088_9120 : ∀ i, 9088 ≤ i → i < 9120 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9088_9104 checked9104_9120

set_option maxHeartbeats 2000000 in
private theorem checked9120_9128 : ∀ i, 9120 ≤ i → i < 9128 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9128_9136 : ∀ i, 9128 ≤ i → i < 9136 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9128) (count := 8) rfl

private theorem checked9120_9136 : ∀ i, 9120 ≤ i → i < 9136 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9120_9128 checked9128_9136

set_option maxHeartbeats 2000000 in
private theorem checked9136_9144 : ∀ i, 9136 ≤ i → i < 9144 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9144_9152 : ∀ i, 9144 ≤ i → i < 9152 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9144) (count := 8) rfl

private theorem checked9136_9152 : ∀ i, 9136 ≤ i → i < 9152 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9136_9144 checked9144_9152

private theorem checked9120_9152 : ∀ i, 9120 ≤ i → i < 9152 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9120_9136 checked9136_9152

private theorem checked9088_9152 : ∀ i, 9088 ≤ i → i < 9152 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9088_9120 checked9120_9152

set_option maxHeartbeats 2000000 in
private theorem checked9152_9160 : ∀ i, 9152 ≤ i → i < 9160 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9160_9168 : ∀ i, 9160 ≤ i → i < 9168 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9160) (count := 8) rfl

private theorem checked9152_9168 : ∀ i, 9152 ≤ i → i < 9168 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9152_9160 checked9160_9168

set_option maxHeartbeats 2000000 in
private theorem checked9168_9176 : ∀ i, 9168 ≤ i → i < 9176 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9176_9184 : ∀ i, 9176 ≤ i → i < 9184 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9176) (count := 8) rfl

private theorem checked9168_9184 : ∀ i, 9168 ≤ i → i < 9184 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9168_9176 checked9176_9184

private theorem checked9152_9184 : ∀ i, 9152 ≤ i → i < 9184 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9152_9168 checked9168_9184

set_option maxHeartbeats 2000000 in
private theorem checked9184_9192 : ∀ i, 9184 ≤ i → i < 9192 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9192_9200 : ∀ i, 9192 ≤ i → i < 9200 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9192) (count := 8) rfl

private theorem checked9184_9200 : ∀ i, 9184 ≤ i → i < 9200 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9184_9192 checked9192_9200

set_option maxHeartbeats 2000000 in
private theorem checked9200_9208 : ∀ i, 9200 ≤ i → i < 9208 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9208_9216 : ∀ i, 9208 ≤ i → i < 9216 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9208) (count := 8) rfl

private theorem checked9200_9216 : ∀ i, 9200 ≤ i → i < 9216 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9200_9208 checked9208_9216

private theorem checked9184_9216 : ∀ i, 9184 ≤ i → i < 9216 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9184_9200 checked9200_9216

private theorem checked9152_9216 : ∀ i, 9152 ≤ i → i < 9216 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9152_9184 checked9184_9216

private theorem checked9088_9216 : ∀ i, 9088 ≤ i → i < 9216 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9088_9152 checked9152_9216

theorem checked8960_9216 : ∀ i, 8960 ≤ i → i < 9216 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8960_9088 checked9088_9216

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns98960
