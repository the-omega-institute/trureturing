/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns99984
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns99984.checked9984_10087
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns99984

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9984_9992 : ∀ i, 9984 ≤ i → i < 9992 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9992_10000 : ∀ i, 9992 ≤ i → i < 10000 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10000_10008 : ∀ i, 10000 ≤ i → i < 10008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10000) (count := 8) rfl

private theorem checked9992_10008 : ∀ i, 9992 ≤ i → i < 10008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9992_10000 checked10000_10008

private theorem checked9984_10008 : ∀ i, 9984 ≤ i → i < 10008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9984_9992 checked9992_10008

set_option maxHeartbeats 2000000 in
private theorem checked10008_10016 : ∀ i, 10008 ≤ i → i < 10016 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10016_10024 : ∀ i, 10016 ≤ i → i < 10024 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10024_10032 : ∀ i, 10024 ≤ i → i < 10032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10024) (count := 8) rfl

private theorem checked10016_10032 : ∀ i, 10016 ≤ i → i < 10032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked10016_10024 checked10024_10032

private theorem checked10008_10032 : ∀ i, 10008 ≤ i → i < 10032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked10008_10016 checked10016_10032

private theorem checked9984_10032 : ∀ i, 9984 ≤ i → i < 10032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9984_10008 checked10008_10032

set_option maxHeartbeats 2000000 in
private theorem checked10032_10040 : ∀ i, 10032 ≤ i → i < 10040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10040_10048 : ∀ i, 10040 ≤ i → i < 10048 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10048_10056 : ∀ i, 10048 ≤ i → i < 10056 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10048) (count := 8) rfl

private theorem checked10040_10056 : ∀ i, 10040 ≤ i → i < 10056 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked10040_10048 checked10048_10056

private theorem checked10032_10056 : ∀ i, 10032 ≤ i → i < 10056 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked10032_10040 checked10040_10056

set_option maxHeartbeats 2000000 in
private theorem checked10056_10064 : ∀ i, 10056 ≤ i → i < 10064 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10064_10072 : ∀ i, 10064 ≤ i → i < 10072 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10064) (count := 8) rfl

private theorem checked10056_10072 : ∀ i, 10056 ≤ i → i < 10072 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked10056_10064 checked10064_10072

set_option maxHeartbeats 2000000 in
private theorem checked10072_10080 : ∀ i, 10072 ≤ i → i < 10080 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked10080_10087 : ∀ i, 10080 ≤ i → i < 10087 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 10080) (count := 7) rfl

private theorem checked10072_10087 : ∀ i, 10072 ≤ i → i < 10087 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked10072_10080 checked10080_10087

private theorem checked10056_10087 : ∀ i, 10056 ≤ i → i < 10087 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked10056_10072 checked10072_10087

private theorem checked10032_10087 : ∀ i, 10032 ≤ i → i < 10087 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked10032_10056 checked10056_10087

theorem checked9984_10087 : ∀ i, 9984 ≤ i → i < 10087 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9984_10032 checked10032_10087

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns99984
