/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order12From01024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-12 chain patterns at indices 1024 through 1154. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order12From01024

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part01024

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1024) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1032_1040 : ∀ i, 1032 ≤ i → i < 1040 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1032) (count := 8) (by decide +kernel)

private theorem checked1024_1040 : ∀ i, 1024 ≤ i → i < 1040 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1024_1032 checked1032_1040

set_option maxHeartbeats 2000000 in
private theorem checked1040_1048 : ∀ i, 1040 ≤ i → i < 1048 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1040) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1048_1056 : ∀ i, 1048 ≤ i → i < 1056 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1048) (count := 8) (by decide +kernel)

private theorem checked1040_1056 : ∀ i, 1040 ≤ i → i < 1056 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1040_1048 checked1048_1056

private theorem checked1024_1056 : ∀ i, 1024 ≤ i → i < 1056 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1024_1040 checked1040_1056

set_option maxHeartbeats 2000000 in
private theorem checked1056_1064 : ∀ i, 1056 ≤ i → i < 1064 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1056) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1064_1072 : ∀ i, 1064 ≤ i → i < 1072 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1064) (count := 8) (by decide +kernel)

private theorem checked1056_1072 : ∀ i, 1056 ≤ i → i < 1072 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1056_1064 checked1064_1072

set_option maxHeartbeats 2000000 in
private theorem checked1072_1080 : ∀ i, 1072 ≤ i → i < 1080 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1072) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1080_1088 : ∀ i, 1080 ≤ i → i < 1088 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1080) (count := 8) (by decide +kernel)

private theorem checked1072_1088 : ∀ i, 1072 ≤ i → i < 1088 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1072_1080 checked1080_1088

private theorem checked1056_1088 : ∀ i, 1056 ≤ i → i < 1088 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1056_1072 checked1072_1088

private theorem checked1024_1088 : ∀ i, 1024 ≤ i → i < 1088 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1024_1056 checked1056_1088

set_option maxHeartbeats 2000000 in
private theorem checked1088_1096 : ∀ i, 1088 ≤ i → i < 1096 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1088) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1096_1104 : ∀ i, 1096 ≤ i → i < 1104 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1096) (count := 8) (by decide +kernel)

private theorem checked1088_1104 : ∀ i, 1088 ≤ i → i < 1104 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1088_1096 checked1096_1104

set_option maxHeartbeats 2000000 in
private theorem checked1104_1112 : ∀ i, 1104 ≤ i → i < 1112 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1104) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1112_1120 : ∀ i, 1112 ≤ i → i < 1120 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1112) (count := 8) (by decide +kernel)

private theorem checked1104_1120 : ∀ i, 1104 ≤ i → i < 1120 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1104_1112 checked1112_1120

private theorem checked1088_1120 : ∀ i, 1088 ≤ i → i < 1120 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1088_1104 checked1104_1120

set_option maxHeartbeats 2000000 in
private theorem checked1120_1128 : ∀ i, 1120 ≤ i → i < 1128 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1120) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1128_1136 : ∀ i, 1128 ≤ i → i < 1136 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1128) (count := 8) (by decide +kernel)

private theorem checked1120_1136 : ∀ i, 1120 ≤ i → i < 1136 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1120_1128 checked1128_1136

set_option maxHeartbeats 2000000 in
private theorem checked1136_1144 : ∀ i, 1136 ≤ i → i < 1144 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1136) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1144_1152 : ∀ i, 1144 ≤ i → i < 1152 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1152_1155 : ∀ i, 1152 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1152) (count := 3) (by decide +kernel)

private theorem checked1144_1155 : ∀ i, 1144 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1144_1152 checked1152_1155

private theorem checked1136_1155 : ∀ i, 1136 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1136_1144 checked1144_1155

private theorem checked1120_1155 : ∀ i, 1120 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1120_1136 checked1136_1155

private theorem checked1088_1155 : ∀ i, 1088 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1088_1120 checked1120_1155

private theorem checked1024_1155 : ∀ i, 1024 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1024_1088 checked1088_1155

end Part01024

theorem checked (i : Nat) (lo : 1024 ≤ i) (hi : i < 1155) :
    checkPatternAt edges 12 (table.read 12 i) = true :=
  Part01024.checked1024_1155 i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order12From01024
