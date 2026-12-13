/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target25/Patterns81024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target25/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target25/Patterns81024.checked1024_1205
   digest: Check patterns on eight vertices for F@?MW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target25.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target25.Patterns81024

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 500000 in
private theorem checked1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1024) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1032_1040 : ∀ i, 1032 ≤ i → i < 1040 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1032) (count := 8) rfl

private theorem checked1024_1040 : ∀ i, 1024 ≤ i → i < 1040 → checkPattern8 edges grouped i = true :=
  replay_split checked1024_1032 checked1032_1040

set_option maxHeartbeats 500000 in
private theorem checked1040_1048 : ∀ i, 1040 ≤ i → i < 1048 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1040) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1048_1056 : ∀ i, 1048 ≤ i → i < 1056 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1048) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1056_1064 : ∀ i, 1056 ≤ i → i < 1064 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1056) (count := 8) rfl

private theorem checked1048_1064 : ∀ i, 1048 ≤ i → i < 1064 → checkPattern8 edges grouped i = true :=
  replay_split checked1048_1056 checked1056_1064

private theorem checked1040_1064 : ∀ i, 1040 ≤ i → i < 1064 → checkPattern8 edges grouped i = true :=
  replay_split checked1040_1048 checked1048_1064

private theorem checked1024_1064 : ∀ i, 1024 ≤ i → i < 1064 → checkPattern8 edges grouped i = true :=
  replay_split checked1024_1040 checked1040_1064

set_option maxHeartbeats 500000 in
private theorem checked1064_1072 : ∀ i, 1064 ≤ i → i < 1072 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1064) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1072_1080 : ∀ i, 1072 ≤ i → i < 1080 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1072) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1080_1088 : ∀ i, 1080 ≤ i → i < 1088 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1080) (count := 8) rfl

private theorem checked1072_1088 : ∀ i, 1072 ≤ i → i < 1088 → checkPattern8 edges grouped i = true :=
  replay_split checked1072_1080 checked1080_1088

private theorem checked1064_1088 : ∀ i, 1064 ≤ i → i < 1088 → checkPattern8 edges grouped i = true :=
  replay_split checked1064_1072 checked1072_1088

set_option maxHeartbeats 500000 in
private theorem checked1088_1096 : ∀ i, 1088 ≤ i → i < 1096 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1088) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1096_1104 : ∀ i, 1096 ≤ i → i < 1104 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1096) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1104_1112 : ∀ i, 1104 ≤ i → i < 1112 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1104) (count := 8) rfl

private theorem checked1096_1112 : ∀ i, 1096 ≤ i → i < 1112 → checkPattern8 edges grouped i = true :=
  replay_split checked1096_1104 checked1104_1112

private theorem checked1088_1112 : ∀ i, 1088 ≤ i → i < 1112 → checkPattern8 edges grouped i = true :=
  replay_split checked1088_1096 checked1096_1112

private theorem checked1064_1112 : ∀ i, 1064 ≤ i → i < 1112 → checkPattern8 edges grouped i = true :=
  replay_split checked1064_1088 checked1088_1112

private theorem checked1024_1112 : ∀ i, 1024 ≤ i → i < 1112 → checkPattern8 edges grouped i = true :=
  replay_split checked1024_1064 checked1064_1112

set_option maxHeartbeats 500000 in
private theorem checked1112_1120 : ∀ i, 1112 ≤ i → i < 1120 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1112) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1120_1128 : ∀ i, 1120 ≤ i → i < 1128 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1120) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1128_1136 : ∀ i, 1128 ≤ i → i < 1136 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1128) (count := 8) rfl

private theorem checked1120_1136 : ∀ i, 1120 ≤ i → i < 1136 → checkPattern8 edges grouped i = true :=
  replay_split checked1120_1128 checked1128_1136

private theorem checked1112_1136 : ∀ i, 1112 ≤ i → i < 1136 → checkPattern8 edges grouped i = true :=
  replay_split checked1112_1120 checked1120_1136

set_option maxHeartbeats 500000 in
private theorem checked1136_1144 : ∀ i, 1136 ≤ i → i < 1144 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1136) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1144_1152 : ∀ i, 1144 ≤ i → i < 1152 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1144) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1152_1160 : ∀ i, 1152 ≤ i → i < 1160 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1152) (count := 8) rfl

private theorem checked1144_1160 : ∀ i, 1144 ≤ i → i < 1160 → checkPattern8 edges grouped i = true :=
  replay_split checked1144_1152 checked1152_1160

private theorem checked1136_1160 : ∀ i, 1136 ≤ i → i < 1160 → checkPattern8 edges grouped i = true :=
  replay_split checked1136_1144 checked1144_1160

private theorem checked1112_1160 : ∀ i, 1112 ≤ i → i < 1160 → checkPattern8 edges grouped i = true :=
  replay_split checked1112_1136 checked1136_1160

set_option maxHeartbeats 500000 in
private theorem checked1160_1168 : ∀ i, 1160 ≤ i → i < 1168 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1160) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1168_1176 : ∀ i, 1168 ≤ i → i < 1176 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1168) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1176_1184 : ∀ i, 1176 ≤ i → i < 1184 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1176) (count := 8) rfl

private theorem checked1168_1184 : ∀ i, 1168 ≤ i → i < 1184 → checkPattern8 edges grouped i = true :=
  replay_split checked1168_1176 checked1176_1184

private theorem checked1160_1184 : ∀ i, 1160 ≤ i → i < 1184 → checkPattern8 edges grouped i = true :=
  replay_split checked1160_1168 checked1168_1184

set_option maxHeartbeats 500000 in
private theorem checked1184_1192 : ∀ i, 1184 ≤ i → i < 1192 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1184) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1192_1200 : ∀ i, 1192 ≤ i → i < 1200 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1192) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1200_1205 : ∀ i, 1200 ≤ i → i < 1205 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1200) (count := 5) rfl

private theorem checked1192_1205 : ∀ i, 1192 ≤ i → i < 1205 → checkPattern8 edges grouped i = true :=
  replay_split checked1192_1200 checked1200_1205

private theorem checked1184_1205 : ∀ i, 1184 ≤ i → i < 1205 → checkPattern8 edges grouped i = true :=
  replay_split checked1184_1192 checked1192_1205

private theorem checked1160_1205 : ∀ i, 1160 ≤ i → i < 1205 → checkPattern8 edges grouped i = true :=
  replay_split checked1160_1184 checked1184_1205

private theorem checked1112_1205 : ∀ i, 1112 ≤ i → i < 1205 → checkPattern8 edges grouped i = true :=
  replay_split checked1112_1160 checked1160_1205

theorem checked1024_1205 :
     ∀ i, 1024 ≤ i → i < 1205 → checkPattern8 edges grouped i = true :=
  replay_split checked1024_1112 checked1112_1205

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 225

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target25.Patterns81024
