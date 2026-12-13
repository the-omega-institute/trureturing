/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37/Patterns81024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37/Patterns81024.checked1024_1076
   digest: Check patterns on eight vertices for G??CZ_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Patterns81024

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

set_option maxHeartbeats 500000 in
private theorem checked1040_1048 : ∀ i, 1040 ≤ i → i < 1048 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1040) (count := 8) rfl

private theorem checked1032_1048 : ∀ i, 1032 ≤ i → i < 1048 → checkPattern8 edges grouped i = true :=
  replay_split checked1032_1040 checked1040_1048

private theorem checked1024_1048 : ∀ i, 1024 ≤ i → i < 1048 → checkPattern8 edges grouped i = true :=
  replay_split checked1024_1032 checked1032_1048

set_option maxHeartbeats 500000 in
private theorem checked1048_1056 : ∀ i, 1048 ≤ i → i < 1056 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1048) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1056_1064 : ∀ i, 1056 ≤ i → i < 1064 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1056) (count := 8) rfl

private theorem checked1048_1064 : ∀ i, 1048 ≤ i → i < 1064 → checkPattern8 edges grouped i = true :=
  replay_split checked1048_1056 checked1056_1064

set_option maxHeartbeats 500000 in
private theorem checked1064_1072 : ∀ i, 1064 ≤ i → i < 1072 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1064) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1072_1076 : ∀ i, 1072 ≤ i → i < 1076 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1072) (count := 4) rfl

private theorem checked1064_1076 : ∀ i, 1064 ≤ i → i < 1076 → checkPattern8 edges grouped i = true :=
  replay_split checked1064_1072 checked1072_1076

private theorem checked1048_1076 : ∀ i, 1048 ≤ i → i < 1076 → checkPattern8 edges grouped i = true :=
  replay_split checked1048_1064 checked1064_1076

theorem checked1024_1076 :
     ∀ i, 1024 ≤ i → i < 1076 → checkPattern8 edges grouped i = true :=
  replay_split checked1024_1048 checked1048_1076

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 225

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Patterns81024
