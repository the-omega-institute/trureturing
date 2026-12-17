/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns94864
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns94864

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked4864_4872 : ∀ i, 4864 ≤ i → i < 4872 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4864) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4872_4880 : ∀ i, 4872 ≤ i → i < 4880 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4872) (count := 8) rfl

private theorem checked4864_4880 : ∀ i, 4864 ≤ i → i < 4880 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4864_4872 checked4872_4880

set_option maxHeartbeats 1000000 in
private theorem checked4880_4888 : ∀ i, 4880 ≤ i → i < 4888 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4880) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4888_4896 : ∀ i, 4888 ≤ i → i < 4896 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4888) (count := 8) rfl

private theorem checked4880_4896 : ∀ i, 4880 ≤ i → i < 4896 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4880_4888 checked4888_4896

private theorem checked4864_4896 : ∀ i, 4864 ≤ i → i < 4896 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4864_4880 checked4880_4896

set_option maxHeartbeats 1000000 in
private theorem checked4896_4904 : ∀ i, 4896 ≤ i → i < 4904 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4896) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4904_4912 : ∀ i, 4904 ≤ i → i < 4912 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4904) (count := 8) rfl

private theorem checked4896_4912 : ∀ i, 4896 ≤ i → i < 4912 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4896_4904 checked4904_4912

set_option maxHeartbeats 1000000 in
private theorem checked4912_4920 : ∀ i, 4912 ≤ i → i < 4920 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4912) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4920_4928 : ∀ i, 4920 ≤ i → i < 4928 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4920) (count := 8) rfl

private theorem checked4912_4928 : ∀ i, 4912 ≤ i → i < 4928 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4912_4920 checked4920_4928

private theorem checked4896_4928 : ∀ i, 4896 ≤ i → i < 4928 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4896_4912 checked4912_4928

private theorem checked4864_4928 : ∀ i, 4864 ≤ i → i < 4928 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4864_4896 checked4896_4928

set_option maxHeartbeats 1000000 in
private theorem checked4928_4936 : ∀ i, 4928 ≤ i → i < 4936 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4928) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4936_4944 : ∀ i, 4936 ≤ i → i < 4944 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4936) (count := 8) rfl

private theorem checked4928_4944 : ∀ i, 4928 ≤ i → i < 4944 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4928_4936 checked4936_4944

set_option maxHeartbeats 1000000 in
private theorem checked4944_4952 : ∀ i, 4944 ≤ i → i < 4952 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4944) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4952_4960 : ∀ i, 4952 ≤ i → i < 4960 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4952) (count := 8) rfl

private theorem checked4944_4960 : ∀ i, 4944 ≤ i → i < 4960 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4944_4952 checked4952_4960

private theorem checked4928_4960 : ∀ i, 4928 ≤ i → i < 4960 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4928_4944 checked4944_4960

set_option maxHeartbeats 1000000 in
private theorem checked4960_4968 : ∀ i, 4960 ≤ i → i < 4968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4960) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4968_4976 : ∀ i, 4968 ≤ i → i < 4976 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4968) (count := 8) rfl

private theorem checked4960_4976 : ∀ i, 4960 ≤ i → i < 4976 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4960_4968 checked4968_4976

set_option maxHeartbeats 1000000 in
private theorem checked4976_4984 : ∀ i, 4976 ≤ i → i < 4984 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4976) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4984_4992 : ∀ i, 4984 ≤ i → i < 4992 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4984) (count := 8) rfl

private theorem checked4976_4992 : ∀ i, 4976 ≤ i → i < 4992 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4976_4984 checked4984_4992

private theorem checked4960_4992 : ∀ i, 4960 ≤ i → i < 4992 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4960_4976 checked4976_4992

private theorem checked4928_4992 : ∀ i, 4928 ≤ i → i < 4992 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4928_4960 checked4960_4992

private theorem checked4864_4992 : ∀ i, 4864 ≤ i → i < 4992 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4864_4928 checked4928_4992

set_option maxHeartbeats 1000000 in
private theorem checked4992_5000 : ∀ i, 4992 ≤ i → i < 5000 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4992) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5000_5008 : ∀ i, 5000 ≤ i → i < 5008 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5000) (count := 8) rfl

private theorem checked4992_5008 : ∀ i, 4992 ≤ i → i < 5008 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4992_5000 checked5000_5008

set_option maxHeartbeats 1000000 in
private theorem checked5008_5016 : ∀ i, 5008 ≤ i → i < 5016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5008) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5016_5024 : ∀ i, 5016 ≤ i → i < 5024 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5016) (count := 8) rfl

private theorem checked5008_5024 : ∀ i, 5008 ≤ i → i < 5024 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5008_5016 checked5016_5024

private theorem checked4992_5024 : ∀ i, 4992 ≤ i → i < 5024 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4992_5008 checked5008_5024

set_option maxHeartbeats 1000000 in
private theorem checked5024_5032 : ∀ i, 5024 ≤ i → i < 5032 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5024) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5032_5040 : ∀ i, 5032 ≤ i → i < 5040 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5032) (count := 8) rfl

private theorem checked5024_5040 : ∀ i, 5024 ≤ i → i < 5040 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5024_5032 checked5032_5040

set_option maxHeartbeats 1000000 in
private theorem checked5040_5048 : ∀ i, 5040 ≤ i → i < 5048 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5040) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5048_5056 : ∀ i, 5048 ≤ i → i < 5056 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5048) (count := 8) rfl

private theorem checked5040_5056 : ∀ i, 5040 ≤ i → i < 5056 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5040_5048 checked5048_5056

private theorem checked5024_5056 : ∀ i, 5024 ≤ i → i < 5056 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5024_5040 checked5040_5056

private theorem checked4992_5056 : ∀ i, 4992 ≤ i → i < 5056 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4992_5024 checked5024_5056

set_option maxHeartbeats 1000000 in
private theorem checked5056_5064 : ∀ i, 5056 ≤ i → i < 5064 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5056) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5064_5072 : ∀ i, 5064 ≤ i → i < 5072 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5064) (count := 8) rfl

private theorem checked5056_5072 : ∀ i, 5056 ≤ i → i < 5072 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5056_5064 checked5064_5072

set_option maxHeartbeats 1000000 in
private theorem checked5072_5080 : ∀ i, 5072 ≤ i → i < 5080 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5072) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5080_5088 : ∀ i, 5080 ≤ i → i < 5088 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5080) (count := 8) rfl

private theorem checked5072_5088 : ∀ i, 5072 ≤ i → i < 5088 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5072_5080 checked5080_5088

private theorem checked5056_5088 : ∀ i, 5056 ≤ i → i < 5088 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5056_5072 checked5072_5088

set_option maxHeartbeats 1000000 in
private theorem checked5088_5096 : ∀ i, 5088 ≤ i → i < 5096 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5088) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5096_5104 : ∀ i, 5096 ≤ i → i < 5104 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5096) (count := 8) rfl

private theorem checked5088_5104 : ∀ i, 5088 ≤ i → i < 5104 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5088_5096 checked5096_5104

set_option maxHeartbeats 1000000 in
private theorem checked5104_5112 : ∀ i, 5104 ≤ i → i < 5112 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5104) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5112_5120 : ∀ i, 5112 ≤ i → i < 5120 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5112) (count := 8) rfl

private theorem checked5104_5120 : ∀ i, 5104 ≤ i → i < 5120 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5104_5112 checked5112_5120

private theorem checked5088_5120 : ∀ i, 5088 ≤ i → i < 5120 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5088_5104 checked5104_5120

private theorem checked5056_5120 : ∀ i, 5056 ≤ i → i < 5120 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5056_5088 checked5088_5120

private theorem checked4992_5120 : ∀ i, 4992 ≤ i → i < 5120 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4992_5056 checked5056_5120

theorem checked4864_5120 : ∀ i, 4864 ≤ i → i < 5120 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4864_4992 checked4992_5120

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns94864
