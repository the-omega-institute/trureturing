/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Incidents0000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Incidents0000.checked0_1536
   digest: Check incident-edge assignments for G???^_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Incidents0000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 400000 in
private theorem checked0_64 : ∀ i, 0 ≤ i → i < 64 → checkIncident grouped i = true :=
  checkBlock_sound (start := 0) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked64_128 : ∀ i, 64 ≤ i → i < 128 → checkIncident grouped i = true :=
  checkBlock_sound (start := 64) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked128_192 : ∀ i, 128 ≤ i → i < 192 → checkIncident grouped i = true :=
  checkBlock_sound (start := 128) (count := 64) rfl

private theorem checked64_192 : ∀ i, 64 ≤ i → i < 192 → checkIncident grouped i = true :=
  replay_split checked64_128 checked128_192

private theorem checked0_192 : ∀ i, 0 ≤ i → i < 192 → checkIncident grouped i = true :=
  replay_split checked0_64 checked64_192

set_option maxHeartbeats 400000 in
private theorem checked192_256 : ∀ i, 192 ≤ i → i < 256 → checkIncident grouped i = true :=
  checkBlock_sound (start := 192) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked256_320 : ∀ i, 256 ≤ i → i < 320 → checkIncident grouped i = true :=
  checkBlock_sound (start := 256) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked320_384 : ∀ i, 320 ≤ i → i < 384 → checkIncident grouped i = true :=
  checkBlock_sound (start := 320) (count := 64) rfl

private theorem checked256_384 : ∀ i, 256 ≤ i → i < 384 → checkIncident grouped i = true :=
  replay_split checked256_320 checked320_384

private theorem checked192_384 : ∀ i, 192 ≤ i → i < 384 → checkIncident grouped i = true :=
  replay_split checked192_256 checked256_384

private theorem checked0_384 : ∀ i, 0 ≤ i → i < 384 → checkIncident grouped i = true :=
  replay_split checked0_192 checked192_384

set_option maxHeartbeats 400000 in
private theorem checked384_448 : ∀ i, 384 ≤ i → i < 448 → checkIncident grouped i = true :=
  checkBlock_sound (start := 384) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked448_512 : ∀ i, 448 ≤ i → i < 512 → checkIncident grouped i = true :=
  checkBlock_sound (start := 448) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked512_576 : ∀ i, 512 ≤ i → i < 576 → checkIncident grouped i = true :=
  checkBlock_sound (start := 512) (count := 64) rfl

private theorem checked448_576 : ∀ i, 448 ≤ i → i < 576 → checkIncident grouped i = true :=
  replay_split checked448_512 checked512_576

private theorem checked384_576 : ∀ i, 384 ≤ i → i < 576 → checkIncident grouped i = true :=
  replay_split checked384_448 checked448_576

set_option maxHeartbeats 400000 in
private theorem checked576_640 : ∀ i, 576 ≤ i → i < 640 → checkIncident grouped i = true :=
  checkBlock_sound (start := 576) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked640_704 : ∀ i, 640 ≤ i → i < 704 → checkIncident grouped i = true :=
  checkBlock_sound (start := 640) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked704_768 : ∀ i, 704 ≤ i → i < 768 → checkIncident grouped i = true :=
  checkBlock_sound (start := 704) (count := 64) rfl

private theorem checked640_768 : ∀ i, 640 ≤ i → i < 768 → checkIncident grouped i = true :=
  replay_split checked640_704 checked704_768

private theorem checked576_768 : ∀ i, 576 ≤ i → i < 768 → checkIncident grouped i = true :=
  replay_split checked576_640 checked640_768

private theorem checked384_768 : ∀ i, 384 ≤ i → i < 768 → checkIncident grouped i = true :=
  replay_split checked384_576 checked576_768

private theorem checked0_768 : ∀ i, 0 ≤ i → i < 768 → checkIncident grouped i = true :=
  replay_split checked0_384 checked384_768

set_option maxHeartbeats 400000 in
private theorem checked768_832 : ∀ i, 768 ≤ i → i < 832 → checkIncident grouped i = true :=
  checkBlock_sound (start := 768) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked832_896 : ∀ i, 832 ≤ i → i < 896 → checkIncident grouped i = true :=
  checkBlock_sound (start := 832) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked896_960 : ∀ i, 896 ≤ i → i < 960 → checkIncident grouped i = true :=
  checkBlock_sound (start := 896) (count := 64) rfl

private theorem checked832_960 : ∀ i, 832 ≤ i → i < 960 → checkIncident grouped i = true :=
  replay_split checked832_896 checked896_960

private theorem checked768_960 : ∀ i, 768 ≤ i → i < 960 → checkIncident grouped i = true :=
  replay_split checked768_832 checked832_960

set_option maxHeartbeats 400000 in
private theorem checked960_1024 : ∀ i, 960 ≤ i → i < 1024 → checkIncident grouped i = true :=
  checkBlock_sound (start := 960) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked1024_1088 : ∀ i, 1024 ≤ i → i < 1088 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1024) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked1088_1152 : ∀ i, 1088 ≤ i → i < 1152 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1088) (count := 64) rfl

private theorem checked1024_1152 : ∀ i, 1024 ≤ i → i < 1152 → checkIncident grouped i = true :=
  replay_split checked1024_1088 checked1088_1152

private theorem checked960_1152 : ∀ i, 960 ≤ i → i < 1152 → checkIncident grouped i = true :=
  replay_split checked960_1024 checked1024_1152

private theorem checked768_1152 : ∀ i, 768 ≤ i → i < 1152 → checkIncident grouped i = true :=
  replay_split checked768_960 checked960_1152

set_option maxHeartbeats 400000 in
private theorem checked1152_1216 : ∀ i, 1152 ≤ i → i < 1216 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1152) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked1216_1280 : ∀ i, 1216 ≤ i → i < 1280 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1216) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked1280_1344 : ∀ i, 1280 ≤ i → i < 1344 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1280) (count := 64) rfl

private theorem checked1216_1344 : ∀ i, 1216 ≤ i → i < 1344 → checkIncident grouped i = true :=
  replay_split checked1216_1280 checked1280_1344

private theorem checked1152_1344 : ∀ i, 1152 ≤ i → i < 1344 → checkIncident grouped i = true :=
  replay_split checked1152_1216 checked1216_1344

set_option maxHeartbeats 400000 in
private theorem checked1344_1408 : ∀ i, 1344 ≤ i → i < 1408 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1344) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked1408_1472 : ∀ i, 1408 ≤ i → i < 1472 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1408) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked1472_1536 : ∀ i, 1472 ≤ i → i < 1536 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1472) (count := 64) rfl

private theorem checked1408_1536 : ∀ i, 1408 ≤ i → i < 1536 → checkIncident grouped i = true :=
  replay_split checked1408_1472 checked1472_1536

private theorem checked1344_1536 : ∀ i, 1344 ≤ i → i < 1536 → checkIncident grouped i = true :=
  replay_split checked1344_1408 checked1408_1536

private theorem checked1152_1536 : ∀ i, 1152 ≤ i → i < 1536 → checkIncident grouped i = true :=
  replay_split checked1152_1344 checked1344_1536

private theorem checked768_1536 : ∀ i, 768 ≤ i → i < 1536 → checkIncident grouped i = true :=
  replay_split checked768_1152 checked1152_1536

theorem checked0_1536 :
     ∀ i, 0 ≤ i → i < 1536 → checkIncident grouped i = true :=
  replay_split checked0_768 checked768_1536

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 222

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Incidents0000
