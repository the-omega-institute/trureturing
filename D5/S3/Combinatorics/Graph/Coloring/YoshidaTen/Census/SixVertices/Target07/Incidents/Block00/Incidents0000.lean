/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents0000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents0000.checked0_2048
   digest: Check incidents0000 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents0000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked0_64 : ∀ i, 0 ≤ i → i < 64 → checkIncident grouped i = true :=
  checkBlock_sound (start := 0) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked64_128 : ∀ i, 64 ≤ i → i < 128 → checkIncident grouped i = true :=
  checkBlock_sound (start := 64) (count := 64) rfl

private theorem checked0_128 : ∀ i, 0 ≤ i → i < 128 → checkIncident grouped i = true :=
  replay_split checked0_64 checked64_128

set_option maxHeartbeats 600000 in
private theorem checked128_192 : ∀ i, 128 ≤ i → i < 192 → checkIncident grouped i = true :=
  checkBlock_sound (start := 128) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked192_256 : ∀ i, 192 ≤ i → i < 256 → checkIncident grouped i = true :=
  checkBlock_sound (start := 192) (count := 64) rfl

private theorem checked128_256 : ∀ i, 128 ≤ i → i < 256 → checkIncident grouped i = true :=
  replay_split checked128_192 checked192_256

private theorem checked0_256 : ∀ i, 0 ≤ i → i < 256 → checkIncident grouped i = true :=
  replay_split checked0_128 checked128_256

set_option maxHeartbeats 600000 in
private theorem checked256_320 : ∀ i, 256 ≤ i → i < 320 → checkIncident grouped i = true :=
  checkBlock_sound (start := 256) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked320_384 : ∀ i, 320 ≤ i → i < 384 → checkIncident grouped i = true :=
  checkBlock_sound (start := 320) (count := 64) rfl

private theorem checked256_384 : ∀ i, 256 ≤ i → i < 384 → checkIncident grouped i = true :=
  replay_split checked256_320 checked320_384

set_option maxHeartbeats 600000 in
private theorem checked384_448 : ∀ i, 384 ≤ i → i < 448 → checkIncident grouped i = true :=
  checkBlock_sound (start := 384) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked448_512 : ∀ i, 448 ≤ i → i < 512 → checkIncident grouped i = true :=
  checkBlock_sound (start := 448) (count := 64) rfl

private theorem checked384_512 : ∀ i, 384 ≤ i → i < 512 → checkIncident grouped i = true :=
  replay_split checked384_448 checked448_512

private theorem checked256_512 : ∀ i, 256 ≤ i → i < 512 → checkIncident grouped i = true :=
  replay_split checked256_384 checked384_512

private theorem checked0_512 : ∀ i, 0 ≤ i → i < 512 → checkIncident grouped i = true :=
  replay_split checked0_256 checked256_512

set_option maxHeartbeats 600000 in
private theorem checked512_576 : ∀ i, 512 ≤ i → i < 576 → checkIncident grouped i = true :=
  checkBlock_sound (start := 512) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked576_640 : ∀ i, 576 ≤ i → i < 640 → checkIncident grouped i = true :=
  checkBlock_sound (start := 576) (count := 64) rfl

private theorem checked512_640 : ∀ i, 512 ≤ i → i < 640 → checkIncident grouped i = true :=
  replay_split checked512_576 checked576_640

set_option maxHeartbeats 600000 in
private theorem checked640_704 : ∀ i, 640 ≤ i → i < 704 → checkIncident grouped i = true :=
  checkBlock_sound (start := 640) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked704_768 : ∀ i, 704 ≤ i → i < 768 → checkIncident grouped i = true :=
  checkBlock_sound (start := 704) (count := 64) rfl

private theorem checked640_768 : ∀ i, 640 ≤ i → i < 768 → checkIncident grouped i = true :=
  replay_split checked640_704 checked704_768

private theorem checked512_768 : ∀ i, 512 ≤ i → i < 768 → checkIncident grouped i = true :=
  replay_split checked512_640 checked640_768

set_option maxHeartbeats 600000 in
private theorem checked768_832 : ∀ i, 768 ≤ i → i < 832 → checkIncident grouped i = true :=
  checkBlock_sound (start := 768) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked832_896 : ∀ i, 832 ≤ i → i < 896 → checkIncident grouped i = true :=
  checkBlock_sound (start := 832) (count := 64) rfl

private theorem checked768_896 : ∀ i, 768 ≤ i → i < 896 → checkIncident grouped i = true :=
  replay_split checked768_832 checked832_896

set_option maxHeartbeats 600000 in
private theorem checked896_960 : ∀ i, 896 ≤ i → i < 960 → checkIncident grouped i = true :=
  checkBlock_sound (start := 896) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked960_1024 : ∀ i, 960 ≤ i → i < 1024 → checkIncident grouped i = true :=
  checkBlock_sound (start := 960) (count := 64) rfl

private theorem checked896_1024 : ∀ i, 896 ≤ i → i < 1024 → checkIncident grouped i = true :=
  replay_split checked896_960 checked960_1024

private theorem checked768_1024 : ∀ i, 768 ≤ i → i < 1024 → checkIncident grouped i = true :=
  replay_split checked768_896 checked896_1024

private theorem checked512_1024 : ∀ i, 512 ≤ i → i < 1024 → checkIncident grouped i = true :=
  replay_split checked512_768 checked768_1024

private theorem checked0_1024 : ∀ i, 0 ≤ i → i < 1024 → checkIncident grouped i = true :=
  replay_split checked0_512 checked512_1024

set_option maxHeartbeats 600000 in
private theorem checked1024_1088 : ∀ i, 1024 ≤ i → i < 1088 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1024) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked1088_1152 : ∀ i, 1088 ≤ i → i < 1152 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1088) (count := 64) rfl

private theorem checked1024_1152 : ∀ i, 1024 ≤ i → i < 1152 → checkIncident grouped i = true :=
  replay_split checked1024_1088 checked1088_1152

set_option maxHeartbeats 600000 in
private theorem checked1152_1216 : ∀ i, 1152 ≤ i → i < 1216 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1152) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked1216_1280 : ∀ i, 1216 ≤ i → i < 1280 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1216) (count := 64) rfl

private theorem checked1152_1280 : ∀ i, 1152 ≤ i → i < 1280 → checkIncident grouped i = true :=
  replay_split checked1152_1216 checked1216_1280

private theorem checked1024_1280 : ∀ i, 1024 ≤ i → i < 1280 → checkIncident grouped i = true :=
  replay_split checked1024_1152 checked1152_1280

set_option maxHeartbeats 600000 in
private theorem checked1280_1344 : ∀ i, 1280 ≤ i → i < 1344 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1280) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked1344_1408 : ∀ i, 1344 ≤ i → i < 1408 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1344) (count := 64) rfl

private theorem checked1280_1408 : ∀ i, 1280 ≤ i → i < 1408 → checkIncident grouped i = true :=
  replay_split checked1280_1344 checked1344_1408

set_option maxHeartbeats 600000 in
private theorem checked1408_1472 : ∀ i, 1408 ≤ i → i < 1472 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1408) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked1472_1536 : ∀ i, 1472 ≤ i → i < 1536 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1472) (count := 64) rfl

private theorem checked1408_1536 : ∀ i, 1408 ≤ i → i < 1536 → checkIncident grouped i = true :=
  replay_split checked1408_1472 checked1472_1536

private theorem checked1280_1536 : ∀ i, 1280 ≤ i → i < 1536 → checkIncident grouped i = true :=
  replay_split checked1280_1408 checked1408_1536

private theorem checked1024_1536 : ∀ i, 1024 ≤ i → i < 1536 → checkIncident grouped i = true :=
  replay_split checked1024_1280 checked1280_1536

set_option maxHeartbeats 600000 in
private theorem checked1536_1600 : ∀ i, 1536 ≤ i → i < 1600 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1536) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked1600_1664 : ∀ i, 1600 ≤ i → i < 1664 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1600) (count := 64) rfl

private theorem checked1536_1664 : ∀ i, 1536 ≤ i → i < 1664 → checkIncident grouped i = true :=
  replay_split checked1536_1600 checked1600_1664

set_option maxHeartbeats 600000 in
private theorem checked1664_1728 : ∀ i, 1664 ≤ i → i < 1728 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1664) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked1728_1792 : ∀ i, 1728 ≤ i → i < 1792 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1728) (count := 64) rfl

private theorem checked1664_1792 : ∀ i, 1664 ≤ i → i < 1792 → checkIncident grouped i = true :=
  replay_split checked1664_1728 checked1728_1792

private theorem checked1536_1792 : ∀ i, 1536 ≤ i → i < 1792 → checkIncident grouped i = true :=
  replay_split checked1536_1664 checked1664_1792

set_option maxHeartbeats 600000 in
private theorem checked1792_1856 : ∀ i, 1792 ≤ i → i < 1856 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1792) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked1856_1920 : ∀ i, 1856 ≤ i → i < 1920 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1856) (count := 64) rfl

private theorem checked1792_1920 : ∀ i, 1792 ≤ i → i < 1920 → checkIncident grouped i = true :=
  replay_split checked1792_1856 checked1856_1920

set_option maxHeartbeats 600000 in
private theorem checked1920_1984 : ∀ i, 1920 ≤ i → i < 1984 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1920) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked1984_2048 : ∀ i, 1984 ≤ i → i < 2048 → checkIncident grouped i = true :=
  checkBlock_sound (start := 1984) (count := 64) rfl

private theorem checked1920_2048 : ∀ i, 1920 ≤ i → i < 2048 → checkIncident grouped i = true :=
  replay_split checked1920_1984 checked1984_2048

private theorem checked1792_2048 : ∀ i, 1792 ≤ i → i < 2048 → checkIncident grouped i = true :=
  replay_split checked1792_1920 checked1920_2048

private theorem checked1536_2048 : ∀ i, 1536 ≤ i → i < 2048 → checkIncident grouped i = true :=
  replay_split checked1536_1792 checked1792_2048

private theorem checked1024_2048 : ∀ i, 1024 ≤ i → i < 2048 → checkIncident grouped i = true :=
  replay_split checked1024_1536 checked1536_2048

theorem checked0_2048 : ∀ i, 0 ≤ i → i < 2048 → checkIncident grouped i = true :=
  replay_split checked0_1024 checked1024_2048

set_option linter.style.longLine.maxLineLength 253

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents0000
