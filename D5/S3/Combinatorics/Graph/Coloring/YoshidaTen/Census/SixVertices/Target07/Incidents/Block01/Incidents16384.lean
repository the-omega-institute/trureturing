/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents16384
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents16384.checked16384_18432
   digest: Check incidents16384 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents16384

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked16384_16448 : ∀ i, 16384 ≤ i → i < 16448 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16384) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked16448_16512 : ∀ i, 16448 ≤ i → i < 16512 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16448) (count := 64) rfl

private theorem checked16384_16512 : ∀ i, 16384 ≤ i → i < 16512 → checkIncident grouped i = true :=
  replay_split checked16384_16448 checked16448_16512

set_option maxHeartbeats 600000 in
private theorem checked16512_16576 : ∀ i, 16512 ≤ i → i < 16576 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16512) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked16576_16640 : ∀ i, 16576 ≤ i → i < 16640 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16576) (count := 64) rfl

private theorem checked16512_16640 : ∀ i, 16512 ≤ i → i < 16640 → checkIncident grouped i = true :=
  replay_split checked16512_16576 checked16576_16640

private theorem checked16384_16640 : ∀ i, 16384 ≤ i → i < 16640 → checkIncident grouped i = true :=
  replay_split checked16384_16512 checked16512_16640

set_option maxHeartbeats 600000 in
private theorem checked16640_16704 : ∀ i, 16640 ≤ i → i < 16704 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16640) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked16704_16768 : ∀ i, 16704 ≤ i → i < 16768 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16704) (count := 64) rfl

private theorem checked16640_16768 : ∀ i, 16640 ≤ i → i < 16768 → checkIncident grouped i = true :=
  replay_split checked16640_16704 checked16704_16768

set_option maxHeartbeats 600000 in
private theorem checked16768_16832 : ∀ i, 16768 ≤ i → i < 16832 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16768) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked16832_16896 : ∀ i, 16832 ≤ i → i < 16896 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16832) (count := 64) rfl

private theorem checked16768_16896 : ∀ i, 16768 ≤ i → i < 16896 → checkIncident grouped i = true :=
  replay_split checked16768_16832 checked16832_16896

private theorem checked16640_16896 : ∀ i, 16640 ≤ i → i < 16896 → checkIncident grouped i = true :=
  replay_split checked16640_16768 checked16768_16896

private theorem checked16384_16896 : ∀ i, 16384 ≤ i → i < 16896 → checkIncident grouped i = true :=
  replay_split checked16384_16640 checked16640_16896

set_option maxHeartbeats 600000 in
private theorem checked16896_16960 : ∀ i, 16896 ≤ i → i < 16960 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16896) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked16960_17024 : ∀ i, 16960 ≤ i → i < 17024 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16960) (count := 64) rfl

private theorem checked16896_17024 : ∀ i, 16896 ≤ i → i < 17024 → checkIncident grouped i = true :=
  replay_split checked16896_16960 checked16960_17024

set_option maxHeartbeats 600000 in
private theorem checked17024_17088 : ∀ i, 17024 ≤ i → i < 17088 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17024) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked17088_17152 : ∀ i, 17088 ≤ i → i < 17152 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17088) (count := 64) rfl

private theorem checked17024_17152 : ∀ i, 17024 ≤ i → i < 17152 → checkIncident grouped i = true :=
  replay_split checked17024_17088 checked17088_17152

private theorem checked16896_17152 : ∀ i, 16896 ≤ i → i < 17152 → checkIncident grouped i = true :=
  replay_split checked16896_17024 checked17024_17152

set_option maxHeartbeats 600000 in
private theorem checked17152_17216 : ∀ i, 17152 ≤ i → i < 17216 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17152) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked17216_17280 : ∀ i, 17216 ≤ i → i < 17280 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17216) (count := 64) rfl

private theorem checked17152_17280 : ∀ i, 17152 ≤ i → i < 17280 → checkIncident grouped i = true :=
  replay_split checked17152_17216 checked17216_17280

set_option maxHeartbeats 600000 in
private theorem checked17280_17344 : ∀ i, 17280 ≤ i → i < 17344 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17280) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked17344_17408 : ∀ i, 17344 ≤ i → i < 17408 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17344) (count := 64) rfl

private theorem checked17280_17408 : ∀ i, 17280 ≤ i → i < 17408 → checkIncident grouped i = true :=
  replay_split checked17280_17344 checked17344_17408

private theorem checked17152_17408 : ∀ i, 17152 ≤ i → i < 17408 → checkIncident grouped i = true :=
  replay_split checked17152_17280 checked17280_17408

private theorem checked16896_17408 : ∀ i, 16896 ≤ i → i < 17408 → checkIncident grouped i = true :=
  replay_split checked16896_17152 checked17152_17408

private theorem checked16384_17408 : ∀ i, 16384 ≤ i → i < 17408 → checkIncident grouped i = true :=
  replay_split checked16384_16896 checked16896_17408

set_option maxHeartbeats 600000 in
private theorem checked17408_17472 : ∀ i, 17408 ≤ i → i < 17472 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17408) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked17472_17536 : ∀ i, 17472 ≤ i → i < 17536 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17472) (count := 64) rfl

private theorem checked17408_17536 : ∀ i, 17408 ≤ i → i < 17536 → checkIncident grouped i = true :=
  replay_split checked17408_17472 checked17472_17536

set_option maxHeartbeats 600000 in
private theorem checked17536_17600 : ∀ i, 17536 ≤ i → i < 17600 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17536) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked17600_17664 : ∀ i, 17600 ≤ i → i < 17664 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17600) (count := 64) rfl

private theorem checked17536_17664 : ∀ i, 17536 ≤ i → i < 17664 → checkIncident grouped i = true :=
  replay_split checked17536_17600 checked17600_17664

private theorem checked17408_17664 : ∀ i, 17408 ≤ i → i < 17664 → checkIncident grouped i = true :=
  replay_split checked17408_17536 checked17536_17664

set_option maxHeartbeats 600000 in
private theorem checked17664_17728 : ∀ i, 17664 ≤ i → i < 17728 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17664) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked17728_17792 : ∀ i, 17728 ≤ i → i < 17792 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17728) (count := 64) rfl

private theorem checked17664_17792 : ∀ i, 17664 ≤ i → i < 17792 → checkIncident grouped i = true :=
  replay_split checked17664_17728 checked17728_17792

set_option maxHeartbeats 600000 in
private theorem checked17792_17856 : ∀ i, 17792 ≤ i → i < 17856 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17792) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked17856_17920 : ∀ i, 17856 ≤ i → i < 17920 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17856) (count := 64) rfl

private theorem checked17792_17920 : ∀ i, 17792 ≤ i → i < 17920 → checkIncident grouped i = true :=
  replay_split checked17792_17856 checked17856_17920

private theorem checked17664_17920 : ∀ i, 17664 ≤ i → i < 17920 → checkIncident grouped i = true :=
  replay_split checked17664_17792 checked17792_17920

private theorem checked17408_17920 : ∀ i, 17408 ≤ i → i < 17920 → checkIncident grouped i = true :=
  replay_split checked17408_17664 checked17664_17920

set_option maxHeartbeats 600000 in
private theorem checked17920_17984 : ∀ i, 17920 ≤ i → i < 17984 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17920) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked17984_18048 : ∀ i, 17984 ≤ i → i < 18048 → checkIncident grouped i = true :=
  checkBlock_sound (start := 17984) (count := 64) rfl

private theorem checked17920_18048 : ∀ i, 17920 ≤ i → i < 18048 → checkIncident grouped i = true :=
  replay_split checked17920_17984 checked17984_18048

set_option maxHeartbeats 600000 in
private theorem checked18048_18112 : ∀ i, 18048 ≤ i → i < 18112 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18048) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked18112_18176 : ∀ i, 18112 ≤ i → i < 18176 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18112) (count := 64) rfl

private theorem checked18048_18176 : ∀ i, 18048 ≤ i → i < 18176 → checkIncident grouped i = true :=
  replay_split checked18048_18112 checked18112_18176

private theorem checked17920_18176 : ∀ i, 17920 ≤ i → i < 18176 → checkIncident grouped i = true :=
  replay_split checked17920_18048 checked18048_18176

set_option maxHeartbeats 600000 in
private theorem checked18176_18240 : ∀ i, 18176 ≤ i → i < 18240 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18176) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked18240_18304 : ∀ i, 18240 ≤ i → i < 18304 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18240) (count := 64) rfl

private theorem checked18176_18304 : ∀ i, 18176 ≤ i → i < 18304 → checkIncident grouped i = true :=
  replay_split checked18176_18240 checked18240_18304

set_option maxHeartbeats 600000 in
private theorem checked18304_18368 : ∀ i, 18304 ≤ i → i < 18368 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18304) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked18368_18432 : ∀ i, 18368 ≤ i → i < 18432 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18368) (count := 64) rfl

private theorem checked18304_18432 : ∀ i, 18304 ≤ i → i < 18432 → checkIncident grouped i = true :=
  replay_split checked18304_18368 checked18368_18432

private theorem checked18176_18432 : ∀ i, 18176 ≤ i → i < 18432 → checkIncident grouped i = true :=
  replay_split checked18176_18304 checked18304_18432

private theorem checked17920_18432 : ∀ i, 17920 ≤ i → i < 18432 → checkIncident grouped i = true :=
  replay_split checked17920_18176 checked18176_18432

private theorem checked17408_18432 : ∀ i, 17408 ≤ i → i < 18432 → checkIncident grouped i = true :=
  replay_split checked17408_17920 checked17920_18432

theorem checked16384_18432 : ∀ i, 16384 ≤ i → i < 18432 → checkIncident grouped i = true :=
  replay_split checked16384_17408 checked17408_18432

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents16384
