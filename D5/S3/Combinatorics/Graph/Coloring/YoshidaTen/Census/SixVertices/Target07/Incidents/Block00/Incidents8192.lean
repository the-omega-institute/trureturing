/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents8192
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents8192.checked8192_10240
   digest: Check incidents8192 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents8192

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked8192_8256 : ∀ i, 8192 ≤ i → i < 8256 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8192) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8256_8320 : ∀ i, 8256 ≤ i → i < 8320 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8256) (count := 64) rfl

private theorem checked8192_8320 : ∀ i, 8192 ≤ i → i < 8320 → checkIncident grouped i = true :=
  replay_split checked8192_8256 checked8256_8320

set_option maxHeartbeats 600000 in
private theorem checked8320_8384 : ∀ i, 8320 ≤ i → i < 8384 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8320) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8384_8448 : ∀ i, 8384 ≤ i → i < 8448 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8384) (count := 64) rfl

private theorem checked8320_8448 : ∀ i, 8320 ≤ i → i < 8448 → checkIncident grouped i = true :=
  replay_split checked8320_8384 checked8384_8448

private theorem checked8192_8448 : ∀ i, 8192 ≤ i → i < 8448 → checkIncident grouped i = true :=
  replay_split checked8192_8320 checked8320_8448

set_option maxHeartbeats 600000 in
private theorem checked8448_8512 : ∀ i, 8448 ≤ i → i < 8512 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8448) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8512_8576 : ∀ i, 8512 ≤ i → i < 8576 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8512) (count := 64) rfl

private theorem checked8448_8576 : ∀ i, 8448 ≤ i → i < 8576 → checkIncident grouped i = true :=
  replay_split checked8448_8512 checked8512_8576

set_option maxHeartbeats 600000 in
private theorem checked8576_8640 : ∀ i, 8576 ≤ i → i < 8640 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8576) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8640_8704 : ∀ i, 8640 ≤ i → i < 8704 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8640) (count := 64) rfl

private theorem checked8576_8704 : ∀ i, 8576 ≤ i → i < 8704 → checkIncident grouped i = true :=
  replay_split checked8576_8640 checked8640_8704

private theorem checked8448_8704 : ∀ i, 8448 ≤ i → i < 8704 → checkIncident grouped i = true :=
  replay_split checked8448_8576 checked8576_8704

private theorem checked8192_8704 : ∀ i, 8192 ≤ i → i < 8704 → checkIncident grouped i = true :=
  replay_split checked8192_8448 checked8448_8704

set_option maxHeartbeats 600000 in
private theorem checked8704_8768 : ∀ i, 8704 ≤ i → i < 8768 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8704) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8768_8832 : ∀ i, 8768 ≤ i → i < 8832 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8768) (count := 64) rfl

private theorem checked8704_8832 : ∀ i, 8704 ≤ i → i < 8832 → checkIncident grouped i = true :=
  replay_split checked8704_8768 checked8768_8832

set_option maxHeartbeats 600000 in
private theorem checked8832_8896 : ∀ i, 8832 ≤ i → i < 8896 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8832) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8896_8960 : ∀ i, 8896 ≤ i → i < 8960 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8896) (count := 64) rfl

private theorem checked8832_8960 : ∀ i, 8832 ≤ i → i < 8960 → checkIncident grouped i = true :=
  replay_split checked8832_8896 checked8896_8960

private theorem checked8704_8960 : ∀ i, 8704 ≤ i → i < 8960 → checkIncident grouped i = true :=
  replay_split checked8704_8832 checked8832_8960

set_option maxHeartbeats 600000 in
private theorem checked8960_9024 : ∀ i, 8960 ≤ i → i < 9024 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8960) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9024_9088 : ∀ i, 9024 ≤ i → i < 9088 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9024) (count := 64) rfl

private theorem checked8960_9088 : ∀ i, 8960 ≤ i → i < 9088 → checkIncident grouped i = true :=
  replay_split checked8960_9024 checked9024_9088

set_option maxHeartbeats 600000 in
private theorem checked9088_9152 : ∀ i, 9088 ≤ i → i < 9152 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9088) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9152_9216 : ∀ i, 9152 ≤ i → i < 9216 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9152) (count := 64) rfl

private theorem checked9088_9216 : ∀ i, 9088 ≤ i → i < 9216 → checkIncident grouped i = true :=
  replay_split checked9088_9152 checked9152_9216

private theorem checked8960_9216 : ∀ i, 8960 ≤ i → i < 9216 → checkIncident grouped i = true :=
  replay_split checked8960_9088 checked9088_9216

private theorem checked8704_9216 : ∀ i, 8704 ≤ i → i < 9216 → checkIncident grouped i = true :=
  replay_split checked8704_8960 checked8960_9216

private theorem checked8192_9216 : ∀ i, 8192 ≤ i → i < 9216 → checkIncident grouped i = true :=
  replay_split checked8192_8704 checked8704_9216

set_option maxHeartbeats 600000 in
private theorem checked9216_9280 : ∀ i, 9216 ≤ i → i < 9280 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9216) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9280_9344 : ∀ i, 9280 ≤ i → i < 9344 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9280) (count := 64) rfl

private theorem checked9216_9344 : ∀ i, 9216 ≤ i → i < 9344 → checkIncident grouped i = true :=
  replay_split checked9216_9280 checked9280_9344

set_option maxHeartbeats 600000 in
private theorem checked9344_9408 : ∀ i, 9344 ≤ i → i < 9408 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9344) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9408_9472 : ∀ i, 9408 ≤ i → i < 9472 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9408) (count := 64) rfl

private theorem checked9344_9472 : ∀ i, 9344 ≤ i → i < 9472 → checkIncident grouped i = true :=
  replay_split checked9344_9408 checked9408_9472

private theorem checked9216_9472 : ∀ i, 9216 ≤ i → i < 9472 → checkIncident grouped i = true :=
  replay_split checked9216_9344 checked9344_9472

set_option maxHeartbeats 600000 in
private theorem checked9472_9536 : ∀ i, 9472 ≤ i → i < 9536 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9472) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9536_9600 : ∀ i, 9536 ≤ i → i < 9600 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9536) (count := 64) rfl

private theorem checked9472_9600 : ∀ i, 9472 ≤ i → i < 9600 → checkIncident grouped i = true :=
  replay_split checked9472_9536 checked9536_9600

set_option maxHeartbeats 600000 in
private theorem checked9600_9664 : ∀ i, 9600 ≤ i → i < 9664 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9600) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9664_9728 : ∀ i, 9664 ≤ i → i < 9728 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9664) (count := 64) rfl

private theorem checked9600_9728 : ∀ i, 9600 ≤ i → i < 9728 → checkIncident grouped i = true :=
  replay_split checked9600_9664 checked9664_9728

private theorem checked9472_9728 : ∀ i, 9472 ≤ i → i < 9728 → checkIncident grouped i = true :=
  replay_split checked9472_9600 checked9600_9728

private theorem checked9216_9728 : ∀ i, 9216 ≤ i → i < 9728 → checkIncident grouped i = true :=
  replay_split checked9216_9472 checked9472_9728

set_option maxHeartbeats 600000 in
private theorem checked9728_9792 : ∀ i, 9728 ≤ i → i < 9792 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9728) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9792_9856 : ∀ i, 9792 ≤ i → i < 9856 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9792) (count := 64) rfl

private theorem checked9728_9856 : ∀ i, 9728 ≤ i → i < 9856 → checkIncident grouped i = true :=
  replay_split checked9728_9792 checked9792_9856

set_option maxHeartbeats 600000 in
private theorem checked9856_9920 : ∀ i, 9856 ≤ i → i < 9920 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9856) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9920_9984 : ∀ i, 9920 ≤ i → i < 9984 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9920) (count := 64) rfl

private theorem checked9856_9984 : ∀ i, 9856 ≤ i → i < 9984 → checkIncident grouped i = true :=
  replay_split checked9856_9920 checked9920_9984

private theorem checked9728_9984 : ∀ i, 9728 ≤ i → i < 9984 → checkIncident grouped i = true :=
  replay_split checked9728_9856 checked9856_9984

set_option maxHeartbeats 600000 in
private theorem checked9984_10048 : ∀ i, 9984 ≤ i → i < 10048 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9984) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked10048_10112 : ∀ i, 10048 ≤ i → i < 10112 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10048) (count := 64) rfl

private theorem checked9984_10112 : ∀ i, 9984 ≤ i → i < 10112 → checkIncident grouped i = true :=
  replay_split checked9984_10048 checked10048_10112

set_option maxHeartbeats 600000 in
private theorem checked10112_10176 : ∀ i, 10112 ≤ i → i < 10176 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10112) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked10176_10240 : ∀ i, 10176 ≤ i → i < 10240 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10176) (count := 64) rfl

private theorem checked10112_10240 : ∀ i, 10112 ≤ i → i < 10240 → checkIncident grouped i = true :=
  replay_split checked10112_10176 checked10176_10240

private theorem checked9984_10240 : ∀ i, 9984 ≤ i → i < 10240 → checkIncident grouped i = true :=
  replay_split checked9984_10112 checked10112_10240

private theorem checked9728_10240 : ∀ i, 9728 ≤ i → i < 10240 → checkIncident grouped i = true :=
  replay_split checked9728_9984 checked9984_10240

private theorem checked9216_10240 : ∀ i, 9216 ≤ i → i < 10240 → checkIncident grouped i = true :=
  replay_split checked9216_9728 checked9728_10240

theorem checked8192_10240 : ∀ i, 8192 ≤ i → i < 10240 → checkIncident grouped i = true :=
  replay_split checked8192_9216 checked9216_10240

set_option linter.style.longLine.maxLineLength 257

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents8192
