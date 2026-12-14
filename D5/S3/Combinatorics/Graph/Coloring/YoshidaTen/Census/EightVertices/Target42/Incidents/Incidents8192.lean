/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Incidents/Incidents8192
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Incidents/Incidents8192.checked8192_9472
   digest: Check incidents8192 in the prefix replay for G?o__K. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Incidents8192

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

set_option maxHeartbeats 600000 in
private theorem checked8448_8512 : ∀ i, 8448 ≤ i → i < 8512 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8448) (count := 64) rfl

private theorem checked8384_8512 : ∀ i, 8384 ≤ i → i < 8512 → checkIncident grouped i = true :=
  replay_split checked8384_8448 checked8448_8512

private theorem checked8320_8512 : ∀ i, 8320 ≤ i → i < 8512 → checkIncident grouped i = true :=
  replay_split checked8320_8384 checked8384_8512

private theorem checked8192_8512 : ∀ i, 8192 ≤ i → i < 8512 → checkIncident grouped i = true :=
  replay_split checked8192_8320 checked8320_8512

set_option maxHeartbeats 600000 in
private theorem checked8512_8576 : ∀ i, 8512 ≤ i → i < 8576 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8512) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8576_8640 : ∀ i, 8576 ≤ i → i < 8640 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8576) (count := 64) rfl

private theorem checked8512_8640 : ∀ i, 8512 ≤ i → i < 8640 → checkIncident grouped i = true :=
  replay_split checked8512_8576 checked8576_8640

set_option maxHeartbeats 600000 in
private theorem checked8640_8704 : ∀ i, 8640 ≤ i → i < 8704 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8640) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8704_8768 : ∀ i, 8704 ≤ i → i < 8768 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8704) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8768_8832 : ∀ i, 8768 ≤ i → i < 8832 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8768) (count := 64) rfl

private theorem checked8704_8832 : ∀ i, 8704 ≤ i → i < 8832 → checkIncident grouped i = true :=
  replay_split checked8704_8768 checked8768_8832

private theorem checked8640_8832 : ∀ i, 8640 ≤ i → i < 8832 → checkIncident grouped i = true :=
  replay_split checked8640_8704 checked8704_8832

private theorem checked8512_8832 : ∀ i, 8512 ≤ i → i < 8832 → checkIncident grouped i = true :=
  replay_split checked8512_8640 checked8640_8832

private theorem checked8192_8832 : ∀ i, 8192 ≤ i → i < 8832 → checkIncident grouped i = true :=
  replay_split checked8192_8512 checked8512_8832

set_option maxHeartbeats 600000 in
private theorem checked8832_8896 : ∀ i, 8832 ≤ i → i < 8896 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8832) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8896_8960 : ∀ i, 8896 ≤ i → i < 8960 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8896) (count := 64) rfl

private theorem checked8832_8960 : ∀ i, 8832 ≤ i → i < 8960 → checkIncident grouped i = true :=
  replay_split checked8832_8896 checked8896_8960

set_option maxHeartbeats 600000 in
private theorem checked8960_9024 : ∀ i, 8960 ≤ i → i < 9024 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8960) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9024_9088 : ∀ i, 9024 ≤ i → i < 9088 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9024) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9088_9152 : ∀ i, 9088 ≤ i → i < 9152 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9088) (count := 64) rfl

private theorem checked9024_9152 : ∀ i, 9024 ≤ i → i < 9152 → checkIncident grouped i = true :=
  replay_split checked9024_9088 checked9088_9152

private theorem checked8960_9152 : ∀ i, 8960 ≤ i → i < 9152 → checkIncident grouped i = true :=
  replay_split checked8960_9024 checked9024_9152

private theorem checked8832_9152 : ∀ i, 8832 ≤ i → i < 9152 → checkIncident grouped i = true :=
  replay_split checked8832_8960 checked8960_9152

set_option maxHeartbeats 600000 in
private theorem checked9152_9216 : ∀ i, 9152 ≤ i → i < 9216 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9152) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9216_9280 : ∀ i, 9216 ≤ i → i < 9280 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9216) (count := 64) rfl

private theorem checked9152_9280 : ∀ i, 9152 ≤ i → i < 9280 → checkIncident grouped i = true :=
  replay_split checked9152_9216 checked9216_9280

set_option maxHeartbeats 600000 in
private theorem checked9280_9344 : ∀ i, 9280 ≤ i → i < 9344 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9280) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9344_9408 : ∀ i, 9344 ≤ i → i < 9408 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9344) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked9408_9472 : ∀ i, 9408 ≤ i → i < 9472 → checkIncident grouped i = true :=
  checkBlock_sound (start := 9408) (count := 64) rfl

private theorem checked9344_9472 : ∀ i, 9344 ≤ i → i < 9472 → checkIncident grouped i = true :=
  replay_split checked9344_9408 checked9408_9472

private theorem checked9280_9472 : ∀ i, 9280 ≤ i → i < 9472 → checkIncident grouped i = true :=
  replay_split checked9280_9344 checked9344_9472

private theorem checked9152_9472 : ∀ i, 9152 ≤ i → i < 9472 → checkIncident grouped i = true :=
  replay_split checked9152_9280 checked9280_9472

private theorem checked8832_9472 : ∀ i, 8832 ≤ i → i < 9472 → checkIncident grouped i = true :=
  replay_split checked8832_9152 checked9152_9472

theorem checked8192_9472 : ∀ i, 8192 ≤ i → i < 9472 → checkIncident grouped i = true :=
  replay_split checked8192_8832 checked8832_9472

set_option linter.style.longLine.maxLineLength 260

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Incidents8192
