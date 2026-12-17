/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns96912
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns96912

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked6912_6920 : ∀ i, 6912 ≤ i → i < 6920 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6912) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6920_6928 : ∀ i, 6920 ≤ i → i < 6928 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6920) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6928_6936 : ∀ i, 6928 ≤ i → i < 6936 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6928) (count := 8) rfl

private theorem checked6920_6936 : ∀ i, 6920 ≤ i → i < 6936 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6920_6928 checked6928_6936

private theorem checked6912_6936 : ∀ i, 6912 ≤ i → i < 6936 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6912_6920 checked6920_6936

set_option maxHeartbeats 1000000 in
private theorem checked6936_6944 : ∀ i, 6936 ≤ i → i < 6944 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6936) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6944_6952 : ∀ i, 6944 ≤ i → i < 6952 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6944) (count := 8) rfl

private theorem checked6936_6952 : ∀ i, 6936 ≤ i → i < 6952 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6936_6944 checked6944_6952

set_option maxHeartbeats 1000000 in
private theorem checked6952_6960 : ∀ i, 6952 ≤ i → i < 6960 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6952) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6960_6968 : ∀ i, 6960 ≤ i → i < 6968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6960) (count := 8) rfl

private theorem checked6952_6968 : ∀ i, 6952 ≤ i → i < 6968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6952_6960 checked6960_6968

private theorem checked6936_6968 : ∀ i, 6936 ≤ i → i < 6968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6936_6952 checked6952_6968

private theorem checked6912_6968 : ∀ i, 6912 ≤ i → i < 6968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6912_6936 checked6936_6968

set_option maxHeartbeats 1000000 in
private theorem checked6968_6976 : ∀ i, 6968 ≤ i → i < 6976 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6968) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6976_6984 : ∀ i, 6976 ≤ i → i < 6984 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6976) (count := 8) rfl

private theorem checked6968_6984 : ∀ i, 6968 ≤ i → i < 6984 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6968_6976 checked6976_6984

set_option maxHeartbeats 1000000 in
private theorem checked6984_6992 : ∀ i, 6984 ≤ i → i < 6992 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6984) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6992_7000 : ∀ i, 6992 ≤ i → i < 7000 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6992) (count := 8) rfl

private theorem checked6984_7000 : ∀ i, 6984 ≤ i → i < 7000 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6984_6992 checked6992_7000

private theorem checked6968_7000 : ∀ i, 6968 ≤ i → i < 7000 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6968_6984 checked6984_7000

set_option maxHeartbeats 1000000 in
private theorem checked7000_7008 : ∀ i, 7000 ≤ i → i < 7008 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 7000) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked7008_7016 : ∀ i, 7008 ≤ i → i < 7016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 7008) (count := 8) rfl

private theorem checked7000_7016 : ∀ i, 7000 ≤ i → i < 7016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked7000_7008 checked7008_7016

set_option maxHeartbeats 1000000 in
private theorem checked7016_7024 : ∀ i, 7016 ≤ i → i < 7024 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 7016) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked7024_7028 : ∀ i, 7024 ≤ i → i < 7028 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 7024) (count := 4) rfl

private theorem checked7016_7028 : ∀ i, 7016 ≤ i → i < 7028 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked7016_7024 checked7024_7028

private theorem checked7000_7028 : ∀ i, 7000 ≤ i → i < 7028 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked7000_7016 checked7016_7028

private theorem checked6968_7028 : ∀ i, 6968 ≤ i → i < 7028 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6968_7000 checked7000_7028

theorem checked6912_7028 : ∀ i, 6912 ≤ i → i < 7028 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6912_6968 checked6968_7028

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns96912
