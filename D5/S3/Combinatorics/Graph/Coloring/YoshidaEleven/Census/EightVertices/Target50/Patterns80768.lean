/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Patterns80768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G`?GOK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Patterns80768

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked768_776 : ∀ i, 768 ≤ i → i < 776 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 768) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked776_784 : ∀ i, 776 ≤ i → i < 784 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 776) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked784_792 : ∀ i, 784 ≤ i → i < 792 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 784) (count := 8) rfl

private theorem checked776_792 : ∀ i, 776 ≤ i → i < 792 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked776_784 checked784_792

private theorem checked768_792 : ∀ i, 768 ≤ i → i < 792 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked768_776 checked776_792

set_option maxHeartbeats 1000000 in
private theorem checked792_800 : ∀ i, 792 ≤ i → i < 800 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 792) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked800_808 : ∀ i, 800 ≤ i → i < 808 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 800) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked808_816 : ∀ i, 808 ≤ i → i < 816 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 808) (count := 8) rfl

private theorem checked800_816 : ∀ i, 800 ≤ i → i < 816 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked800_808 checked808_816

private theorem checked792_816 : ∀ i, 792 ≤ i → i < 816 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked792_800 checked800_816

private theorem checked768_816 : ∀ i, 768 ≤ i → i < 816 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked768_792 checked792_816

set_option maxHeartbeats 1000000 in
private theorem checked816_824 : ∀ i, 816 ≤ i → i < 824 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 816) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked824_832 : ∀ i, 824 ≤ i → i < 832 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 824) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked832_840 : ∀ i, 832 ≤ i → i < 840 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 832) (count := 8) rfl

private theorem checked824_840 : ∀ i, 824 ≤ i → i < 840 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked824_832 checked832_840

private theorem checked816_840 : ∀ i, 816 ≤ i → i < 840 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked816_824 checked824_840

set_option maxHeartbeats 1000000 in
private theorem checked840_848 : ∀ i, 840 ≤ i → i < 848 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 840) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked848_856 : ∀ i, 848 ≤ i → i < 856 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 848) (count := 8) rfl

private theorem checked840_856 : ∀ i, 840 ≤ i → i < 856 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked840_848 checked848_856

set_option maxHeartbeats 1000000 in
private theorem checked856_864 : ∀ i, 856 ≤ i → i < 864 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 856) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked864_870 : ∀ i, 864 ≤ i → i < 870 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  checkBlock_sound (start := 864) (count := 6) rfl

private theorem checked856_870 : ∀ i, 856 ≤ i → i < 870 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked856_864 checked864_870

private theorem checked840_870 : ∀ i, 840 ≤ i → i < 870 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked840_856 checked856_870

private theorem checked816_870 : ∀ i, 816 ≤ i → i < 870 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked816_840 checked840_870

theorem checked768_870 : ∀ i, 768 ≤ i → i < 870 → (fun i => checkPatternAt Target50.edges 8 (Target50.table.read 8 i)) i = true :=
  replay_split checked768_816 checked816_870

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Patterns80768
