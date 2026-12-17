/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08/Patterns90768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for E?Fw. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Patterns90768

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked768_776 : ∀ i, 768 ≤ i → i < 776 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 768) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked776_784 : ∀ i, 776 ≤ i → i < 784 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 776) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked784_792 : ∀ i, 784 ≤ i → i < 792 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 784) (count := 8) rfl

private theorem checked776_792 : ∀ i, 776 ≤ i → i < 792 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked776_784 checked784_792

private theorem checked768_792 : ∀ i, 768 ≤ i → i < 792 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked768_776 checked776_792

set_option maxHeartbeats 1000000 in
private theorem checked792_800 : ∀ i, 792 ≤ i → i < 800 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 792) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked800_808 : ∀ i, 800 ≤ i → i < 808 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 800) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked808_816 : ∀ i, 808 ≤ i → i < 816 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 808) (count := 8) rfl

private theorem checked800_816 : ∀ i, 800 ≤ i → i < 816 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked800_808 checked808_816

private theorem checked792_816 : ∀ i, 792 ≤ i → i < 816 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked792_800 checked800_816

private theorem checked768_816 : ∀ i, 768 ≤ i → i < 816 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked768_792 checked792_816

set_option maxHeartbeats 1000000 in
private theorem checked816_824 : ∀ i, 816 ≤ i → i < 824 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 816) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked824_832 : ∀ i, 824 ≤ i → i < 832 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 824) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked832_840 : ∀ i, 832 ≤ i → i < 840 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 832) (count := 8) rfl

private theorem checked824_840 : ∀ i, 824 ≤ i → i < 840 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked824_832 checked832_840

private theorem checked816_840 : ∀ i, 816 ≤ i → i < 840 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked816_824 checked824_840

set_option maxHeartbeats 1000000 in
private theorem checked840_848 : ∀ i, 840 ≤ i → i < 848 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 840) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked848_856 : ∀ i, 848 ≤ i → i < 856 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 848) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked856_864 : ∀ i, 856 ≤ i → i < 864 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 856) (count := 8) rfl

private theorem checked848_864 : ∀ i, 848 ≤ i → i < 864 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked848_856 checked856_864

private theorem checked840_864 : ∀ i, 840 ≤ i → i < 864 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked840_848 checked848_864

private theorem checked816_864 : ∀ i, 816 ≤ i → i < 864 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked816_840 checked840_864

private theorem checked768_864 : ∀ i, 768 ≤ i → i < 864 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked768_816 checked816_864

set_option maxHeartbeats 1000000 in
private theorem checked864_872 : ∀ i, 864 ≤ i → i < 872 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 864) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked872_880 : ∀ i, 872 ≤ i → i < 880 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 872) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked880_888 : ∀ i, 880 ≤ i → i < 888 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 880) (count := 8) rfl

private theorem checked872_888 : ∀ i, 872 ≤ i → i < 888 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked872_880 checked880_888

private theorem checked864_888 : ∀ i, 864 ≤ i → i < 888 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked864_872 checked872_888

set_option maxHeartbeats 1000000 in
private theorem checked888_896 : ∀ i, 888 ≤ i → i < 896 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 888) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked896_904 : ∀ i, 896 ≤ i → i < 904 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 896) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked904_912 : ∀ i, 904 ≤ i → i < 912 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 904) (count := 8) rfl

private theorem checked896_912 : ∀ i, 896 ≤ i → i < 912 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked896_904 checked904_912

private theorem checked888_912 : ∀ i, 888 ≤ i → i < 912 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked888_896 checked896_912

private theorem checked864_912 : ∀ i, 864 ≤ i → i < 912 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked864_888 checked888_912

set_option maxHeartbeats 1000000 in
private theorem checked912_920 : ∀ i, 912 ≤ i → i < 920 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 912) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked920_928 : ∀ i, 920 ≤ i → i < 928 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 920) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked928_936 : ∀ i, 928 ≤ i → i < 936 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 928) (count := 8) rfl

private theorem checked920_936 : ∀ i, 920 ≤ i → i < 936 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked920_928 checked928_936

private theorem checked912_936 : ∀ i, 912 ≤ i → i < 936 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked912_920 checked920_936

set_option maxHeartbeats 1000000 in
private theorem checked936_944 : ∀ i, 936 ≤ i → i < 944 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 936) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked944_952 : ∀ i, 944 ≤ i → i < 952 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 944) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked952_959 : ∀ i, 952 ≤ i → i < 959 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  checkBlock_sound (start := 952) (count := 7) rfl

private theorem checked944_959 : ∀ i, 944 ≤ i → i < 959 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked944_952 checked952_959

private theorem checked936_959 : ∀ i, 936 ≤ i → i < 959 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked936_944 checked944_959

private theorem checked912_959 : ∀ i, 912 ≤ i → i < 959 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked912_936 checked936_959

private theorem checked864_959 : ∀ i, 864 ≤ i → i < 959 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked864_912 checked912_959

theorem checked768_959 : ∀ i, 768 ≤ i → i < 959 → (fun i => checkPatternAt Target08.edges 9 (Target08.table.read 9 i)) i = true :=
  replay_split checked768_864 checked864_959

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Patterns90768
