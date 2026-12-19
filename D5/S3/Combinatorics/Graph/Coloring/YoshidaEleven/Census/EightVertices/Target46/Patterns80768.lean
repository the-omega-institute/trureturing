/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target46/Patterns80768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target46/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target46/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for GG?OSK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target46.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target46.Patterns80768

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked768_776 : ∀ i, 768 ≤ i → i < 776 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 768) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked776_784 : ∀ i, 776 ≤ i → i < 784 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 776) (count := 8) rfl

private theorem checked768_784 : ∀ i, 768 ≤ i → i < 784 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked768_776 checked776_784

set_option maxHeartbeats 1000000 in
private theorem checked784_792 : ∀ i, 784 ≤ i → i < 792 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 784) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked792_800 : ∀ i, 792 ≤ i → i < 800 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 792) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked800_808 : ∀ i, 800 ≤ i → i < 808 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 800) (count := 8) rfl

private theorem checked792_808 : ∀ i, 792 ≤ i → i < 808 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked792_800 checked800_808

private theorem checked784_808 : ∀ i, 784 ≤ i → i < 808 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked784_792 checked792_808

private theorem checked768_808 : ∀ i, 768 ≤ i → i < 808 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked768_784 checked784_808

set_option maxHeartbeats 1000000 in
private theorem checked808_816 : ∀ i, 808 ≤ i → i < 816 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 808) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked816_824 : ∀ i, 816 ≤ i → i < 824 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 816) (count := 8) rfl

private theorem checked808_824 : ∀ i, 808 ≤ i → i < 824 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked808_816 checked816_824

set_option maxHeartbeats 1000000 in
private theorem checked824_832 : ∀ i, 824 ≤ i → i < 832 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 824) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked832_840 : ∀ i, 832 ≤ i → i < 840 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 832) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked840_848 : ∀ i, 840 ≤ i → i < 848 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 840) (count := 8) rfl

private theorem checked832_848 : ∀ i, 832 ≤ i → i < 848 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked832_840 checked840_848

private theorem checked824_848 : ∀ i, 824 ≤ i → i < 848 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked824_832 checked832_848

private theorem checked808_848 : ∀ i, 808 ≤ i → i < 848 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked808_824 checked824_848

private theorem checked768_848 : ∀ i, 768 ≤ i → i < 848 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked768_808 checked808_848

set_option maxHeartbeats 1000000 in
private theorem checked848_856 : ∀ i, 848 ≤ i → i < 856 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 848) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked856_864 : ∀ i, 856 ≤ i → i < 864 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 856) (count := 8) rfl

private theorem checked848_864 : ∀ i, 848 ≤ i → i < 864 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked848_856 checked856_864

set_option maxHeartbeats 1000000 in
private theorem checked864_872 : ∀ i, 864 ≤ i → i < 872 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 864) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked872_880 : ∀ i, 872 ≤ i → i < 880 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 872) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked880_888 : ∀ i, 880 ≤ i → i < 888 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 880) (count := 8) rfl

private theorem checked872_888 : ∀ i, 872 ≤ i → i < 888 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked872_880 checked880_888

private theorem checked864_888 : ∀ i, 864 ≤ i → i < 888 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked864_872 checked872_888

private theorem checked848_888 : ∀ i, 848 ≤ i → i < 888 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked848_864 checked864_888

set_option maxHeartbeats 1000000 in
private theorem checked888_896 : ∀ i, 888 ≤ i → i < 896 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 888) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked896_904 : ∀ i, 896 ≤ i → i < 904 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 896) (count := 8) rfl

private theorem checked888_904 : ∀ i, 888 ≤ i → i < 904 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked888_896 checked896_904

set_option maxHeartbeats 1000000 in
private theorem checked904_912 : ∀ i, 904 ≤ i → i < 912 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 904) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked912_920 : ∀ i, 912 ≤ i → i < 920 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 912) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked920_928 : ∀ i, 920 ≤ i → i < 928 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  checkBlock_sound (start := 920) (count := 8) rfl

private theorem checked912_928 : ∀ i, 912 ≤ i → i < 928 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked912_920 checked920_928

private theorem checked904_928 : ∀ i, 904 ≤ i → i < 928 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked904_912 checked912_928

private theorem checked888_928 : ∀ i, 888 ≤ i → i < 928 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked888_904 checked904_928

private theorem checked848_928 : ∀ i, 848 ≤ i → i < 928 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked848_888 checked888_928

theorem checked768_928 : ∀ i, 768 ≤ i → i < 928 → (fun i => checkPatternAt Target46.edges 8 (Target46.table.read 8 i)) i = true :=
  replay_split checked768_848 checked848_928

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target46.Patterns80768
