/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns80768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns80768

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked768_776 : ∀ i, 768 ≤ i → i < 776 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 768) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked776_784 : ∀ i, 776 ≤ i → i < 784 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 776) (count := 8) rfl

private theorem checked768_784 : ∀ i, 768 ≤ i → i < 784 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked768_776 checked776_784

set_option maxHeartbeats 1000000 in
private theorem checked784_792 : ∀ i, 784 ≤ i → i < 792 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 784) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked792_800 : ∀ i, 792 ≤ i → i < 800 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 792) (count := 8) rfl

private theorem checked784_800 : ∀ i, 784 ≤ i → i < 800 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked784_792 checked792_800

private theorem checked768_800 : ∀ i, 768 ≤ i → i < 800 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked768_784 checked784_800

set_option maxHeartbeats 1000000 in
private theorem checked800_808 : ∀ i, 800 ≤ i → i < 808 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 800) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked808_816 : ∀ i, 808 ≤ i → i < 816 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 808) (count := 8) rfl

private theorem checked800_816 : ∀ i, 800 ≤ i → i < 816 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked800_808 checked808_816

set_option maxHeartbeats 1000000 in
private theorem checked816_824 : ∀ i, 816 ≤ i → i < 824 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 816) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked824_832 : ∀ i, 824 ≤ i → i < 832 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 824) (count := 8) rfl

private theorem checked816_832 : ∀ i, 816 ≤ i → i < 832 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked816_824 checked824_832

private theorem checked800_832 : ∀ i, 800 ≤ i → i < 832 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked800_816 checked816_832

private theorem checked768_832 : ∀ i, 768 ≤ i → i < 832 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked768_800 checked800_832

set_option maxHeartbeats 1000000 in
private theorem checked832_840 : ∀ i, 832 ≤ i → i < 840 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 832) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked840_848 : ∀ i, 840 ≤ i → i < 848 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 840) (count := 8) rfl

private theorem checked832_848 : ∀ i, 832 ≤ i → i < 848 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked832_840 checked840_848

set_option maxHeartbeats 1000000 in
private theorem checked848_856 : ∀ i, 848 ≤ i → i < 856 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 848) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked856_864 : ∀ i, 856 ≤ i → i < 864 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 856) (count := 8) rfl

private theorem checked848_864 : ∀ i, 848 ≤ i → i < 864 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked848_856 checked856_864

private theorem checked832_864 : ∀ i, 832 ≤ i → i < 864 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked832_848 checked848_864

set_option maxHeartbeats 1000000 in
private theorem checked864_872 : ∀ i, 864 ≤ i → i < 872 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 864) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked872_880 : ∀ i, 872 ≤ i → i < 880 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 872) (count := 8) rfl

private theorem checked864_880 : ∀ i, 864 ≤ i → i < 880 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked864_872 checked872_880

set_option maxHeartbeats 1000000 in
private theorem checked880_888 : ∀ i, 880 ≤ i → i < 888 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 880) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked888_896 : ∀ i, 888 ≤ i → i < 896 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 888) (count := 8) rfl

private theorem checked880_896 : ∀ i, 880 ≤ i → i < 896 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked880_888 checked888_896

private theorem checked864_896 : ∀ i, 864 ≤ i → i < 896 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked864_880 checked880_896

private theorem checked832_896 : ∀ i, 832 ≤ i → i < 896 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked832_864 checked864_896

private theorem checked768_896 : ∀ i, 768 ≤ i → i < 896 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked768_832 checked832_896

set_option maxHeartbeats 1000000 in
private theorem checked896_904 : ∀ i, 896 ≤ i → i < 904 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 896) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked904_912 : ∀ i, 904 ≤ i → i < 912 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 904) (count := 8) rfl

private theorem checked896_912 : ∀ i, 896 ≤ i → i < 912 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked896_904 checked904_912

set_option maxHeartbeats 1000000 in
private theorem checked912_920 : ∀ i, 912 ≤ i → i < 920 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 912) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked920_928 : ∀ i, 920 ≤ i → i < 928 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 920) (count := 8) rfl

private theorem checked912_928 : ∀ i, 912 ≤ i → i < 928 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked912_920 checked920_928

private theorem checked896_928 : ∀ i, 896 ≤ i → i < 928 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked896_912 checked912_928

set_option maxHeartbeats 1000000 in
private theorem checked928_936 : ∀ i, 928 ≤ i → i < 936 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 928) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked936_944 : ∀ i, 936 ≤ i → i < 944 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 936) (count := 8) rfl

private theorem checked928_944 : ∀ i, 928 ≤ i → i < 944 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked928_936 checked936_944

set_option maxHeartbeats 1000000 in
private theorem checked944_952 : ∀ i, 944 ≤ i → i < 952 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 944) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked952_960 : ∀ i, 952 ≤ i → i < 960 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 952) (count := 8) rfl

private theorem checked944_960 : ∀ i, 944 ≤ i → i < 960 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked944_952 checked952_960

private theorem checked928_960 : ∀ i, 928 ≤ i → i < 960 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked928_944 checked944_960

private theorem checked896_960 : ∀ i, 896 ≤ i → i < 960 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked896_928 checked928_960

set_option maxHeartbeats 1000000 in
private theorem checked960_968 : ∀ i, 960 ≤ i → i < 968 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 960) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked968_976 : ∀ i, 968 ≤ i → i < 976 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 968) (count := 8) rfl

private theorem checked960_976 : ∀ i, 960 ≤ i → i < 976 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked960_968 checked968_976

set_option maxHeartbeats 1000000 in
private theorem checked976_984 : ∀ i, 976 ≤ i → i < 984 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 976) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked984_992 : ∀ i, 984 ≤ i → i < 992 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 984) (count := 8) rfl

private theorem checked976_992 : ∀ i, 976 ≤ i → i < 992 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked976_984 checked984_992

private theorem checked960_992 : ∀ i, 960 ≤ i → i < 992 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked960_976 checked976_992

set_option maxHeartbeats 1000000 in
private theorem checked992_1000 : ∀ i, 992 ≤ i → i < 1000 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 992) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1000_1008 : ∀ i, 1000 ≤ i → i < 1008 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1000) (count := 8) rfl

private theorem checked992_1008 : ∀ i, 992 ≤ i → i < 1008 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked992_1000 checked1000_1008

set_option maxHeartbeats 1000000 in
private theorem checked1008_1016 : ∀ i, 1008 ≤ i → i < 1016 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1008) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1016_1024 : ∀ i, 1016 ≤ i → i < 1024 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  checkBlock_sound (start := 1016) (count := 8) rfl

private theorem checked1008_1024 : ∀ i, 1008 ≤ i → i < 1024 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked1008_1016 checked1016_1024

private theorem checked992_1024 : ∀ i, 992 ≤ i → i < 1024 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked992_1008 checked1008_1024

private theorem checked960_1024 : ∀ i, 960 ≤ i → i < 1024 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked960_992 checked992_1024

private theorem checked896_1024 : ∀ i, 896 ≤ i → i < 1024 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked896_960 checked960_1024

theorem checked768_1024 : ∀ i, 768 ≤ i → i < 1024 → (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  replay_split checked768_896 checked896_1024

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns80768
