/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0896
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0896.patterns0896_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns896_904 : ∀ i, 896 ≤ i → i < 904 → checkPattern8 i = true :=
  checkBlock_sound (start := 896) (count := 8) rfl

private theorem patterns904_912 : ∀ i, 904 ≤ i → i < 912 → checkPattern8 i = true :=
  checkBlock_sound (start := 904) (count := 8) rfl

private theorem patterns912_920 : ∀ i, 912 ≤ i → i < 920 → checkPattern8 i = true :=
  checkBlock_sound (start := 912) (count := 8) rfl

private theorem patterns920_928 : ∀ i, 920 ≤ i → i < 928 → checkPattern8 i = true :=
  checkBlock_sound (start := 920) (count := 8) rfl

private theorem patterns928_936 : ∀ i, 928 ≤ i → i < 936 → checkPattern8 i = true :=
  checkBlock_sound (start := 928) (count := 8) rfl

private theorem patterns936_944 : ∀ i, 936 ≤ i → i < 944 → checkPattern8 i = true :=
  checkBlock_sound (start := 936) (count := 8) rfl

private theorem patterns944_952 : ∀ i, 944 ≤ i → i < 952 → checkPattern8 i = true :=
  checkBlock_sound (start := 944) (count := 8) rfl

private theorem patterns952_960 : ∀ i, 952 ≤ i → i < 960 → checkPattern8 i = true :=
  checkBlock_sound (start := 952) (count := 8) rfl

private theorem patterns960_968 : ∀ i, 960 ≤ i → i < 968 → checkPattern8 i = true :=
  checkBlock_sound (start := 960) (count := 8) rfl

private theorem patterns968_976 : ∀ i, 968 ≤ i → i < 976 → checkPattern8 i = true :=
  checkBlock_sound (start := 968) (count := 8) rfl

private theorem patterns976_984 : ∀ i, 976 ≤ i → i < 984 → checkPattern8 i = true :=
  checkBlock_sound (start := 976) (count := 8) rfl

private theorem patterns984_992 : ∀ i, 984 ≤ i → i < 992 → checkPattern8 i = true :=
  checkBlock_sound (start := 984) (count := 8) rfl

private theorem patterns992_1000 : ∀ i, 992 ≤ i → i < 1000 → checkPattern8 i = true :=
  checkBlock_sound (start := 992) (count := 8) rfl

private theorem patterns1000_1008 : ∀ i, 1000 ≤ i → i < 1008 → checkPattern8 i = true :=
  checkBlock_sound (start := 1000) (count := 8) rfl

private theorem patterns1008_1016 : ∀ i, 1008 ≤ i → i < 1016 → checkPattern8 i = true :=
  checkBlock_sound (start := 1008) (count := 8) rfl

private theorem patterns1016_1024 : ∀ i, 1016 ≤ i → i < 1024 → checkPattern8 i = true :=
  checkBlock_sound (start := 1016) (count := 8) rfl

private theorem patterns896_912 : ∀ i, 896 ≤ i → i < 912 → checkPattern8 i = true :=
  replay_split patterns896_904 patterns904_912

private theorem patterns912_928 : ∀ i, 912 ≤ i → i < 928 → checkPattern8 i = true :=
  replay_split patterns912_920 patterns920_928

private theorem patterns928_944 : ∀ i, 928 ≤ i → i < 944 → checkPattern8 i = true :=
  replay_split patterns928_936 patterns936_944

private theorem patterns944_960 : ∀ i, 944 ≤ i → i < 960 → checkPattern8 i = true :=
  replay_split patterns944_952 patterns952_960

private theorem patterns960_976 : ∀ i, 960 ≤ i → i < 976 → checkPattern8 i = true :=
  replay_split patterns960_968 patterns968_976

private theorem patterns976_992 : ∀ i, 976 ≤ i → i < 992 → checkPattern8 i = true :=
  replay_split patterns976_984 patterns984_992

private theorem patterns992_1008 : ∀ i, 992 ≤ i → i < 1008 → checkPattern8 i = true :=
  replay_split patterns992_1000 patterns1000_1008

private theorem patterns1008_1024 : ∀ i, 1008 ≤ i → i < 1024 → checkPattern8 i = true :=
  replay_split patterns1008_1016 patterns1016_1024

private theorem patterns896_928 : ∀ i, 896 ≤ i → i < 928 → checkPattern8 i = true :=
  replay_split patterns896_912 patterns912_928

private theorem patterns928_960 : ∀ i, 928 ≤ i → i < 960 → checkPattern8 i = true :=
  replay_split patterns928_944 patterns944_960

private theorem patterns960_992 : ∀ i, 960 ≤ i → i < 992 → checkPattern8 i = true :=
  replay_split patterns960_976 patterns976_992

private theorem patterns992_1024 : ∀ i, 992 ≤ i → i < 1024 → checkPattern8 i = true :=
  replay_split patterns992_1008 patterns1008_1024

private theorem patterns896_960 : ∀ i, 896 ≤ i → i < 960 → checkPattern8 i = true :=
  replay_split patterns896_928 patterns928_960

private theorem patterns960_1024 : ∀ i, 960 ≤ i → i < 1024 → checkPattern8 i = true :=
  replay_split patterns960_992 patterns992_1024

private theorem patterns896_1024 : ∀ i, 896 ≤ i → i < 1024 → checkPattern8 i = true :=
  replay_split patterns896_960 patterns960_1024

theorem patterns0896_checked (i : Nat) (hl : 896 ≤ i) (hu : i < 1024) :
    checkPattern8 i = true :=
  patterns896_1024 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
