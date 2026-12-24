/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns93840
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns93840

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked3840_3848 : ∀ i, 3840 ≤ i → i < 3848 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3840) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3848_3856 : ∀ i, 3848 ≤ i → i < 3856 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3848) (count := 8) rfl

private theorem checked3840_3856 : ∀ i, 3840 ≤ i → i < 3856 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3840_3848 checked3848_3856

set_option maxHeartbeats 1000000 in
private theorem checked3856_3864 : ∀ i, 3856 ≤ i → i < 3864 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3856) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3864_3872 : ∀ i, 3864 ≤ i → i < 3872 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3864) (count := 8) rfl

private theorem checked3856_3872 : ∀ i, 3856 ≤ i → i < 3872 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3856_3864 checked3864_3872

private theorem checked3840_3872 : ∀ i, 3840 ≤ i → i < 3872 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3840_3856 checked3856_3872

set_option maxHeartbeats 1000000 in
private theorem checked3872_3880 : ∀ i, 3872 ≤ i → i < 3880 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3872) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3880_3888 : ∀ i, 3880 ≤ i → i < 3888 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3880) (count := 8) rfl

private theorem checked3872_3888 : ∀ i, 3872 ≤ i → i < 3888 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3872_3880 checked3880_3888

set_option maxHeartbeats 1000000 in
private theorem checked3888_3896 : ∀ i, 3888 ≤ i → i < 3896 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3888) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3896_3904 : ∀ i, 3896 ≤ i → i < 3904 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3896) (count := 8) rfl

private theorem checked3888_3904 : ∀ i, 3888 ≤ i → i < 3904 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3888_3896 checked3896_3904

private theorem checked3872_3904 : ∀ i, 3872 ≤ i → i < 3904 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3872_3888 checked3888_3904

private theorem checked3840_3904 : ∀ i, 3840 ≤ i → i < 3904 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3840_3872 checked3872_3904

set_option maxHeartbeats 1000000 in
private theorem checked3904_3912 : ∀ i, 3904 ≤ i → i < 3912 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3904) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3912_3920 : ∀ i, 3912 ≤ i → i < 3920 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3912) (count := 8) rfl

private theorem checked3904_3920 : ∀ i, 3904 ≤ i → i < 3920 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3904_3912 checked3912_3920

set_option maxHeartbeats 1000000 in
private theorem checked3920_3928 : ∀ i, 3920 ≤ i → i < 3928 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3920) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3928_3936 : ∀ i, 3928 ≤ i → i < 3936 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3928) (count := 8) rfl

private theorem checked3920_3936 : ∀ i, 3920 ≤ i → i < 3936 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3920_3928 checked3928_3936

private theorem checked3904_3936 : ∀ i, 3904 ≤ i → i < 3936 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3904_3920 checked3920_3936

set_option maxHeartbeats 1000000 in
private theorem checked3936_3944 : ∀ i, 3936 ≤ i → i < 3944 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3936) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3944_3952 : ∀ i, 3944 ≤ i → i < 3952 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3944) (count := 8) rfl

private theorem checked3936_3952 : ∀ i, 3936 ≤ i → i < 3952 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3936_3944 checked3944_3952

set_option maxHeartbeats 1000000 in
private theorem checked3952_3960 : ∀ i, 3952 ≤ i → i < 3960 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3952) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3960_3968 : ∀ i, 3960 ≤ i → i < 3968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3960) (count := 8) rfl

private theorem checked3952_3968 : ∀ i, 3952 ≤ i → i < 3968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3952_3960 checked3960_3968

private theorem checked3936_3968 : ∀ i, 3936 ≤ i → i < 3968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3936_3952 checked3952_3968

private theorem checked3904_3968 : ∀ i, 3904 ≤ i → i < 3968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3904_3936 checked3936_3968

private theorem checked3840_3968 : ∀ i, 3840 ≤ i → i < 3968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3840_3904 checked3904_3968

set_option maxHeartbeats 1000000 in
private theorem checked3968_3976 : ∀ i, 3968 ≤ i → i < 3976 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3968) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3976_3984 : ∀ i, 3976 ≤ i → i < 3984 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3976) (count := 8) rfl

private theorem checked3968_3984 : ∀ i, 3968 ≤ i → i < 3984 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3968_3976 checked3976_3984

set_option maxHeartbeats 1000000 in
private theorem checked3984_3992 : ∀ i, 3984 ≤ i → i < 3992 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3984) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3992_4000 : ∀ i, 3992 ≤ i → i < 4000 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3992) (count := 8) rfl

private theorem checked3984_4000 : ∀ i, 3984 ≤ i → i < 4000 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3984_3992 checked3992_4000

private theorem checked3968_4000 : ∀ i, 3968 ≤ i → i < 4000 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3968_3984 checked3984_4000

set_option maxHeartbeats 1000000 in
private theorem checked4000_4008 : ∀ i, 4000 ≤ i → i < 4008 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4000) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4008_4016 : ∀ i, 4008 ≤ i → i < 4016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4008) (count := 8) rfl

private theorem checked4000_4016 : ∀ i, 4000 ≤ i → i < 4016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4000_4008 checked4008_4016

set_option maxHeartbeats 1000000 in
private theorem checked4016_4024 : ∀ i, 4016 ≤ i → i < 4024 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4016) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4024_4032 : ∀ i, 4024 ≤ i → i < 4032 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4024) (count := 8) rfl

private theorem checked4016_4032 : ∀ i, 4016 ≤ i → i < 4032 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4016_4024 checked4024_4032

private theorem checked4000_4032 : ∀ i, 4000 ≤ i → i < 4032 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4000_4016 checked4016_4032

private theorem checked3968_4032 : ∀ i, 3968 ≤ i → i < 4032 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3968_4000 checked4000_4032

set_option maxHeartbeats 1000000 in
private theorem checked4032_4040 : ∀ i, 4032 ≤ i → i < 4040 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4032) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4040_4048 : ∀ i, 4040 ≤ i → i < 4048 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4040) (count := 8) rfl

private theorem checked4032_4048 : ∀ i, 4032 ≤ i → i < 4048 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4032_4040 checked4040_4048

set_option maxHeartbeats 1000000 in
private theorem checked4048_4056 : ∀ i, 4048 ≤ i → i < 4056 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4048) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4056_4064 : ∀ i, 4056 ≤ i → i < 4064 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4056) (count := 8) rfl

private theorem checked4048_4064 : ∀ i, 4048 ≤ i → i < 4064 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4048_4056 checked4056_4064

private theorem checked4032_4064 : ∀ i, 4032 ≤ i → i < 4064 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4032_4048 checked4048_4064

set_option maxHeartbeats 1000000 in
private theorem checked4064_4072 : ∀ i, 4064 ≤ i → i < 4072 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4064) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4072_4080 : ∀ i, 4072 ≤ i → i < 4080 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4072) (count := 8) rfl

private theorem checked4064_4080 : ∀ i, 4064 ≤ i → i < 4080 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4064_4072 checked4072_4080

set_option maxHeartbeats 1000000 in
private theorem checked4080_4088 : ∀ i, 4080 ≤ i → i < 4088 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4080) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4088_4096 : ∀ i, 4088 ≤ i → i < 4096 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4088) (count := 8) rfl

private theorem checked4080_4096 : ∀ i, 4080 ≤ i → i < 4096 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4080_4088 checked4088_4096

private theorem checked4064_4096 : ∀ i, 4064 ≤ i → i < 4096 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4064_4080 checked4080_4096

private theorem checked4032_4096 : ∀ i, 4032 ≤ i → i < 4096 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4032_4064 checked4064_4096

private theorem checked3968_4096 : ∀ i, 3968 ≤ i → i < 4096 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3968_4032 checked4032_4096

theorem checked3840_4096 : ∀ i, 3840 ≤ i → i < 4096 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3840_3968 checked3968_4096

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns93840
