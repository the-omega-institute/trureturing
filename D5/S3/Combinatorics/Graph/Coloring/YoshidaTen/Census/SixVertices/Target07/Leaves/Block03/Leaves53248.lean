/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves53248
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves53248.checked53248_55296
   digest: Check leaves53248 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves53248

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked53248_53312 : ∀ i, 53248 ≤ i → i < 53312 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53248) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked53312_53376 : ∀ i, 53312 ≤ i → i < 53376 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53312) (count := 64) rfl

private theorem checked53248_53376 : ∀ i, 53248 ≤ i → i < 53376 → checkLeaf grouped i = true :=
  replay_split checked53248_53312 checked53312_53376

set_option maxHeartbeats 600000 in
private theorem checked53376_53440 : ∀ i, 53376 ≤ i → i < 53440 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53376) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked53440_53504 : ∀ i, 53440 ≤ i → i < 53504 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53440) (count := 64) rfl

private theorem checked53376_53504 : ∀ i, 53376 ≤ i → i < 53504 → checkLeaf grouped i = true :=
  replay_split checked53376_53440 checked53440_53504

private theorem checked53248_53504 : ∀ i, 53248 ≤ i → i < 53504 → checkLeaf grouped i = true :=
  replay_split checked53248_53376 checked53376_53504

set_option maxHeartbeats 600000 in
private theorem checked53504_53568 : ∀ i, 53504 ≤ i → i < 53568 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53504) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked53568_53632 : ∀ i, 53568 ≤ i → i < 53632 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53568) (count := 64) rfl

private theorem checked53504_53632 : ∀ i, 53504 ≤ i → i < 53632 → checkLeaf grouped i = true :=
  replay_split checked53504_53568 checked53568_53632

set_option maxHeartbeats 600000 in
private theorem checked53632_53696 : ∀ i, 53632 ≤ i → i < 53696 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53632) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked53696_53760 : ∀ i, 53696 ≤ i → i < 53760 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53696) (count := 64) rfl

private theorem checked53632_53760 : ∀ i, 53632 ≤ i → i < 53760 → checkLeaf grouped i = true :=
  replay_split checked53632_53696 checked53696_53760

private theorem checked53504_53760 : ∀ i, 53504 ≤ i → i < 53760 → checkLeaf grouped i = true :=
  replay_split checked53504_53632 checked53632_53760

private theorem checked53248_53760 : ∀ i, 53248 ≤ i → i < 53760 → checkLeaf grouped i = true :=
  replay_split checked53248_53504 checked53504_53760

set_option maxHeartbeats 600000 in
private theorem checked53760_53824 : ∀ i, 53760 ≤ i → i < 53824 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53760) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked53824_53888 : ∀ i, 53824 ≤ i → i < 53888 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53824) (count := 64) rfl

private theorem checked53760_53888 : ∀ i, 53760 ≤ i → i < 53888 → checkLeaf grouped i = true :=
  replay_split checked53760_53824 checked53824_53888

set_option maxHeartbeats 600000 in
private theorem checked53888_53952 : ∀ i, 53888 ≤ i → i < 53952 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53888) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked53952_54016 : ∀ i, 53952 ≤ i → i < 54016 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53952) (count := 64) rfl

private theorem checked53888_54016 : ∀ i, 53888 ≤ i → i < 54016 → checkLeaf grouped i = true :=
  replay_split checked53888_53952 checked53952_54016

private theorem checked53760_54016 : ∀ i, 53760 ≤ i → i < 54016 → checkLeaf grouped i = true :=
  replay_split checked53760_53888 checked53888_54016

set_option maxHeartbeats 600000 in
private theorem checked54016_54080 : ∀ i, 54016 ≤ i → i < 54080 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54016) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked54080_54144 : ∀ i, 54080 ≤ i → i < 54144 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54080) (count := 64) rfl

private theorem checked54016_54144 : ∀ i, 54016 ≤ i → i < 54144 → checkLeaf grouped i = true :=
  replay_split checked54016_54080 checked54080_54144

set_option maxHeartbeats 600000 in
private theorem checked54144_54208 : ∀ i, 54144 ≤ i → i < 54208 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54144) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked54208_54272 : ∀ i, 54208 ≤ i → i < 54272 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54208) (count := 64) rfl

private theorem checked54144_54272 : ∀ i, 54144 ≤ i → i < 54272 → checkLeaf grouped i = true :=
  replay_split checked54144_54208 checked54208_54272

private theorem checked54016_54272 : ∀ i, 54016 ≤ i → i < 54272 → checkLeaf grouped i = true :=
  replay_split checked54016_54144 checked54144_54272

private theorem checked53760_54272 : ∀ i, 53760 ≤ i → i < 54272 → checkLeaf grouped i = true :=
  replay_split checked53760_54016 checked54016_54272

private theorem checked53248_54272 : ∀ i, 53248 ≤ i → i < 54272 → checkLeaf grouped i = true :=
  replay_split checked53248_53760 checked53760_54272

set_option maxHeartbeats 600000 in
private theorem checked54272_54336 : ∀ i, 54272 ≤ i → i < 54336 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54272) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked54336_54400 : ∀ i, 54336 ≤ i → i < 54400 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54336) (count := 64) rfl

private theorem checked54272_54400 : ∀ i, 54272 ≤ i → i < 54400 → checkLeaf grouped i = true :=
  replay_split checked54272_54336 checked54336_54400

set_option maxHeartbeats 600000 in
private theorem checked54400_54464 : ∀ i, 54400 ≤ i → i < 54464 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54400) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked54464_54528 : ∀ i, 54464 ≤ i → i < 54528 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54464) (count := 64) rfl

private theorem checked54400_54528 : ∀ i, 54400 ≤ i → i < 54528 → checkLeaf grouped i = true :=
  replay_split checked54400_54464 checked54464_54528

private theorem checked54272_54528 : ∀ i, 54272 ≤ i → i < 54528 → checkLeaf grouped i = true :=
  replay_split checked54272_54400 checked54400_54528

set_option maxHeartbeats 600000 in
private theorem checked54528_54592 : ∀ i, 54528 ≤ i → i < 54592 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54528) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked54592_54656 : ∀ i, 54592 ≤ i → i < 54656 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54592) (count := 64) rfl

private theorem checked54528_54656 : ∀ i, 54528 ≤ i → i < 54656 → checkLeaf grouped i = true :=
  replay_split checked54528_54592 checked54592_54656

set_option maxHeartbeats 600000 in
private theorem checked54656_54720 : ∀ i, 54656 ≤ i → i < 54720 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54656) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked54720_54784 : ∀ i, 54720 ≤ i → i < 54784 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54720) (count := 64) rfl

private theorem checked54656_54784 : ∀ i, 54656 ≤ i → i < 54784 → checkLeaf grouped i = true :=
  replay_split checked54656_54720 checked54720_54784

private theorem checked54528_54784 : ∀ i, 54528 ≤ i → i < 54784 → checkLeaf grouped i = true :=
  replay_split checked54528_54656 checked54656_54784

private theorem checked54272_54784 : ∀ i, 54272 ≤ i → i < 54784 → checkLeaf grouped i = true :=
  replay_split checked54272_54528 checked54528_54784

set_option maxHeartbeats 600000 in
private theorem checked54784_54848 : ∀ i, 54784 ≤ i → i < 54848 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54784) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked54848_54912 : ∀ i, 54848 ≤ i → i < 54912 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54848) (count := 64) rfl

private theorem checked54784_54912 : ∀ i, 54784 ≤ i → i < 54912 → checkLeaf grouped i = true :=
  replay_split checked54784_54848 checked54848_54912

set_option maxHeartbeats 600000 in
private theorem checked54912_54976 : ∀ i, 54912 ≤ i → i < 54976 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54912) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked54976_55040 : ∀ i, 54976 ≤ i → i < 55040 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 54976) (count := 64) rfl

private theorem checked54912_55040 : ∀ i, 54912 ≤ i → i < 55040 → checkLeaf grouped i = true :=
  replay_split checked54912_54976 checked54976_55040

private theorem checked54784_55040 : ∀ i, 54784 ≤ i → i < 55040 → checkLeaf grouped i = true :=
  replay_split checked54784_54912 checked54912_55040

set_option maxHeartbeats 600000 in
private theorem checked55040_55104 : ∀ i, 55040 ≤ i → i < 55104 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55040) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked55104_55168 : ∀ i, 55104 ≤ i → i < 55168 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55104) (count := 64) rfl

private theorem checked55040_55168 : ∀ i, 55040 ≤ i → i < 55168 → checkLeaf grouped i = true :=
  replay_split checked55040_55104 checked55104_55168

set_option maxHeartbeats 600000 in
private theorem checked55168_55232 : ∀ i, 55168 ≤ i → i < 55232 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55168) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked55232_55296 : ∀ i, 55232 ≤ i → i < 55296 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55232) (count := 64) rfl

private theorem checked55168_55296 : ∀ i, 55168 ≤ i → i < 55296 → checkLeaf grouped i = true :=
  replay_split checked55168_55232 checked55232_55296

private theorem checked55040_55296 : ∀ i, 55040 ≤ i → i < 55296 → checkLeaf grouped i = true :=
  replay_split checked55040_55168 checked55168_55296

private theorem checked54784_55296 : ∀ i, 54784 ≤ i → i < 55296 → checkLeaf grouped i = true :=
  replay_split checked54784_55040 checked55040_55296

private theorem checked54272_55296 : ∀ i, 54272 ≤ i → i < 55296 → checkLeaf grouped i = true :=
  replay_split checked54272_54784 checked54784_55296

theorem checked53248_55296 : ∀ i, 53248 ≤ i → i < 55296 → checkLeaf grouped i = true :=
  replay_split checked53248_54272 checked54272_55296

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves53248
