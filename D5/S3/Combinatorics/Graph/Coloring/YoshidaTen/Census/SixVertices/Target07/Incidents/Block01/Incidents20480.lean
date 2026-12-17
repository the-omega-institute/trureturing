/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents20480
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents20480.checked20480_22528
   digest: Check incidents20480 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents20480

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked20480_20544 : ∀ i, 20480 ≤ i → i < 20544 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20480) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked20544_20608 : ∀ i, 20544 ≤ i → i < 20608 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20544) (count := 64) rfl

private theorem checked20480_20608 : ∀ i, 20480 ≤ i → i < 20608 → checkIncident grouped i = true :=
  replay_split checked20480_20544 checked20544_20608

set_option maxHeartbeats 600000 in
private theorem checked20608_20672 : ∀ i, 20608 ≤ i → i < 20672 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20608) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked20672_20736 : ∀ i, 20672 ≤ i → i < 20736 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20672) (count := 64) rfl

private theorem checked20608_20736 : ∀ i, 20608 ≤ i → i < 20736 → checkIncident grouped i = true :=
  replay_split checked20608_20672 checked20672_20736

private theorem checked20480_20736 : ∀ i, 20480 ≤ i → i < 20736 → checkIncident grouped i = true :=
  replay_split checked20480_20608 checked20608_20736

set_option maxHeartbeats 600000 in
private theorem checked20736_20800 : ∀ i, 20736 ≤ i → i < 20800 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20736) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked20800_20864 : ∀ i, 20800 ≤ i → i < 20864 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20800) (count := 64) rfl

private theorem checked20736_20864 : ∀ i, 20736 ≤ i → i < 20864 → checkIncident grouped i = true :=
  replay_split checked20736_20800 checked20800_20864

set_option maxHeartbeats 600000 in
private theorem checked20864_20928 : ∀ i, 20864 ≤ i → i < 20928 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20864) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked20928_20992 : ∀ i, 20928 ≤ i → i < 20992 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20928) (count := 64) rfl

private theorem checked20864_20992 : ∀ i, 20864 ≤ i → i < 20992 → checkIncident grouped i = true :=
  replay_split checked20864_20928 checked20928_20992

private theorem checked20736_20992 : ∀ i, 20736 ≤ i → i < 20992 → checkIncident grouped i = true :=
  replay_split checked20736_20864 checked20864_20992

private theorem checked20480_20992 : ∀ i, 20480 ≤ i → i < 20992 → checkIncident grouped i = true :=
  replay_split checked20480_20736 checked20736_20992

set_option maxHeartbeats 600000 in
private theorem checked20992_21056 : ∀ i, 20992 ≤ i → i < 21056 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20992) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked21056_21120 : ∀ i, 21056 ≤ i → i < 21120 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21056) (count := 64) rfl

private theorem checked20992_21120 : ∀ i, 20992 ≤ i → i < 21120 → checkIncident grouped i = true :=
  replay_split checked20992_21056 checked21056_21120

set_option maxHeartbeats 600000 in
private theorem checked21120_21184 : ∀ i, 21120 ≤ i → i < 21184 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21120) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked21184_21248 : ∀ i, 21184 ≤ i → i < 21248 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21184) (count := 64) rfl

private theorem checked21120_21248 : ∀ i, 21120 ≤ i → i < 21248 → checkIncident grouped i = true :=
  replay_split checked21120_21184 checked21184_21248

private theorem checked20992_21248 : ∀ i, 20992 ≤ i → i < 21248 → checkIncident grouped i = true :=
  replay_split checked20992_21120 checked21120_21248

set_option maxHeartbeats 600000 in
private theorem checked21248_21312 : ∀ i, 21248 ≤ i → i < 21312 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21248) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked21312_21376 : ∀ i, 21312 ≤ i → i < 21376 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21312) (count := 64) rfl

private theorem checked21248_21376 : ∀ i, 21248 ≤ i → i < 21376 → checkIncident grouped i = true :=
  replay_split checked21248_21312 checked21312_21376

set_option maxHeartbeats 600000 in
private theorem checked21376_21440 : ∀ i, 21376 ≤ i → i < 21440 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21376) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked21440_21504 : ∀ i, 21440 ≤ i → i < 21504 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21440) (count := 64) rfl

private theorem checked21376_21504 : ∀ i, 21376 ≤ i → i < 21504 → checkIncident grouped i = true :=
  replay_split checked21376_21440 checked21440_21504

private theorem checked21248_21504 : ∀ i, 21248 ≤ i → i < 21504 → checkIncident grouped i = true :=
  replay_split checked21248_21376 checked21376_21504

private theorem checked20992_21504 : ∀ i, 20992 ≤ i → i < 21504 → checkIncident grouped i = true :=
  replay_split checked20992_21248 checked21248_21504

private theorem checked20480_21504 : ∀ i, 20480 ≤ i → i < 21504 → checkIncident grouped i = true :=
  replay_split checked20480_20992 checked20992_21504

set_option maxHeartbeats 600000 in
private theorem checked21504_21568 : ∀ i, 21504 ≤ i → i < 21568 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21504) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked21568_21632 : ∀ i, 21568 ≤ i → i < 21632 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21568) (count := 64) rfl

private theorem checked21504_21632 : ∀ i, 21504 ≤ i → i < 21632 → checkIncident grouped i = true :=
  replay_split checked21504_21568 checked21568_21632

set_option maxHeartbeats 600000 in
private theorem checked21632_21696 : ∀ i, 21632 ≤ i → i < 21696 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21632) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked21696_21760 : ∀ i, 21696 ≤ i → i < 21760 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21696) (count := 64) rfl

private theorem checked21632_21760 : ∀ i, 21632 ≤ i → i < 21760 → checkIncident grouped i = true :=
  replay_split checked21632_21696 checked21696_21760

private theorem checked21504_21760 : ∀ i, 21504 ≤ i → i < 21760 → checkIncident grouped i = true :=
  replay_split checked21504_21632 checked21632_21760

set_option maxHeartbeats 600000 in
private theorem checked21760_21824 : ∀ i, 21760 ≤ i → i < 21824 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21760) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked21824_21888 : ∀ i, 21824 ≤ i → i < 21888 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21824) (count := 64) rfl

private theorem checked21760_21888 : ∀ i, 21760 ≤ i → i < 21888 → checkIncident grouped i = true :=
  replay_split checked21760_21824 checked21824_21888

set_option maxHeartbeats 600000 in
private theorem checked21888_21952 : ∀ i, 21888 ≤ i → i < 21952 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21888) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked21952_22016 : ∀ i, 21952 ≤ i → i < 22016 → checkIncident grouped i = true :=
  checkBlock_sound (start := 21952) (count := 64) rfl

private theorem checked21888_22016 : ∀ i, 21888 ≤ i → i < 22016 → checkIncident grouped i = true :=
  replay_split checked21888_21952 checked21952_22016

private theorem checked21760_22016 : ∀ i, 21760 ≤ i → i < 22016 → checkIncident grouped i = true :=
  replay_split checked21760_21888 checked21888_22016

private theorem checked21504_22016 : ∀ i, 21504 ≤ i → i < 22016 → checkIncident grouped i = true :=
  replay_split checked21504_21760 checked21760_22016

set_option maxHeartbeats 600000 in
private theorem checked22016_22080 : ∀ i, 22016 ≤ i → i < 22080 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22016) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked22080_22144 : ∀ i, 22080 ≤ i → i < 22144 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22080) (count := 64) rfl

private theorem checked22016_22144 : ∀ i, 22016 ≤ i → i < 22144 → checkIncident grouped i = true :=
  replay_split checked22016_22080 checked22080_22144

set_option maxHeartbeats 600000 in
private theorem checked22144_22208 : ∀ i, 22144 ≤ i → i < 22208 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22144) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked22208_22272 : ∀ i, 22208 ≤ i → i < 22272 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22208) (count := 64) rfl

private theorem checked22144_22272 : ∀ i, 22144 ≤ i → i < 22272 → checkIncident grouped i = true :=
  replay_split checked22144_22208 checked22208_22272

private theorem checked22016_22272 : ∀ i, 22016 ≤ i → i < 22272 → checkIncident grouped i = true :=
  replay_split checked22016_22144 checked22144_22272

set_option maxHeartbeats 600000 in
private theorem checked22272_22336 : ∀ i, 22272 ≤ i → i < 22336 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22272) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked22336_22400 : ∀ i, 22336 ≤ i → i < 22400 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22336) (count := 64) rfl

private theorem checked22272_22400 : ∀ i, 22272 ≤ i → i < 22400 → checkIncident grouped i = true :=
  replay_split checked22272_22336 checked22336_22400

set_option maxHeartbeats 600000 in
private theorem checked22400_22464 : ∀ i, 22400 ≤ i → i < 22464 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22400) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked22464_22528 : ∀ i, 22464 ≤ i → i < 22528 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22464) (count := 64) rfl

private theorem checked22400_22528 : ∀ i, 22400 ≤ i → i < 22528 → checkIncident grouped i = true :=
  replay_split checked22400_22464 checked22464_22528

private theorem checked22272_22528 : ∀ i, 22272 ≤ i → i < 22528 → checkIncident grouped i = true :=
  replay_split checked22272_22400 checked22400_22528

private theorem checked22016_22528 : ∀ i, 22016 ≤ i → i < 22528 → checkIncident grouped i = true :=
  replay_split checked22016_22272 checked22272_22528

private theorem checked21504_22528 : ∀ i, 21504 ≤ i → i < 22528 → checkIncident grouped i = true :=
  replay_split checked21504_22016 checked22016_22528

theorem checked20480_22528 : ∀ i, 20480 ≤ i → i < 22528 → checkIncident grouped i = true :=
  replay_split checked20480_21504 checked21504_22528

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents20480
