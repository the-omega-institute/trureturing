/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents4096
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents4096.checked4096_6144
   digest: Check incidents4096 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents4096

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked4096_4160 : ∀ i, 4096 ≤ i → i < 4160 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4096) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked4160_4224 : ∀ i, 4160 ≤ i → i < 4224 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4160) (count := 64) rfl

private theorem checked4096_4224 : ∀ i, 4096 ≤ i → i < 4224 → checkIncident grouped i = true :=
  replay_split checked4096_4160 checked4160_4224

set_option maxHeartbeats 600000 in
private theorem checked4224_4288 : ∀ i, 4224 ≤ i → i < 4288 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4224) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked4288_4352 : ∀ i, 4288 ≤ i → i < 4352 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4288) (count := 64) rfl

private theorem checked4224_4352 : ∀ i, 4224 ≤ i → i < 4352 → checkIncident grouped i = true :=
  replay_split checked4224_4288 checked4288_4352

private theorem checked4096_4352 : ∀ i, 4096 ≤ i → i < 4352 → checkIncident grouped i = true :=
  replay_split checked4096_4224 checked4224_4352

set_option maxHeartbeats 600000 in
private theorem checked4352_4416 : ∀ i, 4352 ≤ i → i < 4416 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4352) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked4416_4480 : ∀ i, 4416 ≤ i → i < 4480 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4416) (count := 64) rfl

private theorem checked4352_4480 : ∀ i, 4352 ≤ i → i < 4480 → checkIncident grouped i = true :=
  replay_split checked4352_4416 checked4416_4480

set_option maxHeartbeats 600000 in
private theorem checked4480_4544 : ∀ i, 4480 ≤ i → i < 4544 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4480) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked4544_4608 : ∀ i, 4544 ≤ i → i < 4608 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4544) (count := 64) rfl

private theorem checked4480_4608 : ∀ i, 4480 ≤ i → i < 4608 → checkIncident grouped i = true :=
  replay_split checked4480_4544 checked4544_4608

private theorem checked4352_4608 : ∀ i, 4352 ≤ i → i < 4608 → checkIncident grouped i = true :=
  replay_split checked4352_4480 checked4480_4608

private theorem checked4096_4608 : ∀ i, 4096 ≤ i → i < 4608 → checkIncident grouped i = true :=
  replay_split checked4096_4352 checked4352_4608

set_option maxHeartbeats 600000 in
private theorem checked4608_4672 : ∀ i, 4608 ≤ i → i < 4672 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4608) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked4672_4736 : ∀ i, 4672 ≤ i → i < 4736 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4672) (count := 64) rfl

private theorem checked4608_4736 : ∀ i, 4608 ≤ i → i < 4736 → checkIncident grouped i = true :=
  replay_split checked4608_4672 checked4672_4736

set_option maxHeartbeats 600000 in
private theorem checked4736_4800 : ∀ i, 4736 ≤ i → i < 4800 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4736) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked4800_4864 : ∀ i, 4800 ≤ i → i < 4864 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4800) (count := 64) rfl

private theorem checked4736_4864 : ∀ i, 4736 ≤ i → i < 4864 → checkIncident grouped i = true :=
  replay_split checked4736_4800 checked4800_4864

private theorem checked4608_4864 : ∀ i, 4608 ≤ i → i < 4864 → checkIncident grouped i = true :=
  replay_split checked4608_4736 checked4736_4864

set_option maxHeartbeats 600000 in
private theorem checked4864_4928 : ∀ i, 4864 ≤ i → i < 4928 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4864) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked4928_4992 : ∀ i, 4928 ≤ i → i < 4992 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4928) (count := 64) rfl

private theorem checked4864_4992 : ∀ i, 4864 ≤ i → i < 4992 → checkIncident grouped i = true :=
  replay_split checked4864_4928 checked4928_4992

set_option maxHeartbeats 600000 in
private theorem checked4992_5056 : ∀ i, 4992 ≤ i → i < 5056 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4992) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked5056_5120 : ∀ i, 5056 ≤ i → i < 5120 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5056) (count := 64) rfl

private theorem checked4992_5120 : ∀ i, 4992 ≤ i → i < 5120 → checkIncident grouped i = true :=
  replay_split checked4992_5056 checked5056_5120

private theorem checked4864_5120 : ∀ i, 4864 ≤ i → i < 5120 → checkIncident grouped i = true :=
  replay_split checked4864_4992 checked4992_5120

private theorem checked4608_5120 : ∀ i, 4608 ≤ i → i < 5120 → checkIncident grouped i = true :=
  replay_split checked4608_4864 checked4864_5120

private theorem checked4096_5120 : ∀ i, 4096 ≤ i → i < 5120 → checkIncident grouped i = true :=
  replay_split checked4096_4608 checked4608_5120

set_option maxHeartbeats 600000 in
private theorem checked5120_5184 : ∀ i, 5120 ≤ i → i < 5184 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5120) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked5184_5248 : ∀ i, 5184 ≤ i → i < 5248 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5184) (count := 64) rfl

private theorem checked5120_5248 : ∀ i, 5120 ≤ i → i < 5248 → checkIncident grouped i = true :=
  replay_split checked5120_5184 checked5184_5248

set_option maxHeartbeats 600000 in
private theorem checked5248_5312 : ∀ i, 5248 ≤ i → i < 5312 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5248) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked5312_5376 : ∀ i, 5312 ≤ i → i < 5376 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5312) (count := 64) rfl

private theorem checked5248_5376 : ∀ i, 5248 ≤ i → i < 5376 → checkIncident grouped i = true :=
  replay_split checked5248_5312 checked5312_5376

private theorem checked5120_5376 : ∀ i, 5120 ≤ i → i < 5376 → checkIncident grouped i = true :=
  replay_split checked5120_5248 checked5248_5376

set_option maxHeartbeats 600000 in
private theorem checked5376_5440 : ∀ i, 5376 ≤ i → i < 5440 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5376) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked5440_5504 : ∀ i, 5440 ≤ i → i < 5504 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5440) (count := 64) rfl

private theorem checked5376_5504 : ∀ i, 5376 ≤ i → i < 5504 → checkIncident grouped i = true :=
  replay_split checked5376_5440 checked5440_5504

set_option maxHeartbeats 600000 in
private theorem checked5504_5568 : ∀ i, 5504 ≤ i → i < 5568 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5504) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked5568_5632 : ∀ i, 5568 ≤ i → i < 5632 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5568) (count := 64) rfl

private theorem checked5504_5632 : ∀ i, 5504 ≤ i → i < 5632 → checkIncident grouped i = true :=
  replay_split checked5504_5568 checked5568_5632

private theorem checked5376_5632 : ∀ i, 5376 ≤ i → i < 5632 → checkIncident grouped i = true :=
  replay_split checked5376_5504 checked5504_5632

private theorem checked5120_5632 : ∀ i, 5120 ≤ i → i < 5632 → checkIncident grouped i = true :=
  replay_split checked5120_5376 checked5376_5632

set_option maxHeartbeats 600000 in
private theorem checked5632_5696 : ∀ i, 5632 ≤ i → i < 5696 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5632) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked5696_5760 : ∀ i, 5696 ≤ i → i < 5760 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5696) (count := 64) rfl

private theorem checked5632_5760 : ∀ i, 5632 ≤ i → i < 5760 → checkIncident grouped i = true :=
  replay_split checked5632_5696 checked5696_5760

set_option maxHeartbeats 600000 in
private theorem checked5760_5824 : ∀ i, 5760 ≤ i → i < 5824 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5760) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked5824_5888 : ∀ i, 5824 ≤ i → i < 5888 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5824) (count := 64) rfl

private theorem checked5760_5888 : ∀ i, 5760 ≤ i → i < 5888 → checkIncident grouped i = true :=
  replay_split checked5760_5824 checked5824_5888

private theorem checked5632_5888 : ∀ i, 5632 ≤ i → i < 5888 → checkIncident grouped i = true :=
  replay_split checked5632_5760 checked5760_5888

set_option maxHeartbeats 600000 in
private theorem checked5888_5952 : ∀ i, 5888 ≤ i → i < 5952 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5888) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked5952_6016 : ∀ i, 5952 ≤ i → i < 6016 → checkIncident grouped i = true :=
  checkBlock_sound (start := 5952) (count := 64) rfl

private theorem checked5888_6016 : ∀ i, 5888 ≤ i → i < 6016 → checkIncident grouped i = true :=
  replay_split checked5888_5952 checked5952_6016

set_option maxHeartbeats 600000 in
private theorem checked6016_6080 : ∀ i, 6016 ≤ i → i < 6080 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6016) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked6080_6144 : ∀ i, 6080 ≤ i → i < 6144 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6080) (count := 64) rfl

private theorem checked6016_6144 : ∀ i, 6016 ≤ i → i < 6144 → checkIncident grouped i = true :=
  replay_split checked6016_6080 checked6080_6144

private theorem checked5888_6144 : ∀ i, 5888 ≤ i → i < 6144 → checkIncident grouped i = true :=
  replay_split checked5888_6016 checked6016_6144

private theorem checked5632_6144 : ∀ i, 5632 ≤ i → i < 6144 → checkIncident grouped i = true :=
  replay_split checked5632_5888 checked5888_6144

private theorem checked5120_6144 : ∀ i, 5120 ≤ i → i < 6144 → checkIncident grouped i = true :=
  replay_split checked5120_5632 checked5632_6144

theorem checked4096_6144 : ∀ i, 4096 ≤ i → i < 6144 → checkIncident grouped i = true :=
  replay_split checked4096_5120 checked5120_6144

set_option linter.style.longLine.maxLineLength 256

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents4096
