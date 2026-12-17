/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents2048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents2048.checked2048_4096
   digest: Check incidents2048 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents2048

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked2048_2112 : ∀ i, 2048 ≤ i → i < 2112 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2048) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked2112_2176 : ∀ i, 2112 ≤ i → i < 2176 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2112) (count := 64) rfl

private theorem checked2048_2176 : ∀ i, 2048 ≤ i → i < 2176 → checkIncident grouped i = true :=
  replay_split checked2048_2112 checked2112_2176

set_option maxHeartbeats 600000 in
private theorem checked2176_2240 : ∀ i, 2176 ≤ i → i < 2240 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2176) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked2240_2304 : ∀ i, 2240 ≤ i → i < 2304 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2240) (count := 64) rfl

private theorem checked2176_2304 : ∀ i, 2176 ≤ i → i < 2304 → checkIncident grouped i = true :=
  replay_split checked2176_2240 checked2240_2304

private theorem checked2048_2304 : ∀ i, 2048 ≤ i → i < 2304 → checkIncident grouped i = true :=
  replay_split checked2048_2176 checked2176_2304

set_option maxHeartbeats 600000 in
private theorem checked2304_2368 : ∀ i, 2304 ≤ i → i < 2368 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2304) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked2368_2432 : ∀ i, 2368 ≤ i → i < 2432 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2368) (count := 64) rfl

private theorem checked2304_2432 : ∀ i, 2304 ≤ i → i < 2432 → checkIncident grouped i = true :=
  replay_split checked2304_2368 checked2368_2432

set_option maxHeartbeats 600000 in
private theorem checked2432_2496 : ∀ i, 2432 ≤ i → i < 2496 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2432) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked2496_2560 : ∀ i, 2496 ≤ i → i < 2560 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2496) (count := 64) rfl

private theorem checked2432_2560 : ∀ i, 2432 ≤ i → i < 2560 → checkIncident grouped i = true :=
  replay_split checked2432_2496 checked2496_2560

private theorem checked2304_2560 : ∀ i, 2304 ≤ i → i < 2560 → checkIncident grouped i = true :=
  replay_split checked2304_2432 checked2432_2560

private theorem checked2048_2560 : ∀ i, 2048 ≤ i → i < 2560 → checkIncident grouped i = true :=
  replay_split checked2048_2304 checked2304_2560

set_option maxHeartbeats 600000 in
private theorem checked2560_2624 : ∀ i, 2560 ≤ i → i < 2624 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2560) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked2624_2688 : ∀ i, 2624 ≤ i → i < 2688 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2624) (count := 64) rfl

private theorem checked2560_2688 : ∀ i, 2560 ≤ i → i < 2688 → checkIncident grouped i = true :=
  replay_split checked2560_2624 checked2624_2688

set_option maxHeartbeats 600000 in
private theorem checked2688_2752 : ∀ i, 2688 ≤ i → i < 2752 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2688) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked2752_2816 : ∀ i, 2752 ≤ i → i < 2816 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2752) (count := 64) rfl

private theorem checked2688_2816 : ∀ i, 2688 ≤ i → i < 2816 → checkIncident grouped i = true :=
  replay_split checked2688_2752 checked2752_2816

private theorem checked2560_2816 : ∀ i, 2560 ≤ i → i < 2816 → checkIncident grouped i = true :=
  replay_split checked2560_2688 checked2688_2816

set_option maxHeartbeats 600000 in
private theorem checked2816_2880 : ∀ i, 2816 ≤ i → i < 2880 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2816) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked2880_2944 : ∀ i, 2880 ≤ i → i < 2944 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2880) (count := 64) rfl

private theorem checked2816_2944 : ∀ i, 2816 ≤ i → i < 2944 → checkIncident grouped i = true :=
  replay_split checked2816_2880 checked2880_2944

set_option maxHeartbeats 600000 in
private theorem checked2944_3008 : ∀ i, 2944 ≤ i → i < 3008 → checkIncident grouped i = true :=
  checkBlock_sound (start := 2944) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked3008_3072 : ∀ i, 3008 ≤ i → i < 3072 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3008) (count := 64) rfl

private theorem checked2944_3072 : ∀ i, 2944 ≤ i → i < 3072 → checkIncident grouped i = true :=
  replay_split checked2944_3008 checked3008_3072

private theorem checked2816_3072 : ∀ i, 2816 ≤ i → i < 3072 → checkIncident grouped i = true :=
  replay_split checked2816_2944 checked2944_3072

private theorem checked2560_3072 : ∀ i, 2560 ≤ i → i < 3072 → checkIncident grouped i = true :=
  replay_split checked2560_2816 checked2816_3072

private theorem checked2048_3072 : ∀ i, 2048 ≤ i → i < 3072 → checkIncident grouped i = true :=
  replay_split checked2048_2560 checked2560_3072

set_option maxHeartbeats 600000 in
private theorem checked3072_3136 : ∀ i, 3072 ≤ i → i < 3136 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3072) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked3136_3200 : ∀ i, 3136 ≤ i → i < 3200 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3136) (count := 64) rfl

private theorem checked3072_3200 : ∀ i, 3072 ≤ i → i < 3200 → checkIncident grouped i = true :=
  replay_split checked3072_3136 checked3136_3200

set_option maxHeartbeats 600000 in
private theorem checked3200_3264 : ∀ i, 3200 ≤ i → i < 3264 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3200) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked3264_3328 : ∀ i, 3264 ≤ i → i < 3328 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3264) (count := 64) rfl

private theorem checked3200_3328 : ∀ i, 3200 ≤ i → i < 3328 → checkIncident grouped i = true :=
  replay_split checked3200_3264 checked3264_3328

private theorem checked3072_3328 : ∀ i, 3072 ≤ i → i < 3328 → checkIncident grouped i = true :=
  replay_split checked3072_3200 checked3200_3328

set_option maxHeartbeats 600000 in
private theorem checked3328_3392 : ∀ i, 3328 ≤ i → i < 3392 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3328) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked3392_3456 : ∀ i, 3392 ≤ i → i < 3456 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3392) (count := 64) rfl

private theorem checked3328_3456 : ∀ i, 3328 ≤ i → i < 3456 → checkIncident grouped i = true :=
  replay_split checked3328_3392 checked3392_3456

set_option maxHeartbeats 600000 in
private theorem checked3456_3520 : ∀ i, 3456 ≤ i → i < 3520 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3456) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked3520_3584 : ∀ i, 3520 ≤ i → i < 3584 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3520) (count := 64) rfl

private theorem checked3456_3584 : ∀ i, 3456 ≤ i → i < 3584 → checkIncident grouped i = true :=
  replay_split checked3456_3520 checked3520_3584

private theorem checked3328_3584 : ∀ i, 3328 ≤ i → i < 3584 → checkIncident grouped i = true :=
  replay_split checked3328_3456 checked3456_3584

private theorem checked3072_3584 : ∀ i, 3072 ≤ i → i < 3584 → checkIncident grouped i = true :=
  replay_split checked3072_3328 checked3328_3584

set_option maxHeartbeats 600000 in
private theorem checked3584_3648 : ∀ i, 3584 ≤ i → i < 3648 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3584) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked3648_3712 : ∀ i, 3648 ≤ i → i < 3712 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3648) (count := 64) rfl

private theorem checked3584_3712 : ∀ i, 3584 ≤ i → i < 3712 → checkIncident grouped i = true :=
  replay_split checked3584_3648 checked3648_3712

set_option maxHeartbeats 600000 in
private theorem checked3712_3776 : ∀ i, 3712 ≤ i → i < 3776 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3712) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked3776_3840 : ∀ i, 3776 ≤ i → i < 3840 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3776) (count := 64) rfl

private theorem checked3712_3840 : ∀ i, 3712 ≤ i → i < 3840 → checkIncident grouped i = true :=
  replay_split checked3712_3776 checked3776_3840

private theorem checked3584_3840 : ∀ i, 3584 ≤ i → i < 3840 → checkIncident grouped i = true :=
  replay_split checked3584_3712 checked3712_3840

set_option maxHeartbeats 600000 in
private theorem checked3840_3904 : ∀ i, 3840 ≤ i → i < 3904 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3840) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked3904_3968 : ∀ i, 3904 ≤ i → i < 3968 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3904) (count := 64) rfl

private theorem checked3840_3968 : ∀ i, 3840 ≤ i → i < 3968 → checkIncident grouped i = true :=
  replay_split checked3840_3904 checked3904_3968

set_option maxHeartbeats 600000 in
private theorem checked3968_4032 : ∀ i, 3968 ≤ i → i < 4032 → checkIncident grouped i = true :=
  checkBlock_sound (start := 3968) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked4032_4096 : ∀ i, 4032 ≤ i → i < 4096 → checkIncident grouped i = true :=
  checkBlock_sound (start := 4032) (count := 64) rfl

private theorem checked3968_4096 : ∀ i, 3968 ≤ i → i < 4096 → checkIncident grouped i = true :=
  replay_split checked3968_4032 checked4032_4096

private theorem checked3840_4096 : ∀ i, 3840 ≤ i → i < 4096 → checkIncident grouped i = true :=
  replay_split checked3840_3968 checked3968_4096

private theorem checked3584_4096 : ∀ i, 3584 ≤ i → i < 4096 → checkIncident grouped i = true :=
  replay_split checked3584_3840 checked3840_4096

private theorem checked3072_4096 : ∀ i, 3072 ≤ i → i < 4096 → checkIncident grouped i = true :=
  replay_split checked3072_3584 checked3584_4096

theorem checked2048_4096 : ∀ i, 2048 ≤ i → i < 4096 → checkIncident grouped i = true :=
  replay_split checked2048_3072 checked3072_4096

set_option linter.style.longLine.maxLineLength 256

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents2048
