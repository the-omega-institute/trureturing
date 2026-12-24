/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents18432
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents18432.checked18432_20480
   digest: Check incidents18432 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents18432

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked18432_18496 : ∀ i, 18432 ≤ i → i < 18496 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18432) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked18496_18560 : ∀ i, 18496 ≤ i → i < 18560 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18496) (count := 64) rfl

private theorem checked18432_18560 : ∀ i, 18432 ≤ i → i < 18560 → checkIncident grouped i = true :=
  replay_split checked18432_18496 checked18496_18560

set_option maxHeartbeats 600000 in
private theorem checked18560_18624 : ∀ i, 18560 ≤ i → i < 18624 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18560) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked18624_18688 : ∀ i, 18624 ≤ i → i < 18688 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18624) (count := 64) rfl

private theorem checked18560_18688 : ∀ i, 18560 ≤ i → i < 18688 → checkIncident grouped i = true :=
  replay_split checked18560_18624 checked18624_18688

private theorem checked18432_18688 : ∀ i, 18432 ≤ i → i < 18688 → checkIncident grouped i = true :=
  replay_split checked18432_18560 checked18560_18688

set_option maxHeartbeats 600000 in
private theorem checked18688_18752 : ∀ i, 18688 ≤ i → i < 18752 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18688) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked18752_18816 : ∀ i, 18752 ≤ i → i < 18816 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18752) (count := 64) rfl

private theorem checked18688_18816 : ∀ i, 18688 ≤ i → i < 18816 → checkIncident grouped i = true :=
  replay_split checked18688_18752 checked18752_18816

set_option maxHeartbeats 600000 in
private theorem checked18816_18880 : ∀ i, 18816 ≤ i → i < 18880 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18816) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked18880_18944 : ∀ i, 18880 ≤ i → i < 18944 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18880) (count := 64) rfl

private theorem checked18816_18944 : ∀ i, 18816 ≤ i → i < 18944 → checkIncident grouped i = true :=
  replay_split checked18816_18880 checked18880_18944

private theorem checked18688_18944 : ∀ i, 18688 ≤ i → i < 18944 → checkIncident grouped i = true :=
  replay_split checked18688_18816 checked18816_18944

private theorem checked18432_18944 : ∀ i, 18432 ≤ i → i < 18944 → checkIncident grouped i = true :=
  replay_split checked18432_18688 checked18688_18944

set_option maxHeartbeats 600000 in
private theorem checked18944_19008 : ∀ i, 18944 ≤ i → i < 19008 → checkIncident grouped i = true :=
  checkBlock_sound (start := 18944) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked19008_19072 : ∀ i, 19008 ≤ i → i < 19072 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19008) (count := 64) rfl

private theorem checked18944_19072 : ∀ i, 18944 ≤ i → i < 19072 → checkIncident grouped i = true :=
  replay_split checked18944_19008 checked19008_19072

set_option maxHeartbeats 600000 in
private theorem checked19072_19136 : ∀ i, 19072 ≤ i → i < 19136 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19072) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked19136_19200 : ∀ i, 19136 ≤ i → i < 19200 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19136) (count := 64) rfl

private theorem checked19072_19200 : ∀ i, 19072 ≤ i → i < 19200 → checkIncident grouped i = true :=
  replay_split checked19072_19136 checked19136_19200

private theorem checked18944_19200 : ∀ i, 18944 ≤ i → i < 19200 → checkIncident grouped i = true :=
  replay_split checked18944_19072 checked19072_19200

set_option maxHeartbeats 600000 in
private theorem checked19200_19264 : ∀ i, 19200 ≤ i → i < 19264 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19200) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked19264_19328 : ∀ i, 19264 ≤ i → i < 19328 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19264) (count := 64) rfl

private theorem checked19200_19328 : ∀ i, 19200 ≤ i → i < 19328 → checkIncident grouped i = true :=
  replay_split checked19200_19264 checked19264_19328

set_option maxHeartbeats 600000 in
private theorem checked19328_19392 : ∀ i, 19328 ≤ i → i < 19392 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19328) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked19392_19456 : ∀ i, 19392 ≤ i → i < 19456 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19392) (count := 64) rfl

private theorem checked19328_19456 : ∀ i, 19328 ≤ i → i < 19456 → checkIncident grouped i = true :=
  replay_split checked19328_19392 checked19392_19456

private theorem checked19200_19456 : ∀ i, 19200 ≤ i → i < 19456 → checkIncident grouped i = true :=
  replay_split checked19200_19328 checked19328_19456

private theorem checked18944_19456 : ∀ i, 18944 ≤ i → i < 19456 → checkIncident grouped i = true :=
  replay_split checked18944_19200 checked19200_19456

private theorem checked18432_19456 : ∀ i, 18432 ≤ i → i < 19456 → checkIncident grouped i = true :=
  replay_split checked18432_18944 checked18944_19456

set_option maxHeartbeats 600000 in
private theorem checked19456_19520 : ∀ i, 19456 ≤ i → i < 19520 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19456) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked19520_19584 : ∀ i, 19520 ≤ i → i < 19584 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19520) (count := 64) rfl

private theorem checked19456_19584 : ∀ i, 19456 ≤ i → i < 19584 → checkIncident grouped i = true :=
  replay_split checked19456_19520 checked19520_19584

set_option maxHeartbeats 600000 in
private theorem checked19584_19648 : ∀ i, 19584 ≤ i → i < 19648 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19584) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked19648_19712 : ∀ i, 19648 ≤ i → i < 19712 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19648) (count := 64) rfl

private theorem checked19584_19712 : ∀ i, 19584 ≤ i → i < 19712 → checkIncident grouped i = true :=
  replay_split checked19584_19648 checked19648_19712

private theorem checked19456_19712 : ∀ i, 19456 ≤ i → i < 19712 → checkIncident grouped i = true :=
  replay_split checked19456_19584 checked19584_19712

set_option maxHeartbeats 600000 in
private theorem checked19712_19776 : ∀ i, 19712 ≤ i → i < 19776 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19712) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked19776_19840 : ∀ i, 19776 ≤ i → i < 19840 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19776) (count := 64) rfl

private theorem checked19712_19840 : ∀ i, 19712 ≤ i → i < 19840 → checkIncident grouped i = true :=
  replay_split checked19712_19776 checked19776_19840

set_option maxHeartbeats 600000 in
private theorem checked19840_19904 : ∀ i, 19840 ≤ i → i < 19904 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19840) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked19904_19968 : ∀ i, 19904 ≤ i → i < 19968 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19904) (count := 64) rfl

private theorem checked19840_19968 : ∀ i, 19840 ≤ i → i < 19968 → checkIncident grouped i = true :=
  replay_split checked19840_19904 checked19904_19968

private theorem checked19712_19968 : ∀ i, 19712 ≤ i → i < 19968 → checkIncident grouped i = true :=
  replay_split checked19712_19840 checked19840_19968

private theorem checked19456_19968 : ∀ i, 19456 ≤ i → i < 19968 → checkIncident grouped i = true :=
  replay_split checked19456_19712 checked19712_19968

set_option maxHeartbeats 600000 in
private theorem checked19968_20032 : ∀ i, 19968 ≤ i → i < 20032 → checkIncident grouped i = true :=
  checkBlock_sound (start := 19968) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked20032_20096 : ∀ i, 20032 ≤ i → i < 20096 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20032) (count := 64) rfl

private theorem checked19968_20096 : ∀ i, 19968 ≤ i → i < 20096 → checkIncident grouped i = true :=
  replay_split checked19968_20032 checked20032_20096

set_option maxHeartbeats 600000 in
private theorem checked20096_20160 : ∀ i, 20096 ≤ i → i < 20160 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20096) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked20160_20224 : ∀ i, 20160 ≤ i → i < 20224 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20160) (count := 64) rfl

private theorem checked20096_20224 : ∀ i, 20096 ≤ i → i < 20224 → checkIncident grouped i = true :=
  replay_split checked20096_20160 checked20160_20224

private theorem checked19968_20224 : ∀ i, 19968 ≤ i → i < 20224 → checkIncident grouped i = true :=
  replay_split checked19968_20096 checked20096_20224

set_option maxHeartbeats 600000 in
private theorem checked20224_20288 : ∀ i, 20224 ≤ i → i < 20288 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20224) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked20288_20352 : ∀ i, 20288 ≤ i → i < 20352 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20288) (count := 64) rfl

private theorem checked20224_20352 : ∀ i, 20224 ≤ i → i < 20352 → checkIncident grouped i = true :=
  replay_split checked20224_20288 checked20288_20352

set_option maxHeartbeats 600000 in
private theorem checked20352_20416 : ∀ i, 20352 ≤ i → i < 20416 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20352) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked20416_20480 : ∀ i, 20416 ≤ i → i < 20480 → checkIncident grouped i = true :=
  checkBlock_sound (start := 20416) (count := 64) rfl

private theorem checked20352_20480 : ∀ i, 20352 ≤ i → i < 20480 → checkIncident grouped i = true :=
  replay_split checked20352_20416 checked20416_20480

private theorem checked20224_20480 : ∀ i, 20224 ≤ i → i < 20480 → checkIncident grouped i = true :=
  replay_split checked20224_20352 checked20352_20480

private theorem checked19968_20480 : ∀ i, 19968 ≤ i → i < 20480 → checkIncident grouped i = true :=
  replay_split checked19968_20224 checked20224_20480

private theorem checked19456_20480 : ∀ i, 19456 ≤ i → i < 20480 → checkIncident grouped i = true :=
  replay_split checked19456_19968 checked19968_20480

theorem checked18432_20480 : ∀ i, 18432 ≤ i → i < 20480 → checkIncident grouped i = true :=
  replay_split checked18432_19456 checked19456_20480

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents18432
