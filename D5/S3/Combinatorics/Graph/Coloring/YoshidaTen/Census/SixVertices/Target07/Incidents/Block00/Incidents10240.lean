/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents10240
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents10240.checked10240_12288
   digest: Check incidents10240 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents10240

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked10240_10304 : ∀ i, 10240 ≤ i → i < 10304 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10240) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked10304_10368 : ∀ i, 10304 ≤ i → i < 10368 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10304) (count := 64) rfl

private theorem checked10240_10368 : ∀ i, 10240 ≤ i → i < 10368 → checkIncident grouped i = true :=
  replay_split checked10240_10304 checked10304_10368

set_option maxHeartbeats 600000 in
private theorem checked10368_10432 : ∀ i, 10368 ≤ i → i < 10432 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10368) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked10432_10496 : ∀ i, 10432 ≤ i → i < 10496 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10432) (count := 64) rfl

private theorem checked10368_10496 : ∀ i, 10368 ≤ i → i < 10496 → checkIncident grouped i = true :=
  replay_split checked10368_10432 checked10432_10496

private theorem checked10240_10496 : ∀ i, 10240 ≤ i → i < 10496 → checkIncident grouped i = true :=
  replay_split checked10240_10368 checked10368_10496

set_option maxHeartbeats 600000 in
private theorem checked10496_10560 : ∀ i, 10496 ≤ i → i < 10560 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10496) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked10560_10624 : ∀ i, 10560 ≤ i → i < 10624 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10560) (count := 64) rfl

private theorem checked10496_10624 : ∀ i, 10496 ≤ i → i < 10624 → checkIncident grouped i = true :=
  replay_split checked10496_10560 checked10560_10624

set_option maxHeartbeats 600000 in
private theorem checked10624_10688 : ∀ i, 10624 ≤ i → i < 10688 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10624) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked10688_10752 : ∀ i, 10688 ≤ i → i < 10752 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10688) (count := 64) rfl

private theorem checked10624_10752 : ∀ i, 10624 ≤ i → i < 10752 → checkIncident grouped i = true :=
  replay_split checked10624_10688 checked10688_10752

private theorem checked10496_10752 : ∀ i, 10496 ≤ i → i < 10752 → checkIncident grouped i = true :=
  replay_split checked10496_10624 checked10624_10752

private theorem checked10240_10752 : ∀ i, 10240 ≤ i → i < 10752 → checkIncident grouped i = true :=
  replay_split checked10240_10496 checked10496_10752

set_option maxHeartbeats 600000 in
private theorem checked10752_10816 : ∀ i, 10752 ≤ i → i < 10816 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10752) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked10816_10880 : ∀ i, 10816 ≤ i → i < 10880 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10816) (count := 64) rfl

private theorem checked10752_10880 : ∀ i, 10752 ≤ i → i < 10880 → checkIncident grouped i = true :=
  replay_split checked10752_10816 checked10816_10880

set_option maxHeartbeats 600000 in
private theorem checked10880_10944 : ∀ i, 10880 ≤ i → i < 10944 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10880) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked10944_11008 : ∀ i, 10944 ≤ i → i < 11008 → checkIncident grouped i = true :=
  checkBlock_sound (start := 10944) (count := 64) rfl

private theorem checked10880_11008 : ∀ i, 10880 ≤ i → i < 11008 → checkIncident grouped i = true :=
  replay_split checked10880_10944 checked10944_11008

private theorem checked10752_11008 : ∀ i, 10752 ≤ i → i < 11008 → checkIncident grouped i = true :=
  replay_split checked10752_10880 checked10880_11008

set_option maxHeartbeats 600000 in
private theorem checked11008_11072 : ∀ i, 11008 ≤ i → i < 11072 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11008) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked11072_11136 : ∀ i, 11072 ≤ i → i < 11136 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11072) (count := 64) rfl

private theorem checked11008_11136 : ∀ i, 11008 ≤ i → i < 11136 → checkIncident grouped i = true :=
  replay_split checked11008_11072 checked11072_11136

set_option maxHeartbeats 600000 in
private theorem checked11136_11200 : ∀ i, 11136 ≤ i → i < 11200 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11136) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked11200_11264 : ∀ i, 11200 ≤ i → i < 11264 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11200) (count := 64) rfl

private theorem checked11136_11264 : ∀ i, 11136 ≤ i → i < 11264 → checkIncident grouped i = true :=
  replay_split checked11136_11200 checked11200_11264

private theorem checked11008_11264 : ∀ i, 11008 ≤ i → i < 11264 → checkIncident grouped i = true :=
  replay_split checked11008_11136 checked11136_11264

private theorem checked10752_11264 : ∀ i, 10752 ≤ i → i < 11264 → checkIncident grouped i = true :=
  replay_split checked10752_11008 checked11008_11264

private theorem checked10240_11264 : ∀ i, 10240 ≤ i → i < 11264 → checkIncident grouped i = true :=
  replay_split checked10240_10752 checked10752_11264

set_option maxHeartbeats 600000 in
private theorem checked11264_11328 : ∀ i, 11264 ≤ i → i < 11328 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11264) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked11328_11392 : ∀ i, 11328 ≤ i → i < 11392 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11328) (count := 64) rfl

private theorem checked11264_11392 : ∀ i, 11264 ≤ i → i < 11392 → checkIncident grouped i = true :=
  replay_split checked11264_11328 checked11328_11392

set_option maxHeartbeats 600000 in
private theorem checked11392_11456 : ∀ i, 11392 ≤ i → i < 11456 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11392) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked11456_11520 : ∀ i, 11456 ≤ i → i < 11520 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11456) (count := 64) rfl

private theorem checked11392_11520 : ∀ i, 11392 ≤ i → i < 11520 → checkIncident grouped i = true :=
  replay_split checked11392_11456 checked11456_11520

private theorem checked11264_11520 : ∀ i, 11264 ≤ i → i < 11520 → checkIncident grouped i = true :=
  replay_split checked11264_11392 checked11392_11520

set_option maxHeartbeats 600000 in
private theorem checked11520_11584 : ∀ i, 11520 ≤ i → i < 11584 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11520) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked11584_11648 : ∀ i, 11584 ≤ i → i < 11648 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11584) (count := 64) rfl

private theorem checked11520_11648 : ∀ i, 11520 ≤ i → i < 11648 → checkIncident grouped i = true :=
  replay_split checked11520_11584 checked11584_11648

set_option maxHeartbeats 600000 in
private theorem checked11648_11712 : ∀ i, 11648 ≤ i → i < 11712 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11648) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked11712_11776 : ∀ i, 11712 ≤ i → i < 11776 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11712) (count := 64) rfl

private theorem checked11648_11776 : ∀ i, 11648 ≤ i → i < 11776 → checkIncident grouped i = true :=
  replay_split checked11648_11712 checked11712_11776

private theorem checked11520_11776 : ∀ i, 11520 ≤ i → i < 11776 → checkIncident grouped i = true :=
  replay_split checked11520_11648 checked11648_11776

private theorem checked11264_11776 : ∀ i, 11264 ≤ i → i < 11776 → checkIncident grouped i = true :=
  replay_split checked11264_11520 checked11520_11776

set_option maxHeartbeats 600000 in
private theorem checked11776_11840 : ∀ i, 11776 ≤ i → i < 11840 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11776) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked11840_11904 : ∀ i, 11840 ≤ i → i < 11904 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11840) (count := 64) rfl

private theorem checked11776_11904 : ∀ i, 11776 ≤ i → i < 11904 → checkIncident grouped i = true :=
  replay_split checked11776_11840 checked11840_11904

set_option maxHeartbeats 600000 in
private theorem checked11904_11968 : ∀ i, 11904 ≤ i → i < 11968 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11904) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked11968_12032 : ∀ i, 11968 ≤ i → i < 12032 → checkIncident grouped i = true :=
  checkBlock_sound (start := 11968) (count := 64) rfl

private theorem checked11904_12032 : ∀ i, 11904 ≤ i → i < 12032 → checkIncident grouped i = true :=
  replay_split checked11904_11968 checked11968_12032

private theorem checked11776_12032 : ∀ i, 11776 ≤ i → i < 12032 → checkIncident grouped i = true :=
  replay_split checked11776_11904 checked11904_12032

set_option maxHeartbeats 600000 in
private theorem checked12032_12096 : ∀ i, 12032 ≤ i → i < 12096 → checkIncident grouped i = true :=
  checkBlock_sound (start := 12032) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12096_12160 : ∀ i, 12096 ≤ i → i < 12160 → checkIncident grouped i = true :=
  checkBlock_sound (start := 12096) (count := 64) rfl

private theorem checked12032_12160 : ∀ i, 12032 ≤ i → i < 12160 → checkIncident grouped i = true :=
  replay_split checked12032_12096 checked12096_12160

set_option maxHeartbeats 600000 in
private theorem checked12160_12224 : ∀ i, 12160 ≤ i → i < 12224 → checkIncident grouped i = true :=
  checkBlock_sound (start := 12160) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12224_12288 : ∀ i, 12224 ≤ i → i < 12288 → checkIncident grouped i = true :=
  checkBlock_sound (start := 12224) (count := 64) rfl

private theorem checked12160_12288 : ∀ i, 12160 ≤ i → i < 12288 → checkIncident grouped i = true :=
  replay_split checked12160_12224 checked12224_12288

private theorem checked12032_12288 : ∀ i, 12032 ≤ i → i < 12288 → checkIncident grouped i = true :=
  replay_split checked12032_12160 checked12160_12288

private theorem checked11776_12288 : ∀ i, 11776 ≤ i → i < 12288 → checkIncident grouped i = true :=
  replay_split checked11776_12032 checked12032_12288

private theorem checked11264_12288 : ∀ i, 11264 ≤ i → i < 12288 → checkIncident grouped i = true :=
  replay_split checked11264_11776 checked11776_12288

theorem checked10240_12288 : ∀ i, 10240 ≤ i → i < 12288 → checkIncident grouped i = true :=
  replay_split checked10240_11264 checked11264_12288

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents10240
