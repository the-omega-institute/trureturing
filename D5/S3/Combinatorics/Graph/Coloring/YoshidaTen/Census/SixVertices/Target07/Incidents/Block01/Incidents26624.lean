/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents26624
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents26624.checked26624_27136
   digest: Check incidents26624 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents26624

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked26624_26688 : ∀ i, 26624 ≤ i → i < 26688 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26624) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26688_26752 : ∀ i, 26688 ≤ i → i < 26752 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26688) (count := 64) rfl

private theorem checked26624_26752 : ∀ i, 26624 ≤ i → i < 26752 → checkIncident grouped i = true :=
  replay_split checked26624_26688 checked26688_26752

set_option maxHeartbeats 600000 in
private theorem checked26752_26816 : ∀ i, 26752 ≤ i → i < 26816 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26752) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26816_26880 : ∀ i, 26816 ≤ i → i < 26880 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26816) (count := 64) rfl

private theorem checked26752_26880 : ∀ i, 26752 ≤ i → i < 26880 → checkIncident grouped i = true :=
  replay_split checked26752_26816 checked26816_26880

private theorem checked26624_26880 : ∀ i, 26624 ≤ i → i < 26880 → checkIncident grouped i = true :=
  replay_split checked26624_26752 checked26752_26880

set_option maxHeartbeats 600000 in
private theorem checked26880_26944 : ∀ i, 26880 ≤ i → i < 26944 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26880) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26944_27008 : ∀ i, 26944 ≤ i → i < 27008 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26944) (count := 64) rfl

private theorem checked26880_27008 : ∀ i, 26880 ≤ i → i < 27008 → checkIncident grouped i = true :=
  replay_split checked26880_26944 checked26944_27008

set_option maxHeartbeats 600000 in
private theorem checked27008_27072 : ∀ i, 27008 ≤ i → i < 27072 → checkIncident grouped i = true :=
  checkBlock_sound (start := 27008) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked27072_27136 : ∀ i, 27072 ≤ i → i < 27136 → checkIncident grouped i = true :=
  checkBlock_sound (start := 27072) (count := 64) rfl

private theorem checked27008_27136 : ∀ i, 27008 ≤ i → i < 27136 → checkIncident grouped i = true :=
  replay_split checked27008_27072 checked27072_27136

private theorem checked26880_27136 : ∀ i, 26880 ≤ i → i < 27136 → checkIncident grouped i = true :=
  replay_split checked26880_27008 checked27008_27136

theorem checked26624_27136 : ∀ i, 26624 ≤ i → i < 27136 → checkIncident grouped i = true :=
  replay_split checked26624_26880 checked26880_27136

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents26624
