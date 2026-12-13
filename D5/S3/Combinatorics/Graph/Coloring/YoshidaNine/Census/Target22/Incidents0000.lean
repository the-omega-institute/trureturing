/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target22/Incidents0000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target22/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target22/Incidents0000.checked0_512
   digest: Check incident-edge assignments for F?G]_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target22.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target22.Incidents0000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 400000 in
private theorem checked0_64 : ∀ i, 0 ≤ i → i < 64 → checkIncident grouped i = true :=
  checkBlock_sound (start := 0) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked64_128 : ∀ i, 64 ≤ i → i < 128 → checkIncident grouped i = true :=
  checkBlock_sound (start := 64) (count := 64) rfl

private theorem checked0_128 : ∀ i, 0 ≤ i → i < 128 → checkIncident grouped i = true :=
  replay_split checked0_64 checked64_128

set_option maxHeartbeats 400000 in
private theorem checked128_192 : ∀ i, 128 ≤ i → i < 192 → checkIncident grouped i = true :=
  checkBlock_sound (start := 128) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked192_256 : ∀ i, 192 ≤ i → i < 256 → checkIncident grouped i = true :=
  checkBlock_sound (start := 192) (count := 64) rfl

private theorem checked128_256 : ∀ i, 128 ≤ i → i < 256 → checkIncident grouped i = true :=
  replay_split checked128_192 checked192_256

private theorem checked0_256 : ∀ i, 0 ≤ i → i < 256 → checkIncident grouped i = true :=
  replay_split checked0_128 checked128_256

set_option maxHeartbeats 400000 in
private theorem checked256_320 : ∀ i, 256 ≤ i → i < 320 → checkIncident grouped i = true :=
  checkBlock_sound (start := 256) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked320_384 : ∀ i, 320 ≤ i → i < 384 → checkIncident grouped i = true :=
  checkBlock_sound (start := 320) (count := 64) rfl

private theorem checked256_384 : ∀ i, 256 ≤ i → i < 384 → checkIncident grouped i = true :=
  replay_split checked256_320 checked320_384

set_option maxHeartbeats 400000 in
private theorem checked384_448 : ∀ i, 384 ≤ i → i < 448 → checkIncident grouped i = true :=
  checkBlock_sound (start := 384) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked448_512 : ∀ i, 448 ≤ i → i < 512 → checkIncident grouped i = true :=
  checkBlock_sound (start := 448) (count := 64) rfl

private theorem checked384_512 : ∀ i, 384 ≤ i → i < 512 → checkIncident grouped i = true :=
  replay_split checked384_448 checked448_512

private theorem checked256_512 : ∀ i, 256 ≤ i → i < 512 → checkIncident grouped i = true :=
  replay_split checked256_384 checked384_512

theorem checked0_512 :
     ∀ i, 0 ≤ i → i < 512 → checkIncident grouped i = true :=
  replay_split checked0_256 checked256_512

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 221

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target22.Incidents0000
