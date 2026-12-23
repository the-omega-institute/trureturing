/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Incidents/Incidents0000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Incidents/Incidents0000.checked0_256
   digest: Check incidents0000 in the prefix replay for E_Kw. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06.Incidents0000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked0_64 : ∀ i, 0 ≤ i → i < 64 → checkIncident grouped i = true :=
  checkBlock_sound (start := 0) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked64_128 : ∀ i, 64 ≤ i → i < 128 → checkIncident grouped i = true :=
  checkBlock_sound (start := 64) (count := 64) rfl

private theorem checked0_128 : ∀ i, 0 ≤ i → i < 128 → checkIncident grouped i = true :=
  replay_split checked0_64 checked64_128

set_option maxHeartbeats 600000 in
private theorem checked128_192 : ∀ i, 128 ≤ i → i < 192 → checkIncident grouped i = true :=
  checkBlock_sound (start := 128) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked192_256 : ∀ i, 192 ≤ i → i < 256 → checkIncident grouped i = true :=
  checkBlock_sound (start := 192) (count := 64) rfl

private theorem checked128_256 : ∀ i, 128 ≤ i → i < 256 → checkIncident grouped i = true :=
  replay_split checked128_192 checked192_256

theorem checked0_256 : ∀ i, 0 ≤ i → i < 256 → checkIncident grouped i = true :=
  replay_split checked0_128 checked128_256

set_option linter.style.longLine.maxLineLength 252

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06.Incidents0000
