/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Incidents/Incidents2048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Incidents/Incidents2048.checked2048_2304
   digest: Check incidents2048 in the prefix replay for G??GfC. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Incidents2048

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

theorem checked2048_2304 : ∀ i, 2048 ≤ i → i < 2304 → checkIncident grouped i = true :=
  replay_split checked2048_2176 checked2176_2304

set_option linter.style.longLine.maxLineLength 260

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Incidents2048
