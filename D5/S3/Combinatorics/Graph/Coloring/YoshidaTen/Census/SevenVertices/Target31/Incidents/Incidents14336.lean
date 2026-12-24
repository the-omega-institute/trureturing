/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Incidents/Incidents14336
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Incidents/Incidents14336.checked14336_15616
   digest: Check incidents14336 in the prefix replay for F??Ng. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Incidents14336

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked14336_14400 : ∀ i, 14336 ≤ i → i < 14400 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14336) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked14400_14464 : ∀ i, 14400 ≤ i → i < 14464 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14400) (count := 64) rfl

private theorem checked14336_14464 : ∀ i, 14336 ≤ i → i < 14464 → checkIncident grouped i = true :=
  replay_split checked14336_14400 checked14400_14464

set_option maxHeartbeats 600000 in
private theorem checked14464_14528 : ∀ i, 14464 ≤ i → i < 14528 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14464) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked14528_14592 : ∀ i, 14528 ≤ i → i < 14592 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14528) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked14592_14656 : ∀ i, 14592 ≤ i → i < 14656 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14592) (count := 64) rfl

private theorem checked14528_14656 : ∀ i, 14528 ≤ i → i < 14656 → checkIncident grouped i = true :=
  replay_split checked14528_14592 checked14592_14656

private theorem checked14464_14656 : ∀ i, 14464 ≤ i → i < 14656 → checkIncident grouped i = true :=
  replay_split checked14464_14528 checked14528_14656

private theorem checked14336_14656 : ∀ i, 14336 ≤ i → i < 14656 → checkIncident grouped i = true :=
  replay_split checked14336_14464 checked14464_14656

set_option maxHeartbeats 600000 in
private theorem checked14656_14720 : ∀ i, 14656 ≤ i → i < 14720 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14656) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked14720_14784 : ∀ i, 14720 ≤ i → i < 14784 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14720) (count := 64) rfl

private theorem checked14656_14784 : ∀ i, 14656 ≤ i → i < 14784 → checkIncident grouped i = true :=
  replay_split checked14656_14720 checked14720_14784

set_option maxHeartbeats 600000 in
private theorem checked14784_14848 : ∀ i, 14784 ≤ i → i < 14848 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14784) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked14848_14912 : ∀ i, 14848 ≤ i → i < 14912 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14848) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked14912_14976 : ∀ i, 14912 ≤ i → i < 14976 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14912) (count := 64) rfl

private theorem checked14848_14976 : ∀ i, 14848 ≤ i → i < 14976 → checkIncident grouped i = true :=
  replay_split checked14848_14912 checked14912_14976

private theorem checked14784_14976 : ∀ i, 14784 ≤ i → i < 14976 → checkIncident grouped i = true :=
  replay_split checked14784_14848 checked14848_14976

private theorem checked14656_14976 : ∀ i, 14656 ≤ i → i < 14976 → checkIncident grouped i = true :=
  replay_split checked14656_14784 checked14784_14976

private theorem checked14336_14976 : ∀ i, 14336 ≤ i → i < 14976 → checkIncident grouped i = true :=
  replay_split checked14336_14656 checked14656_14976

set_option maxHeartbeats 600000 in
private theorem checked14976_15040 : ∀ i, 14976 ≤ i → i < 15040 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14976) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15040_15104 : ∀ i, 15040 ≤ i → i < 15104 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15040) (count := 64) rfl

private theorem checked14976_15104 : ∀ i, 14976 ≤ i → i < 15104 → checkIncident grouped i = true :=
  replay_split checked14976_15040 checked15040_15104

set_option maxHeartbeats 600000 in
private theorem checked15104_15168 : ∀ i, 15104 ≤ i → i < 15168 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15104) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15168_15232 : ∀ i, 15168 ≤ i → i < 15232 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15168) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15232_15296 : ∀ i, 15232 ≤ i → i < 15296 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15232) (count := 64) rfl

private theorem checked15168_15296 : ∀ i, 15168 ≤ i → i < 15296 → checkIncident grouped i = true :=
  replay_split checked15168_15232 checked15232_15296

private theorem checked15104_15296 : ∀ i, 15104 ≤ i → i < 15296 → checkIncident grouped i = true :=
  replay_split checked15104_15168 checked15168_15296

private theorem checked14976_15296 : ∀ i, 14976 ≤ i → i < 15296 → checkIncident grouped i = true :=
  replay_split checked14976_15104 checked15104_15296

set_option maxHeartbeats 600000 in
private theorem checked15296_15360 : ∀ i, 15296 ≤ i → i < 15360 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15296) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15360_15424 : ∀ i, 15360 ≤ i → i < 15424 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15360) (count := 64) rfl

private theorem checked15296_15424 : ∀ i, 15296 ≤ i → i < 15424 → checkIncident grouped i = true :=
  replay_split checked15296_15360 checked15360_15424

set_option maxHeartbeats 600000 in
private theorem checked15424_15488 : ∀ i, 15424 ≤ i → i < 15488 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15424) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15488_15552 : ∀ i, 15488 ≤ i → i < 15552 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15488) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15552_15616 : ∀ i, 15552 ≤ i → i < 15616 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15552) (count := 64) rfl

private theorem checked15488_15616 : ∀ i, 15488 ≤ i → i < 15616 → checkIncident grouped i = true :=
  replay_split checked15488_15552 checked15552_15616

private theorem checked15424_15616 : ∀ i, 15424 ≤ i → i < 15616 → checkIncident grouped i = true :=
  replay_split checked15424_15488 checked15488_15616

private theorem checked15296_15616 : ∀ i, 15296 ≤ i → i < 15616 → checkIncident grouped i = true :=
  replay_split checked15296_15424 checked15424_15616

private theorem checked14976_15616 : ∀ i, 14976 ≤ i → i < 15616 → checkIncident grouped i = true :=
  replay_split checked14976_15296 checked15296_15616

theorem checked14336_15616 : ∀ i, 14336 ≤ i → i < 15616 → checkIncident grouped i = true :=
  replay_split checked14336_14976 checked14976_15616

set_option linter.style.longLine.maxLineLength 263

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Incidents14336
