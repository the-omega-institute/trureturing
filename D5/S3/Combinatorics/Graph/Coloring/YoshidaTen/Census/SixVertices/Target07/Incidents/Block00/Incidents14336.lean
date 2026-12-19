/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents14336
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents14336.checked14336_16384
   digest: Check incidents14336 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents14336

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

private theorem checked14464_14592 : ∀ i, 14464 ≤ i → i < 14592 → checkIncident grouped i = true :=
  replay_split checked14464_14528 checked14528_14592

private theorem checked14336_14592 : ∀ i, 14336 ≤ i → i < 14592 → checkIncident grouped i = true :=
  replay_split checked14336_14464 checked14464_14592

set_option maxHeartbeats 600000 in
private theorem checked14592_14656 : ∀ i, 14592 ≤ i → i < 14656 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14592) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked14656_14720 : ∀ i, 14656 ≤ i → i < 14720 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14656) (count := 64) rfl

private theorem checked14592_14720 : ∀ i, 14592 ≤ i → i < 14720 → checkIncident grouped i = true :=
  replay_split checked14592_14656 checked14656_14720

set_option maxHeartbeats 600000 in
private theorem checked14720_14784 : ∀ i, 14720 ≤ i → i < 14784 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14720) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked14784_14848 : ∀ i, 14784 ≤ i → i < 14848 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14784) (count := 64) rfl

private theorem checked14720_14848 : ∀ i, 14720 ≤ i → i < 14848 → checkIncident grouped i = true :=
  replay_split checked14720_14784 checked14784_14848

private theorem checked14592_14848 : ∀ i, 14592 ≤ i → i < 14848 → checkIncident grouped i = true :=
  replay_split checked14592_14720 checked14720_14848

private theorem checked14336_14848 : ∀ i, 14336 ≤ i → i < 14848 → checkIncident grouped i = true :=
  replay_split checked14336_14592 checked14592_14848

set_option maxHeartbeats 600000 in
private theorem checked14848_14912 : ∀ i, 14848 ≤ i → i < 14912 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14848) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked14912_14976 : ∀ i, 14912 ≤ i → i < 14976 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14912) (count := 64) rfl

private theorem checked14848_14976 : ∀ i, 14848 ≤ i → i < 14976 → checkIncident grouped i = true :=
  replay_split checked14848_14912 checked14912_14976

set_option maxHeartbeats 600000 in
private theorem checked14976_15040 : ∀ i, 14976 ≤ i → i < 15040 → checkIncident grouped i = true :=
  checkBlock_sound (start := 14976) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15040_15104 : ∀ i, 15040 ≤ i → i < 15104 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15040) (count := 64) rfl

private theorem checked14976_15104 : ∀ i, 14976 ≤ i → i < 15104 → checkIncident grouped i = true :=
  replay_split checked14976_15040 checked15040_15104

private theorem checked14848_15104 : ∀ i, 14848 ≤ i → i < 15104 → checkIncident grouped i = true :=
  replay_split checked14848_14976 checked14976_15104

set_option maxHeartbeats 600000 in
private theorem checked15104_15168 : ∀ i, 15104 ≤ i → i < 15168 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15104) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15168_15232 : ∀ i, 15168 ≤ i → i < 15232 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15168) (count := 64) rfl

private theorem checked15104_15232 : ∀ i, 15104 ≤ i → i < 15232 → checkIncident grouped i = true :=
  replay_split checked15104_15168 checked15168_15232

set_option maxHeartbeats 600000 in
private theorem checked15232_15296 : ∀ i, 15232 ≤ i → i < 15296 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15232) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15296_15360 : ∀ i, 15296 ≤ i → i < 15360 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15296) (count := 64) rfl

private theorem checked15232_15360 : ∀ i, 15232 ≤ i → i < 15360 → checkIncident grouped i = true :=
  replay_split checked15232_15296 checked15296_15360

private theorem checked15104_15360 : ∀ i, 15104 ≤ i → i < 15360 → checkIncident grouped i = true :=
  replay_split checked15104_15232 checked15232_15360

private theorem checked14848_15360 : ∀ i, 14848 ≤ i → i < 15360 → checkIncident grouped i = true :=
  replay_split checked14848_15104 checked15104_15360

private theorem checked14336_15360 : ∀ i, 14336 ≤ i → i < 15360 → checkIncident grouped i = true :=
  replay_split checked14336_14848 checked14848_15360

set_option maxHeartbeats 600000 in
private theorem checked15360_15424 : ∀ i, 15360 ≤ i → i < 15424 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15360) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15424_15488 : ∀ i, 15424 ≤ i → i < 15488 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15424) (count := 64) rfl

private theorem checked15360_15488 : ∀ i, 15360 ≤ i → i < 15488 → checkIncident grouped i = true :=
  replay_split checked15360_15424 checked15424_15488

set_option maxHeartbeats 600000 in
private theorem checked15488_15552 : ∀ i, 15488 ≤ i → i < 15552 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15488) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15552_15616 : ∀ i, 15552 ≤ i → i < 15616 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15552) (count := 64) rfl

private theorem checked15488_15616 : ∀ i, 15488 ≤ i → i < 15616 → checkIncident grouped i = true :=
  replay_split checked15488_15552 checked15552_15616

private theorem checked15360_15616 : ∀ i, 15360 ≤ i → i < 15616 → checkIncident grouped i = true :=
  replay_split checked15360_15488 checked15488_15616

set_option maxHeartbeats 600000 in
private theorem checked15616_15680 : ∀ i, 15616 ≤ i → i < 15680 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15616) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15680_15744 : ∀ i, 15680 ≤ i → i < 15744 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15680) (count := 64) rfl

private theorem checked15616_15744 : ∀ i, 15616 ≤ i → i < 15744 → checkIncident grouped i = true :=
  replay_split checked15616_15680 checked15680_15744

set_option maxHeartbeats 600000 in
private theorem checked15744_15808 : ∀ i, 15744 ≤ i → i < 15808 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15744) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15808_15872 : ∀ i, 15808 ≤ i → i < 15872 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15808) (count := 64) rfl

private theorem checked15744_15872 : ∀ i, 15744 ≤ i → i < 15872 → checkIncident grouped i = true :=
  replay_split checked15744_15808 checked15808_15872

private theorem checked15616_15872 : ∀ i, 15616 ≤ i → i < 15872 → checkIncident grouped i = true :=
  replay_split checked15616_15744 checked15744_15872

private theorem checked15360_15872 : ∀ i, 15360 ≤ i → i < 15872 → checkIncident grouped i = true :=
  replay_split checked15360_15616 checked15616_15872

set_option maxHeartbeats 600000 in
private theorem checked15872_15936 : ∀ i, 15872 ≤ i → i < 15936 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15872) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked15936_16000 : ∀ i, 15936 ≤ i → i < 16000 → checkIncident grouped i = true :=
  checkBlock_sound (start := 15936) (count := 64) rfl

private theorem checked15872_16000 : ∀ i, 15872 ≤ i → i < 16000 → checkIncident grouped i = true :=
  replay_split checked15872_15936 checked15936_16000

set_option maxHeartbeats 600000 in
private theorem checked16000_16064 : ∀ i, 16000 ≤ i → i < 16064 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16000) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked16064_16128 : ∀ i, 16064 ≤ i → i < 16128 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16064) (count := 64) rfl

private theorem checked16000_16128 : ∀ i, 16000 ≤ i → i < 16128 → checkIncident grouped i = true :=
  replay_split checked16000_16064 checked16064_16128

private theorem checked15872_16128 : ∀ i, 15872 ≤ i → i < 16128 → checkIncident grouped i = true :=
  replay_split checked15872_16000 checked16000_16128

set_option maxHeartbeats 600000 in
private theorem checked16128_16192 : ∀ i, 16128 ≤ i → i < 16192 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16128) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked16192_16256 : ∀ i, 16192 ≤ i → i < 16256 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16192) (count := 64) rfl

private theorem checked16128_16256 : ∀ i, 16128 ≤ i → i < 16256 → checkIncident grouped i = true :=
  replay_split checked16128_16192 checked16192_16256

set_option maxHeartbeats 600000 in
private theorem checked16256_16320 : ∀ i, 16256 ≤ i → i < 16320 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16256) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked16320_16384 : ∀ i, 16320 ≤ i → i < 16384 → checkIncident grouped i = true :=
  checkBlock_sound (start := 16320) (count := 64) rfl

private theorem checked16256_16384 : ∀ i, 16256 ≤ i → i < 16384 → checkIncident grouped i = true :=
  replay_split checked16256_16320 checked16320_16384

private theorem checked16128_16384 : ∀ i, 16128 ≤ i → i < 16384 → checkIncident grouped i = true :=
  replay_split checked16128_16256 checked16256_16384

private theorem checked15872_16384 : ∀ i, 15872 ≤ i → i < 16384 → checkIncident grouped i = true :=
  replay_split checked15872_16128 checked16128_16384

private theorem checked15360_16384 : ∀ i, 15360 ≤ i → i < 16384 → checkIncident grouped i = true :=
  replay_split checked15360_15872 checked15872_16384

theorem checked14336_16384 : ∀ i, 14336 ≤ i → i < 16384 → checkIncident grouped i = true :=
  replay_split checked14336_15360 checked15360_16384

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents14336
