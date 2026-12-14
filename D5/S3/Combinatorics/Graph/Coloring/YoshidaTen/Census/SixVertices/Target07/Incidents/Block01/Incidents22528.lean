/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents22528
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents22528.checked22528_24576
   digest: Check incidents22528 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents22528

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked22528_22592 : ∀ i, 22528 ≤ i → i < 22592 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22528) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked22592_22656 : ∀ i, 22592 ≤ i → i < 22656 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22592) (count := 64) rfl

private theorem checked22528_22656 : ∀ i, 22528 ≤ i → i < 22656 → checkIncident grouped i = true :=
  replay_split checked22528_22592 checked22592_22656

set_option maxHeartbeats 600000 in
private theorem checked22656_22720 : ∀ i, 22656 ≤ i → i < 22720 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22656) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked22720_22784 : ∀ i, 22720 ≤ i → i < 22784 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22720) (count := 64) rfl

private theorem checked22656_22784 : ∀ i, 22656 ≤ i → i < 22784 → checkIncident grouped i = true :=
  replay_split checked22656_22720 checked22720_22784

private theorem checked22528_22784 : ∀ i, 22528 ≤ i → i < 22784 → checkIncident grouped i = true :=
  replay_split checked22528_22656 checked22656_22784

set_option maxHeartbeats 600000 in
private theorem checked22784_22848 : ∀ i, 22784 ≤ i → i < 22848 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22784) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked22848_22912 : ∀ i, 22848 ≤ i → i < 22912 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22848) (count := 64) rfl

private theorem checked22784_22912 : ∀ i, 22784 ≤ i → i < 22912 → checkIncident grouped i = true :=
  replay_split checked22784_22848 checked22848_22912

set_option maxHeartbeats 600000 in
private theorem checked22912_22976 : ∀ i, 22912 ≤ i → i < 22976 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22912) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked22976_23040 : ∀ i, 22976 ≤ i → i < 23040 → checkIncident grouped i = true :=
  checkBlock_sound (start := 22976) (count := 64) rfl

private theorem checked22912_23040 : ∀ i, 22912 ≤ i → i < 23040 → checkIncident grouped i = true :=
  replay_split checked22912_22976 checked22976_23040

private theorem checked22784_23040 : ∀ i, 22784 ≤ i → i < 23040 → checkIncident grouped i = true :=
  replay_split checked22784_22912 checked22912_23040

private theorem checked22528_23040 : ∀ i, 22528 ≤ i → i < 23040 → checkIncident grouped i = true :=
  replay_split checked22528_22784 checked22784_23040

set_option maxHeartbeats 600000 in
private theorem checked23040_23104 : ∀ i, 23040 ≤ i → i < 23104 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23040) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked23104_23168 : ∀ i, 23104 ≤ i → i < 23168 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23104) (count := 64) rfl

private theorem checked23040_23168 : ∀ i, 23040 ≤ i → i < 23168 → checkIncident grouped i = true :=
  replay_split checked23040_23104 checked23104_23168

set_option maxHeartbeats 600000 in
private theorem checked23168_23232 : ∀ i, 23168 ≤ i → i < 23232 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23168) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked23232_23296 : ∀ i, 23232 ≤ i → i < 23296 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23232) (count := 64) rfl

private theorem checked23168_23296 : ∀ i, 23168 ≤ i → i < 23296 → checkIncident grouped i = true :=
  replay_split checked23168_23232 checked23232_23296

private theorem checked23040_23296 : ∀ i, 23040 ≤ i → i < 23296 → checkIncident grouped i = true :=
  replay_split checked23040_23168 checked23168_23296

set_option maxHeartbeats 600000 in
private theorem checked23296_23360 : ∀ i, 23296 ≤ i → i < 23360 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23296) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked23360_23424 : ∀ i, 23360 ≤ i → i < 23424 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23360) (count := 64) rfl

private theorem checked23296_23424 : ∀ i, 23296 ≤ i → i < 23424 → checkIncident grouped i = true :=
  replay_split checked23296_23360 checked23360_23424

set_option maxHeartbeats 600000 in
private theorem checked23424_23488 : ∀ i, 23424 ≤ i → i < 23488 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23424) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked23488_23552 : ∀ i, 23488 ≤ i → i < 23552 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23488) (count := 64) rfl

private theorem checked23424_23552 : ∀ i, 23424 ≤ i → i < 23552 → checkIncident grouped i = true :=
  replay_split checked23424_23488 checked23488_23552

private theorem checked23296_23552 : ∀ i, 23296 ≤ i → i < 23552 → checkIncident grouped i = true :=
  replay_split checked23296_23424 checked23424_23552

private theorem checked23040_23552 : ∀ i, 23040 ≤ i → i < 23552 → checkIncident grouped i = true :=
  replay_split checked23040_23296 checked23296_23552

private theorem checked22528_23552 : ∀ i, 22528 ≤ i → i < 23552 → checkIncident grouped i = true :=
  replay_split checked22528_23040 checked23040_23552

set_option maxHeartbeats 600000 in
private theorem checked23552_23616 : ∀ i, 23552 ≤ i → i < 23616 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23552) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked23616_23680 : ∀ i, 23616 ≤ i → i < 23680 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23616) (count := 64) rfl

private theorem checked23552_23680 : ∀ i, 23552 ≤ i → i < 23680 → checkIncident grouped i = true :=
  replay_split checked23552_23616 checked23616_23680

set_option maxHeartbeats 600000 in
private theorem checked23680_23744 : ∀ i, 23680 ≤ i → i < 23744 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23680) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked23744_23808 : ∀ i, 23744 ≤ i → i < 23808 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23744) (count := 64) rfl

private theorem checked23680_23808 : ∀ i, 23680 ≤ i → i < 23808 → checkIncident grouped i = true :=
  replay_split checked23680_23744 checked23744_23808

private theorem checked23552_23808 : ∀ i, 23552 ≤ i → i < 23808 → checkIncident grouped i = true :=
  replay_split checked23552_23680 checked23680_23808

set_option maxHeartbeats 600000 in
private theorem checked23808_23872 : ∀ i, 23808 ≤ i → i < 23872 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23808) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked23872_23936 : ∀ i, 23872 ≤ i → i < 23936 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23872) (count := 64) rfl

private theorem checked23808_23936 : ∀ i, 23808 ≤ i → i < 23936 → checkIncident grouped i = true :=
  replay_split checked23808_23872 checked23872_23936

set_option maxHeartbeats 600000 in
private theorem checked23936_24000 : ∀ i, 23936 ≤ i → i < 24000 → checkIncident grouped i = true :=
  checkBlock_sound (start := 23936) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked24000_24064 : ∀ i, 24000 ≤ i → i < 24064 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24000) (count := 64) rfl

private theorem checked23936_24064 : ∀ i, 23936 ≤ i → i < 24064 → checkIncident grouped i = true :=
  replay_split checked23936_24000 checked24000_24064

private theorem checked23808_24064 : ∀ i, 23808 ≤ i → i < 24064 → checkIncident grouped i = true :=
  replay_split checked23808_23936 checked23936_24064

private theorem checked23552_24064 : ∀ i, 23552 ≤ i → i < 24064 → checkIncident grouped i = true :=
  replay_split checked23552_23808 checked23808_24064

set_option maxHeartbeats 600000 in
private theorem checked24064_24128 : ∀ i, 24064 ≤ i → i < 24128 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24064) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked24128_24192 : ∀ i, 24128 ≤ i → i < 24192 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24128) (count := 64) rfl

private theorem checked24064_24192 : ∀ i, 24064 ≤ i → i < 24192 → checkIncident grouped i = true :=
  replay_split checked24064_24128 checked24128_24192

set_option maxHeartbeats 600000 in
private theorem checked24192_24256 : ∀ i, 24192 ≤ i → i < 24256 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24192) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked24256_24320 : ∀ i, 24256 ≤ i → i < 24320 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24256) (count := 64) rfl

private theorem checked24192_24320 : ∀ i, 24192 ≤ i → i < 24320 → checkIncident grouped i = true :=
  replay_split checked24192_24256 checked24256_24320

private theorem checked24064_24320 : ∀ i, 24064 ≤ i → i < 24320 → checkIncident grouped i = true :=
  replay_split checked24064_24192 checked24192_24320

set_option maxHeartbeats 600000 in
private theorem checked24320_24384 : ∀ i, 24320 ≤ i → i < 24384 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24320) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked24384_24448 : ∀ i, 24384 ≤ i → i < 24448 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24384) (count := 64) rfl

private theorem checked24320_24448 : ∀ i, 24320 ≤ i → i < 24448 → checkIncident grouped i = true :=
  replay_split checked24320_24384 checked24384_24448

set_option maxHeartbeats 600000 in
private theorem checked24448_24512 : ∀ i, 24448 ≤ i → i < 24512 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24448) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked24512_24576 : ∀ i, 24512 ≤ i → i < 24576 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24512) (count := 64) rfl

private theorem checked24448_24576 : ∀ i, 24448 ≤ i → i < 24576 → checkIncident grouped i = true :=
  replay_split checked24448_24512 checked24512_24576

private theorem checked24320_24576 : ∀ i, 24320 ≤ i → i < 24576 → checkIncident grouped i = true :=
  replay_split checked24320_24448 checked24448_24576

private theorem checked24064_24576 : ∀ i, 24064 ≤ i → i < 24576 → checkIncident grouped i = true :=
  replay_split checked24064_24320 checked24320_24576

private theorem checked23552_24576 : ∀ i, 23552 ≤ i → i < 24576 → checkIncident grouped i = true :=
  replay_split checked23552_24064 checked24064_24576

theorem checked22528_24576 : ∀ i, 22528 ≤ i → i < 24576 → checkIncident grouped i = true :=
  replay_split checked22528_23552 checked23552_24576

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents22528
