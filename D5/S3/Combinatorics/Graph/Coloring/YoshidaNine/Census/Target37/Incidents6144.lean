/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37/Incidents6144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37/Incidents6144.checked6144_7680
   digest: Check incident-edge assignments for G??CZ_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Incidents6144

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 400000 in
private theorem checked6144_6208 : ∀ i, 6144 ≤ i → i < 6208 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6144) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked6208_6272 : ∀ i, 6208 ≤ i → i < 6272 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6208) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked6272_6336 : ∀ i, 6272 ≤ i → i < 6336 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6272) (count := 64) rfl

private theorem checked6208_6336 : ∀ i, 6208 ≤ i → i < 6336 → checkIncident grouped i = true :=
  replay_split checked6208_6272 checked6272_6336

private theorem checked6144_6336 : ∀ i, 6144 ≤ i → i < 6336 → checkIncident grouped i = true :=
  replay_split checked6144_6208 checked6208_6336

set_option maxHeartbeats 400000 in
private theorem checked6336_6400 : ∀ i, 6336 ≤ i → i < 6400 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6336) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked6400_6464 : ∀ i, 6400 ≤ i → i < 6464 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6400) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked6464_6528 : ∀ i, 6464 ≤ i → i < 6528 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6464) (count := 64) rfl

private theorem checked6400_6528 : ∀ i, 6400 ≤ i → i < 6528 → checkIncident grouped i = true :=
  replay_split checked6400_6464 checked6464_6528

private theorem checked6336_6528 : ∀ i, 6336 ≤ i → i < 6528 → checkIncident grouped i = true :=
  replay_split checked6336_6400 checked6400_6528

private theorem checked6144_6528 : ∀ i, 6144 ≤ i → i < 6528 → checkIncident grouped i = true :=
  replay_split checked6144_6336 checked6336_6528

set_option maxHeartbeats 400000 in
private theorem checked6528_6592 : ∀ i, 6528 ≤ i → i < 6592 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6528) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked6592_6656 : ∀ i, 6592 ≤ i → i < 6656 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6592) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked6656_6720 : ∀ i, 6656 ≤ i → i < 6720 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6656) (count := 64) rfl

private theorem checked6592_6720 : ∀ i, 6592 ≤ i → i < 6720 → checkIncident grouped i = true :=
  replay_split checked6592_6656 checked6656_6720

private theorem checked6528_6720 : ∀ i, 6528 ≤ i → i < 6720 → checkIncident grouped i = true :=
  replay_split checked6528_6592 checked6592_6720

set_option maxHeartbeats 400000 in
private theorem checked6720_6784 : ∀ i, 6720 ≤ i → i < 6784 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6720) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked6784_6848 : ∀ i, 6784 ≤ i → i < 6848 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6784) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked6848_6912 : ∀ i, 6848 ≤ i → i < 6912 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6848) (count := 64) rfl

private theorem checked6784_6912 : ∀ i, 6784 ≤ i → i < 6912 → checkIncident grouped i = true :=
  replay_split checked6784_6848 checked6848_6912

private theorem checked6720_6912 : ∀ i, 6720 ≤ i → i < 6912 → checkIncident grouped i = true :=
  replay_split checked6720_6784 checked6784_6912

private theorem checked6528_6912 : ∀ i, 6528 ≤ i → i < 6912 → checkIncident grouped i = true :=
  replay_split checked6528_6720 checked6720_6912

private theorem checked6144_6912 : ∀ i, 6144 ≤ i → i < 6912 → checkIncident grouped i = true :=
  replay_split checked6144_6528 checked6528_6912

set_option maxHeartbeats 400000 in
private theorem checked6912_6976 : ∀ i, 6912 ≤ i → i < 6976 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6912) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked6976_7040 : ∀ i, 6976 ≤ i → i < 7040 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6976) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked7040_7104 : ∀ i, 7040 ≤ i → i < 7104 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7040) (count := 64) rfl

private theorem checked6976_7104 : ∀ i, 6976 ≤ i → i < 7104 → checkIncident grouped i = true :=
  replay_split checked6976_7040 checked7040_7104

private theorem checked6912_7104 : ∀ i, 6912 ≤ i → i < 7104 → checkIncident grouped i = true :=
  replay_split checked6912_6976 checked6976_7104

set_option maxHeartbeats 400000 in
private theorem checked7104_7168 : ∀ i, 7104 ≤ i → i < 7168 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7104) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked7168_7232 : ∀ i, 7168 ≤ i → i < 7232 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7168) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked7232_7296 : ∀ i, 7232 ≤ i → i < 7296 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7232) (count := 64) rfl

private theorem checked7168_7296 : ∀ i, 7168 ≤ i → i < 7296 → checkIncident grouped i = true :=
  replay_split checked7168_7232 checked7232_7296

private theorem checked7104_7296 : ∀ i, 7104 ≤ i → i < 7296 → checkIncident grouped i = true :=
  replay_split checked7104_7168 checked7168_7296

private theorem checked6912_7296 : ∀ i, 6912 ≤ i → i < 7296 → checkIncident grouped i = true :=
  replay_split checked6912_7104 checked7104_7296

set_option maxHeartbeats 400000 in
private theorem checked7296_7360 : ∀ i, 7296 ≤ i → i < 7360 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7296) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked7360_7424 : ∀ i, 7360 ≤ i → i < 7424 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7360) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked7424_7488 : ∀ i, 7424 ≤ i → i < 7488 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7424) (count := 64) rfl

private theorem checked7360_7488 : ∀ i, 7360 ≤ i → i < 7488 → checkIncident grouped i = true :=
  replay_split checked7360_7424 checked7424_7488

private theorem checked7296_7488 : ∀ i, 7296 ≤ i → i < 7488 → checkIncident grouped i = true :=
  replay_split checked7296_7360 checked7360_7488

set_option maxHeartbeats 400000 in
private theorem checked7488_7552 : ∀ i, 7488 ≤ i → i < 7552 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7488) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked7552_7616 : ∀ i, 7552 ≤ i → i < 7616 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7552) (count := 64) rfl

set_option maxHeartbeats 400000 in
private theorem checked7616_7680 : ∀ i, 7616 ≤ i → i < 7680 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7616) (count := 64) rfl

private theorem checked7552_7680 : ∀ i, 7552 ≤ i → i < 7680 → checkIncident grouped i = true :=
  replay_split checked7552_7616 checked7616_7680

private theorem checked7488_7680 : ∀ i, 7488 ≤ i → i < 7680 → checkIncident grouped i = true :=
  replay_split checked7488_7552 checked7552_7680

private theorem checked7296_7680 : ∀ i, 7296 ≤ i → i < 7680 → checkIncident grouped i = true :=
  replay_split checked7296_7488 checked7488_7680

private theorem checked6912_7680 : ∀ i, 6912 ≤ i → i < 7680 → checkIncident grouped i = true :=
  replay_split checked6912_7296 checked7296_7680

theorem checked6144_7680 :
     ∀ i, 6144 ≤ i → i < 7680 → checkIncident grouped i = true :=
  replay_split checked6144_6912 checked6912_7680

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 225

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Incidents6144
