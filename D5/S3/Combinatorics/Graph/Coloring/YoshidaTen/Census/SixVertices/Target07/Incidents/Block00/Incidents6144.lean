/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents6144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block00/Incidents6144.checked6144_8192
   digest: Check incidents6144 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents6144

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked6144_6208 : ∀ i, 6144 ≤ i → i < 6208 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6144) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked6208_6272 : ∀ i, 6208 ≤ i → i < 6272 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6208) (count := 64) rfl

private theorem checked6144_6272 : ∀ i, 6144 ≤ i → i < 6272 → checkIncident grouped i = true :=
  replay_split checked6144_6208 checked6208_6272

set_option maxHeartbeats 600000 in
private theorem checked6272_6336 : ∀ i, 6272 ≤ i → i < 6336 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6272) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked6336_6400 : ∀ i, 6336 ≤ i → i < 6400 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6336) (count := 64) rfl

private theorem checked6272_6400 : ∀ i, 6272 ≤ i → i < 6400 → checkIncident grouped i = true :=
  replay_split checked6272_6336 checked6336_6400

private theorem checked6144_6400 : ∀ i, 6144 ≤ i → i < 6400 → checkIncident grouped i = true :=
  replay_split checked6144_6272 checked6272_6400

set_option maxHeartbeats 600000 in
private theorem checked6400_6464 : ∀ i, 6400 ≤ i → i < 6464 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6400) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked6464_6528 : ∀ i, 6464 ≤ i → i < 6528 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6464) (count := 64) rfl

private theorem checked6400_6528 : ∀ i, 6400 ≤ i → i < 6528 → checkIncident grouped i = true :=
  replay_split checked6400_6464 checked6464_6528

set_option maxHeartbeats 600000 in
private theorem checked6528_6592 : ∀ i, 6528 ≤ i → i < 6592 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6528) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked6592_6656 : ∀ i, 6592 ≤ i → i < 6656 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6592) (count := 64) rfl

private theorem checked6528_6656 : ∀ i, 6528 ≤ i → i < 6656 → checkIncident grouped i = true :=
  replay_split checked6528_6592 checked6592_6656

private theorem checked6400_6656 : ∀ i, 6400 ≤ i → i < 6656 → checkIncident grouped i = true :=
  replay_split checked6400_6528 checked6528_6656

private theorem checked6144_6656 : ∀ i, 6144 ≤ i → i < 6656 → checkIncident grouped i = true :=
  replay_split checked6144_6400 checked6400_6656

set_option maxHeartbeats 600000 in
private theorem checked6656_6720 : ∀ i, 6656 ≤ i → i < 6720 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6656) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked6720_6784 : ∀ i, 6720 ≤ i → i < 6784 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6720) (count := 64) rfl

private theorem checked6656_6784 : ∀ i, 6656 ≤ i → i < 6784 → checkIncident grouped i = true :=
  replay_split checked6656_6720 checked6720_6784

set_option maxHeartbeats 600000 in
private theorem checked6784_6848 : ∀ i, 6784 ≤ i → i < 6848 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6784) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked6848_6912 : ∀ i, 6848 ≤ i → i < 6912 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6848) (count := 64) rfl

private theorem checked6784_6912 : ∀ i, 6784 ≤ i → i < 6912 → checkIncident grouped i = true :=
  replay_split checked6784_6848 checked6848_6912

private theorem checked6656_6912 : ∀ i, 6656 ≤ i → i < 6912 → checkIncident grouped i = true :=
  replay_split checked6656_6784 checked6784_6912

set_option maxHeartbeats 600000 in
private theorem checked6912_6976 : ∀ i, 6912 ≤ i → i < 6976 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6912) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked6976_7040 : ∀ i, 6976 ≤ i → i < 7040 → checkIncident grouped i = true :=
  checkBlock_sound (start := 6976) (count := 64) rfl

private theorem checked6912_7040 : ∀ i, 6912 ≤ i → i < 7040 → checkIncident grouped i = true :=
  replay_split checked6912_6976 checked6976_7040

set_option maxHeartbeats 600000 in
private theorem checked7040_7104 : ∀ i, 7040 ≤ i → i < 7104 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7040) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked7104_7168 : ∀ i, 7104 ≤ i → i < 7168 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7104) (count := 64) rfl

private theorem checked7040_7168 : ∀ i, 7040 ≤ i → i < 7168 → checkIncident grouped i = true :=
  replay_split checked7040_7104 checked7104_7168

private theorem checked6912_7168 : ∀ i, 6912 ≤ i → i < 7168 → checkIncident grouped i = true :=
  replay_split checked6912_7040 checked7040_7168

private theorem checked6656_7168 : ∀ i, 6656 ≤ i → i < 7168 → checkIncident grouped i = true :=
  replay_split checked6656_6912 checked6912_7168

private theorem checked6144_7168 : ∀ i, 6144 ≤ i → i < 7168 → checkIncident grouped i = true :=
  replay_split checked6144_6656 checked6656_7168

set_option maxHeartbeats 600000 in
private theorem checked7168_7232 : ∀ i, 7168 ≤ i → i < 7232 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7168) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked7232_7296 : ∀ i, 7232 ≤ i → i < 7296 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7232) (count := 64) rfl

private theorem checked7168_7296 : ∀ i, 7168 ≤ i → i < 7296 → checkIncident grouped i = true :=
  replay_split checked7168_7232 checked7232_7296

set_option maxHeartbeats 600000 in
private theorem checked7296_7360 : ∀ i, 7296 ≤ i → i < 7360 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7296) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked7360_7424 : ∀ i, 7360 ≤ i → i < 7424 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7360) (count := 64) rfl

private theorem checked7296_7424 : ∀ i, 7296 ≤ i → i < 7424 → checkIncident grouped i = true :=
  replay_split checked7296_7360 checked7360_7424

private theorem checked7168_7424 : ∀ i, 7168 ≤ i → i < 7424 → checkIncident grouped i = true :=
  replay_split checked7168_7296 checked7296_7424

set_option maxHeartbeats 600000 in
private theorem checked7424_7488 : ∀ i, 7424 ≤ i → i < 7488 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7424) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked7488_7552 : ∀ i, 7488 ≤ i → i < 7552 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7488) (count := 64) rfl

private theorem checked7424_7552 : ∀ i, 7424 ≤ i → i < 7552 → checkIncident grouped i = true :=
  replay_split checked7424_7488 checked7488_7552

set_option maxHeartbeats 600000 in
private theorem checked7552_7616 : ∀ i, 7552 ≤ i → i < 7616 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7552) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked7616_7680 : ∀ i, 7616 ≤ i → i < 7680 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7616) (count := 64) rfl

private theorem checked7552_7680 : ∀ i, 7552 ≤ i → i < 7680 → checkIncident grouped i = true :=
  replay_split checked7552_7616 checked7616_7680

private theorem checked7424_7680 : ∀ i, 7424 ≤ i → i < 7680 → checkIncident grouped i = true :=
  replay_split checked7424_7552 checked7552_7680

private theorem checked7168_7680 : ∀ i, 7168 ≤ i → i < 7680 → checkIncident grouped i = true :=
  replay_split checked7168_7424 checked7424_7680

set_option maxHeartbeats 600000 in
private theorem checked7680_7744 : ∀ i, 7680 ≤ i → i < 7744 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7680) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked7744_7808 : ∀ i, 7744 ≤ i → i < 7808 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7744) (count := 64) rfl

private theorem checked7680_7808 : ∀ i, 7680 ≤ i → i < 7808 → checkIncident grouped i = true :=
  replay_split checked7680_7744 checked7744_7808

set_option maxHeartbeats 600000 in
private theorem checked7808_7872 : ∀ i, 7808 ≤ i → i < 7872 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7808) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked7872_7936 : ∀ i, 7872 ≤ i → i < 7936 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7872) (count := 64) rfl

private theorem checked7808_7936 : ∀ i, 7808 ≤ i → i < 7936 → checkIncident grouped i = true :=
  replay_split checked7808_7872 checked7872_7936

private theorem checked7680_7936 : ∀ i, 7680 ≤ i → i < 7936 → checkIncident grouped i = true :=
  replay_split checked7680_7808 checked7808_7936

set_option maxHeartbeats 600000 in
private theorem checked7936_8000 : ∀ i, 7936 ≤ i → i < 8000 → checkIncident grouped i = true :=
  checkBlock_sound (start := 7936) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8000_8064 : ∀ i, 8000 ≤ i → i < 8064 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8000) (count := 64) rfl

private theorem checked7936_8064 : ∀ i, 7936 ≤ i → i < 8064 → checkIncident grouped i = true :=
  replay_split checked7936_8000 checked8000_8064

set_option maxHeartbeats 600000 in
private theorem checked8064_8128 : ∀ i, 8064 ≤ i → i < 8128 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8064) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked8128_8192 : ∀ i, 8128 ≤ i → i < 8192 → checkIncident grouped i = true :=
  checkBlock_sound (start := 8128) (count := 64) rfl

private theorem checked8064_8192 : ∀ i, 8064 ≤ i → i < 8192 → checkIncident grouped i = true :=
  replay_split checked8064_8128 checked8128_8192

private theorem checked7936_8192 : ∀ i, 7936 ≤ i → i < 8192 → checkIncident grouped i = true :=
  replay_split checked7936_8064 checked8064_8192

private theorem checked7680_8192 : ∀ i, 7680 ≤ i → i < 8192 → checkIncident grouped i = true :=
  replay_split checked7680_7936 checked7936_8192

private theorem checked7168_8192 : ∀ i, 7168 ≤ i → i < 8192 → checkIncident grouped i = true :=
  replay_split checked7168_7680 checked7680_8192

theorem checked6144_8192 : ∀ i, 6144 ≤ i → i < 8192 → checkIncident grouped i = true :=
  replay_split checked6144_7168 checked7168_8192

set_option linter.style.longLine.maxLineLength 256

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents6144
