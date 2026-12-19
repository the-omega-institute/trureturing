/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns96144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns96144

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked6144_6152 : ∀ i, 6144 ≤ i → i < 6152 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6144) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6152_6160 : ∀ i, 6152 ≤ i → i < 6160 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6152) (count := 8) rfl

private theorem checked6144_6160 : ∀ i, 6144 ≤ i → i < 6160 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6144_6152 checked6152_6160

set_option maxHeartbeats 1000000 in
private theorem checked6160_6168 : ∀ i, 6160 ≤ i → i < 6168 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6160) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6168_6176 : ∀ i, 6168 ≤ i → i < 6176 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6168) (count := 8) rfl

private theorem checked6160_6176 : ∀ i, 6160 ≤ i → i < 6176 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6160_6168 checked6168_6176

private theorem checked6144_6176 : ∀ i, 6144 ≤ i → i < 6176 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6144_6160 checked6160_6176

set_option maxHeartbeats 1000000 in
private theorem checked6176_6184 : ∀ i, 6176 ≤ i → i < 6184 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6176) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6184_6192 : ∀ i, 6184 ≤ i → i < 6192 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6184) (count := 8) rfl

private theorem checked6176_6192 : ∀ i, 6176 ≤ i → i < 6192 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6176_6184 checked6184_6192

set_option maxHeartbeats 1000000 in
private theorem checked6192_6200 : ∀ i, 6192 ≤ i → i < 6200 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6192) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6200_6208 : ∀ i, 6200 ≤ i → i < 6208 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6200) (count := 8) rfl

private theorem checked6192_6208 : ∀ i, 6192 ≤ i → i < 6208 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6192_6200 checked6200_6208

private theorem checked6176_6208 : ∀ i, 6176 ≤ i → i < 6208 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6176_6192 checked6192_6208

private theorem checked6144_6208 : ∀ i, 6144 ≤ i → i < 6208 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6144_6176 checked6176_6208

set_option maxHeartbeats 1000000 in
private theorem checked6208_6216 : ∀ i, 6208 ≤ i → i < 6216 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6208) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6216_6224 : ∀ i, 6216 ≤ i → i < 6224 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6216) (count := 8) rfl

private theorem checked6208_6224 : ∀ i, 6208 ≤ i → i < 6224 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6208_6216 checked6216_6224

set_option maxHeartbeats 1000000 in
private theorem checked6224_6232 : ∀ i, 6224 ≤ i → i < 6232 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6224) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6232_6240 : ∀ i, 6232 ≤ i → i < 6240 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6232) (count := 8) rfl

private theorem checked6224_6240 : ∀ i, 6224 ≤ i → i < 6240 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6224_6232 checked6232_6240

private theorem checked6208_6240 : ∀ i, 6208 ≤ i → i < 6240 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6208_6224 checked6224_6240

set_option maxHeartbeats 1000000 in
private theorem checked6240_6248 : ∀ i, 6240 ≤ i → i < 6248 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6240) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6248_6256 : ∀ i, 6248 ≤ i → i < 6256 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6248) (count := 8) rfl

private theorem checked6240_6256 : ∀ i, 6240 ≤ i → i < 6256 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6240_6248 checked6248_6256

set_option maxHeartbeats 1000000 in
private theorem checked6256_6264 : ∀ i, 6256 ≤ i → i < 6264 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6256) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6264_6272 : ∀ i, 6264 ≤ i → i < 6272 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6264) (count := 8) rfl

private theorem checked6256_6272 : ∀ i, 6256 ≤ i → i < 6272 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6256_6264 checked6264_6272

private theorem checked6240_6272 : ∀ i, 6240 ≤ i → i < 6272 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6240_6256 checked6256_6272

private theorem checked6208_6272 : ∀ i, 6208 ≤ i → i < 6272 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6208_6240 checked6240_6272

private theorem checked6144_6272 : ∀ i, 6144 ≤ i → i < 6272 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6144_6208 checked6208_6272

set_option maxHeartbeats 1000000 in
private theorem checked6272_6280 : ∀ i, 6272 ≤ i → i < 6280 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6272) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6280_6288 : ∀ i, 6280 ≤ i → i < 6288 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6280) (count := 8) rfl

private theorem checked6272_6288 : ∀ i, 6272 ≤ i → i < 6288 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6272_6280 checked6280_6288

set_option maxHeartbeats 1000000 in
private theorem checked6288_6296 : ∀ i, 6288 ≤ i → i < 6296 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6288) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6296_6304 : ∀ i, 6296 ≤ i → i < 6304 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6296) (count := 8) rfl

private theorem checked6288_6304 : ∀ i, 6288 ≤ i → i < 6304 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6288_6296 checked6296_6304

private theorem checked6272_6304 : ∀ i, 6272 ≤ i → i < 6304 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6272_6288 checked6288_6304

set_option maxHeartbeats 1000000 in
private theorem checked6304_6312 : ∀ i, 6304 ≤ i → i < 6312 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6304) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6312_6320 : ∀ i, 6312 ≤ i → i < 6320 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6312) (count := 8) rfl

private theorem checked6304_6320 : ∀ i, 6304 ≤ i → i < 6320 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6304_6312 checked6312_6320

set_option maxHeartbeats 1000000 in
private theorem checked6320_6328 : ∀ i, 6320 ≤ i → i < 6328 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6320) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6328_6336 : ∀ i, 6328 ≤ i → i < 6336 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6328) (count := 8) rfl

private theorem checked6320_6336 : ∀ i, 6320 ≤ i → i < 6336 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6320_6328 checked6328_6336

private theorem checked6304_6336 : ∀ i, 6304 ≤ i → i < 6336 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6304_6320 checked6320_6336

private theorem checked6272_6336 : ∀ i, 6272 ≤ i → i < 6336 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6272_6304 checked6304_6336

set_option maxHeartbeats 1000000 in
private theorem checked6336_6344 : ∀ i, 6336 ≤ i → i < 6344 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6336) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6344_6352 : ∀ i, 6344 ≤ i → i < 6352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6344) (count := 8) rfl

private theorem checked6336_6352 : ∀ i, 6336 ≤ i → i < 6352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6336_6344 checked6344_6352

set_option maxHeartbeats 1000000 in
private theorem checked6352_6360 : ∀ i, 6352 ≤ i → i < 6360 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6352) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6360_6368 : ∀ i, 6360 ≤ i → i < 6368 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6360) (count := 8) rfl

private theorem checked6352_6368 : ∀ i, 6352 ≤ i → i < 6368 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6352_6360 checked6360_6368

private theorem checked6336_6368 : ∀ i, 6336 ≤ i → i < 6368 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6336_6352 checked6352_6368

set_option maxHeartbeats 1000000 in
private theorem checked6368_6376 : ∀ i, 6368 ≤ i → i < 6376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6368) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6376_6384 : ∀ i, 6376 ≤ i → i < 6384 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6376) (count := 8) rfl

private theorem checked6368_6384 : ∀ i, 6368 ≤ i → i < 6384 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6368_6376 checked6376_6384

set_option maxHeartbeats 1000000 in
private theorem checked6384_6392 : ∀ i, 6384 ≤ i → i < 6392 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6384) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6392_6400 : ∀ i, 6392 ≤ i → i < 6400 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6392) (count := 8) rfl

private theorem checked6384_6400 : ∀ i, 6384 ≤ i → i < 6400 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6384_6392 checked6392_6400

private theorem checked6368_6400 : ∀ i, 6368 ≤ i → i < 6400 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6368_6384 checked6384_6400

private theorem checked6336_6400 : ∀ i, 6336 ≤ i → i < 6400 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6336_6368 checked6368_6400

private theorem checked6272_6400 : ∀ i, 6272 ≤ i → i < 6400 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6272_6336 checked6336_6400

theorem checked6144_6400 : ∀ i, 6144 ≤ i → i < 6400 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6144_6272 checked6272_6400

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns96144
