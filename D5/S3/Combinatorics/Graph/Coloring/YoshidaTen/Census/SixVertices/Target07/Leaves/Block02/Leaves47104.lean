/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves47104
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves47104.checked47104_49152
   digest: Check leaves47104 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves47104

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked47104_47168 : ∀ i, 47104 ≤ i → i < 47168 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47104) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked47168_47232 : ∀ i, 47168 ≤ i → i < 47232 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47168) (count := 64) rfl

private theorem checked47104_47232 : ∀ i, 47104 ≤ i → i < 47232 → checkLeaf grouped i = true :=
  replay_split checked47104_47168 checked47168_47232

set_option maxHeartbeats 600000 in
private theorem checked47232_47296 : ∀ i, 47232 ≤ i → i < 47296 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47232) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked47296_47360 : ∀ i, 47296 ≤ i → i < 47360 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47296) (count := 64) rfl

private theorem checked47232_47360 : ∀ i, 47232 ≤ i → i < 47360 → checkLeaf grouped i = true :=
  replay_split checked47232_47296 checked47296_47360

private theorem checked47104_47360 : ∀ i, 47104 ≤ i → i < 47360 → checkLeaf grouped i = true :=
  replay_split checked47104_47232 checked47232_47360

set_option maxHeartbeats 600000 in
private theorem checked47360_47424 : ∀ i, 47360 ≤ i → i < 47424 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47360) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked47424_47488 : ∀ i, 47424 ≤ i → i < 47488 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47424) (count := 64) rfl

private theorem checked47360_47488 : ∀ i, 47360 ≤ i → i < 47488 → checkLeaf grouped i = true :=
  replay_split checked47360_47424 checked47424_47488

set_option maxHeartbeats 600000 in
private theorem checked47488_47552 : ∀ i, 47488 ≤ i → i < 47552 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47488) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked47552_47616 : ∀ i, 47552 ≤ i → i < 47616 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47552) (count := 64) rfl

private theorem checked47488_47616 : ∀ i, 47488 ≤ i → i < 47616 → checkLeaf grouped i = true :=
  replay_split checked47488_47552 checked47552_47616

private theorem checked47360_47616 : ∀ i, 47360 ≤ i → i < 47616 → checkLeaf grouped i = true :=
  replay_split checked47360_47488 checked47488_47616

private theorem checked47104_47616 : ∀ i, 47104 ≤ i → i < 47616 → checkLeaf grouped i = true :=
  replay_split checked47104_47360 checked47360_47616

set_option maxHeartbeats 600000 in
private theorem checked47616_47680 : ∀ i, 47616 ≤ i → i < 47680 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47616) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked47680_47744 : ∀ i, 47680 ≤ i → i < 47744 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47680) (count := 64) rfl

private theorem checked47616_47744 : ∀ i, 47616 ≤ i → i < 47744 → checkLeaf grouped i = true :=
  replay_split checked47616_47680 checked47680_47744

set_option maxHeartbeats 600000 in
private theorem checked47744_47808 : ∀ i, 47744 ≤ i → i < 47808 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47744) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked47808_47872 : ∀ i, 47808 ≤ i → i < 47872 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47808) (count := 64) rfl

private theorem checked47744_47872 : ∀ i, 47744 ≤ i → i < 47872 → checkLeaf grouped i = true :=
  replay_split checked47744_47808 checked47808_47872

private theorem checked47616_47872 : ∀ i, 47616 ≤ i → i < 47872 → checkLeaf grouped i = true :=
  replay_split checked47616_47744 checked47744_47872

set_option maxHeartbeats 600000 in
private theorem checked47872_47936 : ∀ i, 47872 ≤ i → i < 47936 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47872) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked47936_48000 : ∀ i, 47936 ≤ i → i < 48000 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47936) (count := 64) rfl

private theorem checked47872_48000 : ∀ i, 47872 ≤ i → i < 48000 → checkLeaf grouped i = true :=
  replay_split checked47872_47936 checked47936_48000

set_option maxHeartbeats 600000 in
private theorem checked48000_48064 : ∀ i, 48000 ≤ i → i < 48064 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48000) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked48064_48128 : ∀ i, 48064 ≤ i → i < 48128 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48064) (count := 64) rfl

private theorem checked48000_48128 : ∀ i, 48000 ≤ i → i < 48128 → checkLeaf grouped i = true :=
  replay_split checked48000_48064 checked48064_48128

private theorem checked47872_48128 : ∀ i, 47872 ≤ i → i < 48128 → checkLeaf grouped i = true :=
  replay_split checked47872_48000 checked48000_48128

private theorem checked47616_48128 : ∀ i, 47616 ≤ i → i < 48128 → checkLeaf grouped i = true :=
  replay_split checked47616_47872 checked47872_48128

private theorem checked47104_48128 : ∀ i, 47104 ≤ i → i < 48128 → checkLeaf grouped i = true :=
  replay_split checked47104_47616 checked47616_48128

set_option maxHeartbeats 600000 in
private theorem checked48128_48192 : ∀ i, 48128 ≤ i → i < 48192 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48128) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked48192_48256 : ∀ i, 48192 ≤ i → i < 48256 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48192) (count := 64) rfl

private theorem checked48128_48256 : ∀ i, 48128 ≤ i → i < 48256 → checkLeaf grouped i = true :=
  replay_split checked48128_48192 checked48192_48256

set_option maxHeartbeats 600000 in
private theorem checked48256_48320 : ∀ i, 48256 ≤ i → i < 48320 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48256) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked48320_48384 : ∀ i, 48320 ≤ i → i < 48384 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48320) (count := 64) rfl

private theorem checked48256_48384 : ∀ i, 48256 ≤ i → i < 48384 → checkLeaf grouped i = true :=
  replay_split checked48256_48320 checked48320_48384

private theorem checked48128_48384 : ∀ i, 48128 ≤ i → i < 48384 → checkLeaf grouped i = true :=
  replay_split checked48128_48256 checked48256_48384

set_option maxHeartbeats 600000 in
private theorem checked48384_48448 : ∀ i, 48384 ≤ i → i < 48448 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48384) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked48448_48512 : ∀ i, 48448 ≤ i → i < 48512 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48448) (count := 64) rfl

private theorem checked48384_48512 : ∀ i, 48384 ≤ i → i < 48512 → checkLeaf grouped i = true :=
  replay_split checked48384_48448 checked48448_48512

set_option maxHeartbeats 600000 in
private theorem checked48512_48576 : ∀ i, 48512 ≤ i → i < 48576 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48512) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked48576_48640 : ∀ i, 48576 ≤ i → i < 48640 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48576) (count := 64) rfl

private theorem checked48512_48640 : ∀ i, 48512 ≤ i → i < 48640 → checkLeaf grouped i = true :=
  replay_split checked48512_48576 checked48576_48640

private theorem checked48384_48640 : ∀ i, 48384 ≤ i → i < 48640 → checkLeaf grouped i = true :=
  replay_split checked48384_48512 checked48512_48640

private theorem checked48128_48640 : ∀ i, 48128 ≤ i → i < 48640 → checkLeaf grouped i = true :=
  replay_split checked48128_48384 checked48384_48640

set_option maxHeartbeats 600000 in
private theorem checked48640_48704 : ∀ i, 48640 ≤ i → i < 48704 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48640) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked48704_48768 : ∀ i, 48704 ≤ i → i < 48768 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48704) (count := 64) rfl

private theorem checked48640_48768 : ∀ i, 48640 ≤ i → i < 48768 → checkLeaf grouped i = true :=
  replay_split checked48640_48704 checked48704_48768

set_option maxHeartbeats 600000 in
private theorem checked48768_48832 : ∀ i, 48768 ≤ i → i < 48832 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48768) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked48832_48896 : ∀ i, 48832 ≤ i → i < 48896 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48832) (count := 64) rfl

private theorem checked48768_48896 : ∀ i, 48768 ≤ i → i < 48896 → checkLeaf grouped i = true :=
  replay_split checked48768_48832 checked48832_48896

private theorem checked48640_48896 : ∀ i, 48640 ≤ i → i < 48896 → checkLeaf grouped i = true :=
  replay_split checked48640_48768 checked48768_48896

set_option maxHeartbeats 600000 in
private theorem checked48896_48960 : ∀ i, 48896 ≤ i → i < 48960 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48896) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked48960_49024 : ∀ i, 48960 ≤ i → i < 49024 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 48960) (count := 64) rfl

private theorem checked48896_49024 : ∀ i, 48896 ≤ i → i < 49024 → checkLeaf grouped i = true :=
  replay_split checked48896_48960 checked48960_49024

set_option maxHeartbeats 600000 in
private theorem checked49024_49088 : ∀ i, 49024 ≤ i → i < 49088 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49024) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked49088_49152 : ∀ i, 49088 ≤ i → i < 49152 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49088) (count := 64) rfl

private theorem checked49024_49152 : ∀ i, 49024 ≤ i → i < 49152 → checkLeaf grouped i = true :=
  replay_split checked49024_49088 checked49088_49152

private theorem checked48896_49152 : ∀ i, 48896 ≤ i → i < 49152 → checkLeaf grouped i = true :=
  replay_split checked48896_49024 checked49024_49152

private theorem checked48640_49152 : ∀ i, 48640 ≤ i → i < 49152 → checkLeaf grouped i = true :=
  replay_split checked48640_48896 checked48896_49152

private theorem checked48128_49152 : ∀ i, 48128 ≤ i → i < 49152 → checkLeaf grouped i = true :=
  replay_split checked48128_48640 checked48640_49152

theorem checked47104_49152 : ∀ i, 47104 ≤ i → i < 49152 → checkLeaf grouped i = true :=
  replay_split checked47104_48128 checked48128_49152

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves47104
