/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves38912
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves38912.checked38912_40960
   digest: Check leaves38912 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves38912

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked38912_38976 : ∀ i, 38912 ≤ i → i < 38976 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38912) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked38976_39040 : ∀ i, 38976 ≤ i → i < 39040 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38976) (count := 64) rfl

private theorem checked38912_39040 : ∀ i, 38912 ≤ i → i < 39040 → checkLeaf grouped i = true :=
  replay_split checked38912_38976 checked38976_39040

set_option maxHeartbeats 600000 in
private theorem checked39040_39104 : ∀ i, 39040 ≤ i → i < 39104 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39040) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked39104_39168 : ∀ i, 39104 ≤ i → i < 39168 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39104) (count := 64) rfl

private theorem checked39040_39168 : ∀ i, 39040 ≤ i → i < 39168 → checkLeaf grouped i = true :=
  replay_split checked39040_39104 checked39104_39168

private theorem checked38912_39168 : ∀ i, 38912 ≤ i → i < 39168 → checkLeaf grouped i = true :=
  replay_split checked38912_39040 checked39040_39168

set_option maxHeartbeats 600000 in
private theorem checked39168_39232 : ∀ i, 39168 ≤ i → i < 39232 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39168) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked39232_39296 : ∀ i, 39232 ≤ i → i < 39296 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39232) (count := 64) rfl

private theorem checked39168_39296 : ∀ i, 39168 ≤ i → i < 39296 → checkLeaf grouped i = true :=
  replay_split checked39168_39232 checked39232_39296

set_option maxHeartbeats 600000 in
private theorem checked39296_39360 : ∀ i, 39296 ≤ i → i < 39360 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39296) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked39360_39424 : ∀ i, 39360 ≤ i → i < 39424 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39360) (count := 64) rfl

private theorem checked39296_39424 : ∀ i, 39296 ≤ i → i < 39424 → checkLeaf grouped i = true :=
  replay_split checked39296_39360 checked39360_39424

private theorem checked39168_39424 : ∀ i, 39168 ≤ i → i < 39424 → checkLeaf grouped i = true :=
  replay_split checked39168_39296 checked39296_39424

private theorem checked38912_39424 : ∀ i, 38912 ≤ i → i < 39424 → checkLeaf grouped i = true :=
  replay_split checked38912_39168 checked39168_39424

set_option maxHeartbeats 600000 in
private theorem checked39424_39488 : ∀ i, 39424 ≤ i → i < 39488 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39424) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked39488_39552 : ∀ i, 39488 ≤ i → i < 39552 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39488) (count := 64) rfl

private theorem checked39424_39552 : ∀ i, 39424 ≤ i → i < 39552 → checkLeaf grouped i = true :=
  replay_split checked39424_39488 checked39488_39552

set_option maxHeartbeats 600000 in
private theorem checked39552_39616 : ∀ i, 39552 ≤ i → i < 39616 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39552) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked39616_39680 : ∀ i, 39616 ≤ i → i < 39680 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39616) (count := 64) rfl

private theorem checked39552_39680 : ∀ i, 39552 ≤ i → i < 39680 → checkLeaf grouped i = true :=
  replay_split checked39552_39616 checked39616_39680

private theorem checked39424_39680 : ∀ i, 39424 ≤ i → i < 39680 → checkLeaf grouped i = true :=
  replay_split checked39424_39552 checked39552_39680

set_option maxHeartbeats 600000 in
private theorem checked39680_39744 : ∀ i, 39680 ≤ i → i < 39744 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39680) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked39744_39808 : ∀ i, 39744 ≤ i → i < 39808 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39744) (count := 64) rfl

private theorem checked39680_39808 : ∀ i, 39680 ≤ i → i < 39808 → checkLeaf grouped i = true :=
  replay_split checked39680_39744 checked39744_39808

set_option maxHeartbeats 600000 in
private theorem checked39808_39872 : ∀ i, 39808 ≤ i → i < 39872 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39808) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked39872_39936 : ∀ i, 39872 ≤ i → i < 39936 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39872) (count := 64) rfl

private theorem checked39808_39936 : ∀ i, 39808 ≤ i → i < 39936 → checkLeaf grouped i = true :=
  replay_split checked39808_39872 checked39872_39936

private theorem checked39680_39936 : ∀ i, 39680 ≤ i → i < 39936 → checkLeaf grouped i = true :=
  replay_split checked39680_39808 checked39808_39936

private theorem checked39424_39936 : ∀ i, 39424 ≤ i → i < 39936 → checkLeaf grouped i = true :=
  replay_split checked39424_39680 checked39680_39936

private theorem checked38912_39936 : ∀ i, 38912 ≤ i → i < 39936 → checkLeaf grouped i = true :=
  replay_split checked38912_39424 checked39424_39936

set_option maxHeartbeats 600000 in
private theorem checked39936_40000 : ∀ i, 39936 ≤ i → i < 40000 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 39936) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked40000_40064 : ∀ i, 40000 ≤ i → i < 40064 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40000) (count := 64) rfl

private theorem checked39936_40064 : ∀ i, 39936 ≤ i → i < 40064 → checkLeaf grouped i = true :=
  replay_split checked39936_40000 checked40000_40064

set_option maxHeartbeats 600000 in
private theorem checked40064_40128 : ∀ i, 40064 ≤ i → i < 40128 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40064) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked40128_40192 : ∀ i, 40128 ≤ i → i < 40192 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40128) (count := 64) rfl

private theorem checked40064_40192 : ∀ i, 40064 ≤ i → i < 40192 → checkLeaf grouped i = true :=
  replay_split checked40064_40128 checked40128_40192

private theorem checked39936_40192 : ∀ i, 39936 ≤ i → i < 40192 → checkLeaf grouped i = true :=
  replay_split checked39936_40064 checked40064_40192

set_option maxHeartbeats 600000 in
private theorem checked40192_40256 : ∀ i, 40192 ≤ i → i < 40256 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40192) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked40256_40320 : ∀ i, 40256 ≤ i → i < 40320 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40256) (count := 64) rfl

private theorem checked40192_40320 : ∀ i, 40192 ≤ i → i < 40320 → checkLeaf grouped i = true :=
  replay_split checked40192_40256 checked40256_40320

set_option maxHeartbeats 600000 in
private theorem checked40320_40384 : ∀ i, 40320 ≤ i → i < 40384 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40320) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked40384_40448 : ∀ i, 40384 ≤ i → i < 40448 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40384) (count := 64) rfl

private theorem checked40320_40448 : ∀ i, 40320 ≤ i → i < 40448 → checkLeaf grouped i = true :=
  replay_split checked40320_40384 checked40384_40448

private theorem checked40192_40448 : ∀ i, 40192 ≤ i → i < 40448 → checkLeaf grouped i = true :=
  replay_split checked40192_40320 checked40320_40448

private theorem checked39936_40448 : ∀ i, 39936 ≤ i → i < 40448 → checkLeaf grouped i = true :=
  replay_split checked39936_40192 checked40192_40448

set_option maxHeartbeats 600000 in
private theorem checked40448_40512 : ∀ i, 40448 ≤ i → i < 40512 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40448) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked40512_40576 : ∀ i, 40512 ≤ i → i < 40576 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40512) (count := 64) rfl

private theorem checked40448_40576 : ∀ i, 40448 ≤ i → i < 40576 → checkLeaf grouped i = true :=
  replay_split checked40448_40512 checked40512_40576

set_option maxHeartbeats 600000 in
private theorem checked40576_40640 : ∀ i, 40576 ≤ i → i < 40640 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40576) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked40640_40704 : ∀ i, 40640 ≤ i → i < 40704 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40640) (count := 64) rfl

private theorem checked40576_40704 : ∀ i, 40576 ≤ i → i < 40704 → checkLeaf grouped i = true :=
  replay_split checked40576_40640 checked40640_40704

private theorem checked40448_40704 : ∀ i, 40448 ≤ i → i < 40704 → checkLeaf grouped i = true :=
  replay_split checked40448_40576 checked40576_40704

set_option maxHeartbeats 600000 in
private theorem checked40704_40768 : ∀ i, 40704 ≤ i → i < 40768 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40704) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked40768_40832 : ∀ i, 40768 ≤ i → i < 40832 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40768) (count := 64) rfl

private theorem checked40704_40832 : ∀ i, 40704 ≤ i → i < 40832 → checkLeaf grouped i = true :=
  replay_split checked40704_40768 checked40768_40832

set_option maxHeartbeats 600000 in
private theorem checked40832_40896 : ∀ i, 40832 ≤ i → i < 40896 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40832) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked40896_40960 : ∀ i, 40896 ≤ i → i < 40960 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40896) (count := 64) rfl

private theorem checked40832_40960 : ∀ i, 40832 ≤ i → i < 40960 → checkLeaf grouped i = true :=
  replay_split checked40832_40896 checked40896_40960

private theorem checked40704_40960 : ∀ i, 40704 ≤ i → i < 40960 → checkLeaf grouped i = true :=
  replay_split checked40704_40832 checked40832_40960

private theorem checked40448_40960 : ∀ i, 40448 ≤ i → i < 40960 → checkLeaf grouped i = true :=
  replay_split checked40448_40704 checked40704_40960

private theorem checked39936_40960 : ∀ i, 39936 ≤ i → i < 40960 → checkLeaf grouped i = true :=
  replay_split checked39936_40448 checked40448_40960

theorem checked38912_40960 : ∀ i, 38912 ≤ i → i < 40960 → checkLeaf grouped i = true :=
  replay_split checked38912_39936 checked39936_40960

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves38912
