/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves63488
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves63488.checked63488_64512
   digest: Check leaves63488 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves63488

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked63488_63552 : ∀ i, 63488 ≤ i → i < 63552 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63488) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked63552_63616 : ∀ i, 63552 ≤ i → i < 63616 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63552) (count := 64) rfl

private theorem checked63488_63616 : ∀ i, 63488 ≤ i → i < 63616 → checkLeaf grouped i = true :=
  replay_split checked63488_63552 checked63552_63616

set_option maxHeartbeats 600000 in
private theorem checked63616_63680 : ∀ i, 63616 ≤ i → i < 63680 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63616) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked63680_63744 : ∀ i, 63680 ≤ i → i < 63744 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63680) (count := 64) rfl

private theorem checked63616_63744 : ∀ i, 63616 ≤ i → i < 63744 → checkLeaf grouped i = true :=
  replay_split checked63616_63680 checked63680_63744

private theorem checked63488_63744 : ∀ i, 63488 ≤ i → i < 63744 → checkLeaf grouped i = true :=
  replay_split checked63488_63616 checked63616_63744

set_option maxHeartbeats 600000 in
private theorem checked63744_63808 : ∀ i, 63744 ≤ i → i < 63808 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63744) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked63808_63872 : ∀ i, 63808 ≤ i → i < 63872 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63808) (count := 64) rfl

private theorem checked63744_63872 : ∀ i, 63744 ≤ i → i < 63872 → checkLeaf grouped i = true :=
  replay_split checked63744_63808 checked63808_63872

set_option maxHeartbeats 600000 in
private theorem checked63872_63936 : ∀ i, 63872 ≤ i → i < 63936 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63872) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked63936_64000 : ∀ i, 63936 ≤ i → i < 64000 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63936) (count := 64) rfl

private theorem checked63872_64000 : ∀ i, 63872 ≤ i → i < 64000 → checkLeaf grouped i = true :=
  replay_split checked63872_63936 checked63936_64000

private theorem checked63744_64000 : ∀ i, 63744 ≤ i → i < 64000 → checkLeaf grouped i = true :=
  replay_split checked63744_63872 checked63872_64000

private theorem checked63488_64000 : ∀ i, 63488 ≤ i → i < 64000 → checkLeaf grouped i = true :=
  replay_split checked63488_63744 checked63744_64000

set_option maxHeartbeats 600000 in
private theorem checked64000_64064 : ∀ i, 64000 ≤ i → i < 64064 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 64000) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked64064_64128 : ∀ i, 64064 ≤ i → i < 64128 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 64064) (count := 64) rfl

private theorem checked64000_64128 : ∀ i, 64000 ≤ i → i < 64128 → checkLeaf grouped i = true :=
  replay_split checked64000_64064 checked64064_64128

set_option maxHeartbeats 600000 in
private theorem checked64128_64192 : ∀ i, 64128 ≤ i → i < 64192 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 64128) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked64192_64256 : ∀ i, 64192 ≤ i → i < 64256 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 64192) (count := 64) rfl

private theorem checked64128_64256 : ∀ i, 64128 ≤ i → i < 64256 → checkLeaf grouped i = true :=
  replay_split checked64128_64192 checked64192_64256

private theorem checked64000_64256 : ∀ i, 64000 ≤ i → i < 64256 → checkLeaf grouped i = true :=
  replay_split checked64000_64128 checked64128_64256

set_option maxHeartbeats 600000 in
private theorem checked64256_64320 : ∀ i, 64256 ≤ i → i < 64320 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 64256) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked64320_64384 : ∀ i, 64320 ≤ i → i < 64384 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 64320) (count := 64) rfl

private theorem checked64256_64384 : ∀ i, 64256 ≤ i → i < 64384 → checkLeaf grouped i = true :=
  replay_split checked64256_64320 checked64320_64384

set_option maxHeartbeats 600000 in
private theorem checked64384_64448 : ∀ i, 64384 ≤ i → i < 64448 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 64384) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked64448_64512 : ∀ i, 64448 ≤ i → i < 64512 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 64448) (count := 64) rfl

private theorem checked64384_64512 : ∀ i, 64384 ≤ i → i < 64512 → checkLeaf grouped i = true :=
  replay_split checked64384_64448 checked64448_64512

private theorem checked64256_64512 : ∀ i, 64256 ≤ i → i < 64512 → checkLeaf grouped i = true :=
  replay_split checked64256_64384 checked64384_64512

private theorem checked64000_64512 : ∀ i, 64000 ≤ i → i < 64512 → checkLeaf grouped i = true :=
  replay_split checked64000_64256 checked64256_64512

theorem checked63488_64512 : ∀ i, 63488 ≤ i → i < 64512 → checkLeaf grouped i = true :=
  replay_split checked63488_64000 checked64000_64512

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves63488
