/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block01/Leaves30720
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block01/Leaves30720.checked30720_32768
   digest: Check leaves30720 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves30720

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked30720_30784 : ∀ i, 30720 ≤ i → i < 30784 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30720) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked30784_30848 : ∀ i, 30784 ≤ i → i < 30848 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30784) (count := 64) rfl

private theorem checked30720_30848 : ∀ i, 30720 ≤ i → i < 30848 → checkLeaf grouped i = true :=
  replay_split checked30720_30784 checked30784_30848

set_option maxHeartbeats 600000 in
private theorem checked30848_30912 : ∀ i, 30848 ≤ i → i < 30912 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30848) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked30912_30976 : ∀ i, 30912 ≤ i → i < 30976 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30912) (count := 64) rfl

private theorem checked30848_30976 : ∀ i, 30848 ≤ i → i < 30976 → checkLeaf grouped i = true :=
  replay_split checked30848_30912 checked30912_30976

private theorem checked30720_30976 : ∀ i, 30720 ≤ i → i < 30976 → checkLeaf grouped i = true :=
  replay_split checked30720_30848 checked30848_30976

set_option maxHeartbeats 600000 in
private theorem checked30976_31040 : ∀ i, 30976 ≤ i → i < 31040 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30976) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked31040_31104 : ∀ i, 31040 ≤ i → i < 31104 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31040) (count := 64) rfl

private theorem checked30976_31104 : ∀ i, 30976 ≤ i → i < 31104 → checkLeaf grouped i = true :=
  replay_split checked30976_31040 checked31040_31104

set_option maxHeartbeats 600000 in
private theorem checked31104_31168 : ∀ i, 31104 ≤ i → i < 31168 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31104) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked31168_31232 : ∀ i, 31168 ≤ i → i < 31232 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31168) (count := 64) rfl

private theorem checked31104_31232 : ∀ i, 31104 ≤ i → i < 31232 → checkLeaf grouped i = true :=
  replay_split checked31104_31168 checked31168_31232

private theorem checked30976_31232 : ∀ i, 30976 ≤ i → i < 31232 → checkLeaf grouped i = true :=
  replay_split checked30976_31104 checked31104_31232

private theorem checked30720_31232 : ∀ i, 30720 ≤ i → i < 31232 → checkLeaf grouped i = true :=
  replay_split checked30720_30976 checked30976_31232

set_option maxHeartbeats 600000 in
private theorem checked31232_31296 : ∀ i, 31232 ≤ i → i < 31296 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31232) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked31296_31360 : ∀ i, 31296 ≤ i → i < 31360 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31296) (count := 64) rfl

private theorem checked31232_31360 : ∀ i, 31232 ≤ i → i < 31360 → checkLeaf grouped i = true :=
  replay_split checked31232_31296 checked31296_31360

set_option maxHeartbeats 600000 in
private theorem checked31360_31424 : ∀ i, 31360 ≤ i → i < 31424 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31360) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked31424_31488 : ∀ i, 31424 ≤ i → i < 31488 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31424) (count := 64) rfl

private theorem checked31360_31488 : ∀ i, 31360 ≤ i → i < 31488 → checkLeaf grouped i = true :=
  replay_split checked31360_31424 checked31424_31488

private theorem checked31232_31488 : ∀ i, 31232 ≤ i → i < 31488 → checkLeaf grouped i = true :=
  replay_split checked31232_31360 checked31360_31488

set_option maxHeartbeats 600000 in
private theorem checked31488_31552 : ∀ i, 31488 ≤ i → i < 31552 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31488) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked31552_31616 : ∀ i, 31552 ≤ i → i < 31616 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31552) (count := 64) rfl

private theorem checked31488_31616 : ∀ i, 31488 ≤ i → i < 31616 → checkLeaf grouped i = true :=
  replay_split checked31488_31552 checked31552_31616

set_option maxHeartbeats 600000 in
private theorem checked31616_31680 : ∀ i, 31616 ≤ i → i < 31680 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31616) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked31680_31744 : ∀ i, 31680 ≤ i → i < 31744 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31680) (count := 64) rfl

private theorem checked31616_31744 : ∀ i, 31616 ≤ i → i < 31744 → checkLeaf grouped i = true :=
  replay_split checked31616_31680 checked31680_31744

private theorem checked31488_31744 : ∀ i, 31488 ≤ i → i < 31744 → checkLeaf grouped i = true :=
  replay_split checked31488_31616 checked31616_31744

private theorem checked31232_31744 : ∀ i, 31232 ≤ i → i < 31744 → checkLeaf grouped i = true :=
  replay_split checked31232_31488 checked31488_31744

private theorem checked30720_31744 : ∀ i, 30720 ≤ i → i < 31744 → checkLeaf grouped i = true :=
  replay_split checked30720_31232 checked31232_31744

set_option maxHeartbeats 600000 in
private theorem checked31744_31808 : ∀ i, 31744 ≤ i → i < 31808 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31744) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked31808_31872 : ∀ i, 31808 ≤ i → i < 31872 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31808) (count := 64) rfl

private theorem checked31744_31872 : ∀ i, 31744 ≤ i → i < 31872 → checkLeaf grouped i = true :=
  replay_split checked31744_31808 checked31808_31872

set_option maxHeartbeats 600000 in
private theorem checked31872_31936 : ∀ i, 31872 ≤ i → i < 31936 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31872) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked31936_32000 : ∀ i, 31936 ≤ i → i < 32000 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 31936) (count := 64) rfl

private theorem checked31872_32000 : ∀ i, 31872 ≤ i → i < 32000 → checkLeaf grouped i = true :=
  replay_split checked31872_31936 checked31936_32000

private theorem checked31744_32000 : ∀ i, 31744 ≤ i → i < 32000 → checkLeaf grouped i = true :=
  replay_split checked31744_31872 checked31872_32000

set_option maxHeartbeats 600000 in
private theorem checked32000_32064 : ∀ i, 32000 ≤ i → i < 32064 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32000) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked32064_32128 : ∀ i, 32064 ≤ i → i < 32128 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32064) (count := 64) rfl

private theorem checked32000_32128 : ∀ i, 32000 ≤ i → i < 32128 → checkLeaf grouped i = true :=
  replay_split checked32000_32064 checked32064_32128

set_option maxHeartbeats 600000 in
private theorem checked32128_32192 : ∀ i, 32128 ≤ i → i < 32192 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32128) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked32192_32256 : ∀ i, 32192 ≤ i → i < 32256 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32192) (count := 64) rfl

private theorem checked32128_32256 : ∀ i, 32128 ≤ i → i < 32256 → checkLeaf grouped i = true :=
  replay_split checked32128_32192 checked32192_32256

private theorem checked32000_32256 : ∀ i, 32000 ≤ i → i < 32256 → checkLeaf grouped i = true :=
  replay_split checked32000_32128 checked32128_32256

private theorem checked31744_32256 : ∀ i, 31744 ≤ i → i < 32256 → checkLeaf grouped i = true :=
  replay_split checked31744_32000 checked32000_32256

set_option maxHeartbeats 600000 in
private theorem checked32256_32320 : ∀ i, 32256 ≤ i → i < 32320 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32256) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked32320_32384 : ∀ i, 32320 ≤ i → i < 32384 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32320) (count := 64) rfl

private theorem checked32256_32384 : ∀ i, 32256 ≤ i → i < 32384 → checkLeaf grouped i = true :=
  replay_split checked32256_32320 checked32320_32384

set_option maxHeartbeats 600000 in
private theorem checked32384_32448 : ∀ i, 32384 ≤ i → i < 32448 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32384) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked32448_32512 : ∀ i, 32448 ≤ i → i < 32512 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32448) (count := 64) rfl

private theorem checked32384_32512 : ∀ i, 32384 ≤ i → i < 32512 → checkLeaf grouped i = true :=
  replay_split checked32384_32448 checked32448_32512

private theorem checked32256_32512 : ∀ i, 32256 ≤ i → i < 32512 → checkLeaf grouped i = true :=
  replay_split checked32256_32384 checked32384_32512

set_option maxHeartbeats 600000 in
private theorem checked32512_32576 : ∀ i, 32512 ≤ i → i < 32576 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32512) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked32576_32640 : ∀ i, 32576 ≤ i → i < 32640 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32576) (count := 64) rfl

private theorem checked32512_32640 : ∀ i, 32512 ≤ i → i < 32640 → checkLeaf grouped i = true :=
  replay_split checked32512_32576 checked32576_32640

set_option maxHeartbeats 600000 in
private theorem checked32640_32704 : ∀ i, 32640 ≤ i → i < 32704 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32640) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked32704_32768 : ∀ i, 32704 ≤ i → i < 32768 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32704) (count := 64) rfl

private theorem checked32640_32768 : ∀ i, 32640 ≤ i → i < 32768 → checkLeaf grouped i = true :=
  replay_split checked32640_32704 checked32704_32768

private theorem checked32512_32768 : ∀ i, 32512 ≤ i → i < 32768 → checkLeaf grouped i = true :=
  replay_split checked32512_32640 checked32640_32768

private theorem checked32256_32768 : ∀ i, 32256 ≤ i → i < 32768 → checkLeaf grouped i = true :=
  replay_split checked32256_32512 checked32512_32768

private theorem checked31744_32768 : ∀ i, 31744 ≤ i → i < 32768 → checkLeaf grouped i = true :=
  replay_split checked31744_32256 checked32256_32768

theorem checked30720_32768 : ∀ i, 30720 ≤ i → i < 32768 → checkLeaf grouped i = true :=
  replay_split checked30720_31744 checked31744_32768

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves30720
