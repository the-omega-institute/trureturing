/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves55296
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves55296.checked55296_57344
   digest: Check leaves55296 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves55296

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked55296_55360 : ∀ i, 55296 ≤ i → i < 55360 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55296) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked55360_55424 : ∀ i, 55360 ≤ i → i < 55424 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55360) (count := 64) rfl

private theorem checked55296_55424 : ∀ i, 55296 ≤ i → i < 55424 → checkLeaf grouped i = true :=
  replay_split checked55296_55360 checked55360_55424

set_option maxHeartbeats 600000 in
private theorem checked55424_55488 : ∀ i, 55424 ≤ i → i < 55488 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55424) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked55488_55552 : ∀ i, 55488 ≤ i → i < 55552 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55488) (count := 64) rfl

private theorem checked55424_55552 : ∀ i, 55424 ≤ i → i < 55552 → checkLeaf grouped i = true :=
  replay_split checked55424_55488 checked55488_55552

private theorem checked55296_55552 : ∀ i, 55296 ≤ i → i < 55552 → checkLeaf grouped i = true :=
  replay_split checked55296_55424 checked55424_55552

set_option maxHeartbeats 600000 in
private theorem checked55552_55616 : ∀ i, 55552 ≤ i → i < 55616 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55552) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked55616_55680 : ∀ i, 55616 ≤ i → i < 55680 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55616) (count := 64) rfl

private theorem checked55552_55680 : ∀ i, 55552 ≤ i → i < 55680 → checkLeaf grouped i = true :=
  replay_split checked55552_55616 checked55616_55680

set_option maxHeartbeats 600000 in
private theorem checked55680_55744 : ∀ i, 55680 ≤ i → i < 55744 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55680) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked55744_55808 : ∀ i, 55744 ≤ i → i < 55808 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55744) (count := 64) rfl

private theorem checked55680_55808 : ∀ i, 55680 ≤ i → i < 55808 → checkLeaf grouped i = true :=
  replay_split checked55680_55744 checked55744_55808

private theorem checked55552_55808 : ∀ i, 55552 ≤ i → i < 55808 → checkLeaf grouped i = true :=
  replay_split checked55552_55680 checked55680_55808

private theorem checked55296_55808 : ∀ i, 55296 ≤ i → i < 55808 → checkLeaf grouped i = true :=
  replay_split checked55296_55552 checked55552_55808

set_option maxHeartbeats 600000 in
private theorem checked55808_55872 : ∀ i, 55808 ≤ i → i < 55872 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55808) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked55872_55936 : ∀ i, 55872 ≤ i → i < 55936 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55872) (count := 64) rfl

private theorem checked55808_55936 : ∀ i, 55808 ≤ i → i < 55936 → checkLeaf grouped i = true :=
  replay_split checked55808_55872 checked55872_55936

set_option maxHeartbeats 600000 in
private theorem checked55936_56000 : ∀ i, 55936 ≤ i → i < 56000 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 55936) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked56000_56064 : ∀ i, 56000 ≤ i → i < 56064 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56000) (count := 64) rfl

private theorem checked55936_56064 : ∀ i, 55936 ≤ i → i < 56064 → checkLeaf grouped i = true :=
  replay_split checked55936_56000 checked56000_56064

private theorem checked55808_56064 : ∀ i, 55808 ≤ i → i < 56064 → checkLeaf grouped i = true :=
  replay_split checked55808_55936 checked55936_56064

set_option maxHeartbeats 600000 in
private theorem checked56064_56128 : ∀ i, 56064 ≤ i → i < 56128 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56064) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked56128_56192 : ∀ i, 56128 ≤ i → i < 56192 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56128) (count := 64) rfl

private theorem checked56064_56192 : ∀ i, 56064 ≤ i → i < 56192 → checkLeaf grouped i = true :=
  replay_split checked56064_56128 checked56128_56192

set_option maxHeartbeats 600000 in
private theorem checked56192_56256 : ∀ i, 56192 ≤ i → i < 56256 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56192) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked56256_56320 : ∀ i, 56256 ≤ i → i < 56320 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56256) (count := 64) rfl

private theorem checked56192_56320 : ∀ i, 56192 ≤ i → i < 56320 → checkLeaf grouped i = true :=
  replay_split checked56192_56256 checked56256_56320

private theorem checked56064_56320 : ∀ i, 56064 ≤ i → i < 56320 → checkLeaf grouped i = true :=
  replay_split checked56064_56192 checked56192_56320

private theorem checked55808_56320 : ∀ i, 55808 ≤ i → i < 56320 → checkLeaf grouped i = true :=
  replay_split checked55808_56064 checked56064_56320

private theorem checked55296_56320 : ∀ i, 55296 ≤ i → i < 56320 → checkLeaf grouped i = true :=
  replay_split checked55296_55808 checked55808_56320

set_option maxHeartbeats 600000 in
private theorem checked56320_56384 : ∀ i, 56320 ≤ i → i < 56384 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56320) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked56384_56448 : ∀ i, 56384 ≤ i → i < 56448 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56384) (count := 64) rfl

private theorem checked56320_56448 : ∀ i, 56320 ≤ i → i < 56448 → checkLeaf grouped i = true :=
  replay_split checked56320_56384 checked56384_56448

set_option maxHeartbeats 600000 in
private theorem checked56448_56512 : ∀ i, 56448 ≤ i → i < 56512 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56448) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked56512_56576 : ∀ i, 56512 ≤ i → i < 56576 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56512) (count := 64) rfl

private theorem checked56448_56576 : ∀ i, 56448 ≤ i → i < 56576 → checkLeaf grouped i = true :=
  replay_split checked56448_56512 checked56512_56576

private theorem checked56320_56576 : ∀ i, 56320 ≤ i → i < 56576 → checkLeaf grouped i = true :=
  replay_split checked56320_56448 checked56448_56576

set_option maxHeartbeats 600000 in
private theorem checked56576_56640 : ∀ i, 56576 ≤ i → i < 56640 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56576) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked56640_56704 : ∀ i, 56640 ≤ i → i < 56704 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56640) (count := 64) rfl

private theorem checked56576_56704 : ∀ i, 56576 ≤ i → i < 56704 → checkLeaf grouped i = true :=
  replay_split checked56576_56640 checked56640_56704

set_option maxHeartbeats 600000 in
private theorem checked56704_56768 : ∀ i, 56704 ≤ i → i < 56768 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56704) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked56768_56832 : ∀ i, 56768 ≤ i → i < 56832 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56768) (count := 64) rfl

private theorem checked56704_56832 : ∀ i, 56704 ≤ i → i < 56832 → checkLeaf grouped i = true :=
  replay_split checked56704_56768 checked56768_56832

private theorem checked56576_56832 : ∀ i, 56576 ≤ i → i < 56832 → checkLeaf grouped i = true :=
  replay_split checked56576_56704 checked56704_56832

private theorem checked56320_56832 : ∀ i, 56320 ≤ i → i < 56832 → checkLeaf grouped i = true :=
  replay_split checked56320_56576 checked56576_56832

set_option maxHeartbeats 600000 in
private theorem checked56832_56896 : ∀ i, 56832 ≤ i → i < 56896 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56832) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked56896_56960 : ∀ i, 56896 ≤ i → i < 56960 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56896) (count := 64) rfl

private theorem checked56832_56960 : ∀ i, 56832 ≤ i → i < 56960 → checkLeaf grouped i = true :=
  replay_split checked56832_56896 checked56896_56960

set_option maxHeartbeats 600000 in
private theorem checked56960_57024 : ∀ i, 56960 ≤ i → i < 57024 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 56960) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked57024_57088 : ∀ i, 57024 ≤ i → i < 57088 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57024) (count := 64) rfl

private theorem checked56960_57088 : ∀ i, 56960 ≤ i → i < 57088 → checkLeaf grouped i = true :=
  replay_split checked56960_57024 checked57024_57088

private theorem checked56832_57088 : ∀ i, 56832 ≤ i → i < 57088 → checkLeaf grouped i = true :=
  replay_split checked56832_56960 checked56960_57088

set_option maxHeartbeats 600000 in
private theorem checked57088_57152 : ∀ i, 57088 ≤ i → i < 57152 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57088) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked57152_57216 : ∀ i, 57152 ≤ i → i < 57216 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57152) (count := 64) rfl

private theorem checked57088_57216 : ∀ i, 57088 ≤ i → i < 57216 → checkLeaf grouped i = true :=
  replay_split checked57088_57152 checked57152_57216

set_option maxHeartbeats 600000 in
private theorem checked57216_57280 : ∀ i, 57216 ≤ i → i < 57280 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57216) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked57280_57344 : ∀ i, 57280 ≤ i → i < 57344 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57280) (count := 64) rfl

private theorem checked57216_57344 : ∀ i, 57216 ≤ i → i < 57344 → checkLeaf grouped i = true :=
  replay_split checked57216_57280 checked57280_57344

private theorem checked57088_57344 : ∀ i, 57088 ≤ i → i < 57344 → checkLeaf grouped i = true :=
  replay_split checked57088_57216 checked57216_57344

private theorem checked56832_57344 : ∀ i, 56832 ≤ i → i < 57344 → checkLeaf grouped i = true :=
  replay_split checked56832_57088 checked57088_57344

private theorem checked56320_57344 : ∀ i, 56320 ≤ i → i < 57344 → checkLeaf grouped i = true :=
  replay_split checked56320_56832 checked56832_57344

theorem checked55296_57344 : ∀ i, 55296 ≤ i → i < 57344 → checkLeaf grouped i = true :=
  replay_split checked55296_56320 checked56320_57344

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves55296
