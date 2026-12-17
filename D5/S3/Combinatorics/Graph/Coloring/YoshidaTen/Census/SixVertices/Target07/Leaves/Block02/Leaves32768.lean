/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves32768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves32768.checked32768_34816
   digest: Check leaves32768 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves32768

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked32768_32832 : ∀ i, 32768 ≤ i → i < 32832 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32768) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked32832_32896 : ∀ i, 32832 ≤ i → i < 32896 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32832) (count := 64) rfl

private theorem checked32768_32896 : ∀ i, 32768 ≤ i → i < 32896 → checkLeaf grouped i = true :=
  replay_split checked32768_32832 checked32832_32896

set_option maxHeartbeats 600000 in
private theorem checked32896_32960 : ∀ i, 32896 ≤ i → i < 32960 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32896) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked32960_33024 : ∀ i, 32960 ≤ i → i < 33024 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 32960) (count := 64) rfl

private theorem checked32896_33024 : ∀ i, 32896 ≤ i → i < 33024 → checkLeaf grouped i = true :=
  replay_split checked32896_32960 checked32960_33024

private theorem checked32768_33024 : ∀ i, 32768 ≤ i → i < 33024 → checkLeaf grouped i = true :=
  replay_split checked32768_32896 checked32896_33024

set_option maxHeartbeats 600000 in
private theorem checked33024_33088 : ∀ i, 33024 ≤ i → i < 33088 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33024) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked33088_33152 : ∀ i, 33088 ≤ i → i < 33152 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33088) (count := 64) rfl

private theorem checked33024_33152 : ∀ i, 33024 ≤ i → i < 33152 → checkLeaf grouped i = true :=
  replay_split checked33024_33088 checked33088_33152

set_option maxHeartbeats 600000 in
private theorem checked33152_33216 : ∀ i, 33152 ≤ i → i < 33216 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33152) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked33216_33280 : ∀ i, 33216 ≤ i → i < 33280 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33216) (count := 64) rfl

private theorem checked33152_33280 : ∀ i, 33152 ≤ i → i < 33280 → checkLeaf grouped i = true :=
  replay_split checked33152_33216 checked33216_33280

private theorem checked33024_33280 : ∀ i, 33024 ≤ i → i < 33280 → checkLeaf grouped i = true :=
  replay_split checked33024_33152 checked33152_33280

private theorem checked32768_33280 : ∀ i, 32768 ≤ i → i < 33280 → checkLeaf grouped i = true :=
  replay_split checked32768_33024 checked33024_33280

set_option maxHeartbeats 600000 in
private theorem checked33280_33344 : ∀ i, 33280 ≤ i → i < 33344 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33280) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked33344_33408 : ∀ i, 33344 ≤ i → i < 33408 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33344) (count := 64) rfl

private theorem checked33280_33408 : ∀ i, 33280 ≤ i → i < 33408 → checkLeaf grouped i = true :=
  replay_split checked33280_33344 checked33344_33408

set_option maxHeartbeats 600000 in
private theorem checked33408_33472 : ∀ i, 33408 ≤ i → i < 33472 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33408) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked33472_33536 : ∀ i, 33472 ≤ i → i < 33536 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33472) (count := 64) rfl

private theorem checked33408_33536 : ∀ i, 33408 ≤ i → i < 33536 → checkLeaf grouped i = true :=
  replay_split checked33408_33472 checked33472_33536

private theorem checked33280_33536 : ∀ i, 33280 ≤ i → i < 33536 → checkLeaf grouped i = true :=
  replay_split checked33280_33408 checked33408_33536

set_option maxHeartbeats 600000 in
private theorem checked33536_33600 : ∀ i, 33536 ≤ i → i < 33600 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33536) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked33600_33664 : ∀ i, 33600 ≤ i → i < 33664 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33600) (count := 64) rfl

private theorem checked33536_33664 : ∀ i, 33536 ≤ i → i < 33664 → checkLeaf grouped i = true :=
  replay_split checked33536_33600 checked33600_33664

set_option maxHeartbeats 600000 in
private theorem checked33664_33728 : ∀ i, 33664 ≤ i → i < 33728 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33664) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked33728_33792 : ∀ i, 33728 ≤ i → i < 33792 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33728) (count := 64) rfl

private theorem checked33664_33792 : ∀ i, 33664 ≤ i → i < 33792 → checkLeaf grouped i = true :=
  replay_split checked33664_33728 checked33728_33792

private theorem checked33536_33792 : ∀ i, 33536 ≤ i → i < 33792 → checkLeaf grouped i = true :=
  replay_split checked33536_33664 checked33664_33792

private theorem checked33280_33792 : ∀ i, 33280 ≤ i → i < 33792 → checkLeaf grouped i = true :=
  replay_split checked33280_33536 checked33536_33792

private theorem checked32768_33792 : ∀ i, 32768 ≤ i → i < 33792 → checkLeaf grouped i = true :=
  replay_split checked32768_33280 checked33280_33792

set_option maxHeartbeats 600000 in
private theorem checked33792_33856 : ∀ i, 33792 ≤ i → i < 33856 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33792) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked33856_33920 : ∀ i, 33856 ≤ i → i < 33920 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33856) (count := 64) rfl

private theorem checked33792_33920 : ∀ i, 33792 ≤ i → i < 33920 → checkLeaf grouped i = true :=
  replay_split checked33792_33856 checked33856_33920

set_option maxHeartbeats 600000 in
private theorem checked33920_33984 : ∀ i, 33920 ≤ i → i < 33984 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33920) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked33984_34048 : ∀ i, 33984 ≤ i → i < 34048 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 33984) (count := 64) rfl

private theorem checked33920_34048 : ∀ i, 33920 ≤ i → i < 34048 → checkLeaf grouped i = true :=
  replay_split checked33920_33984 checked33984_34048

private theorem checked33792_34048 : ∀ i, 33792 ≤ i → i < 34048 → checkLeaf grouped i = true :=
  replay_split checked33792_33920 checked33920_34048

set_option maxHeartbeats 600000 in
private theorem checked34048_34112 : ∀ i, 34048 ≤ i → i < 34112 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34048) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked34112_34176 : ∀ i, 34112 ≤ i → i < 34176 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34112) (count := 64) rfl

private theorem checked34048_34176 : ∀ i, 34048 ≤ i → i < 34176 → checkLeaf grouped i = true :=
  replay_split checked34048_34112 checked34112_34176

set_option maxHeartbeats 600000 in
private theorem checked34176_34240 : ∀ i, 34176 ≤ i → i < 34240 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34176) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked34240_34304 : ∀ i, 34240 ≤ i → i < 34304 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34240) (count := 64) rfl

private theorem checked34176_34304 : ∀ i, 34176 ≤ i → i < 34304 → checkLeaf grouped i = true :=
  replay_split checked34176_34240 checked34240_34304

private theorem checked34048_34304 : ∀ i, 34048 ≤ i → i < 34304 → checkLeaf grouped i = true :=
  replay_split checked34048_34176 checked34176_34304

private theorem checked33792_34304 : ∀ i, 33792 ≤ i → i < 34304 → checkLeaf grouped i = true :=
  replay_split checked33792_34048 checked34048_34304

set_option maxHeartbeats 600000 in
private theorem checked34304_34368 : ∀ i, 34304 ≤ i → i < 34368 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34304) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked34368_34432 : ∀ i, 34368 ≤ i → i < 34432 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34368) (count := 64) rfl

private theorem checked34304_34432 : ∀ i, 34304 ≤ i → i < 34432 → checkLeaf grouped i = true :=
  replay_split checked34304_34368 checked34368_34432

set_option maxHeartbeats 600000 in
private theorem checked34432_34496 : ∀ i, 34432 ≤ i → i < 34496 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34432) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked34496_34560 : ∀ i, 34496 ≤ i → i < 34560 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34496) (count := 64) rfl

private theorem checked34432_34560 : ∀ i, 34432 ≤ i → i < 34560 → checkLeaf grouped i = true :=
  replay_split checked34432_34496 checked34496_34560

private theorem checked34304_34560 : ∀ i, 34304 ≤ i → i < 34560 → checkLeaf grouped i = true :=
  replay_split checked34304_34432 checked34432_34560

set_option maxHeartbeats 600000 in
private theorem checked34560_34624 : ∀ i, 34560 ≤ i → i < 34624 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34560) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked34624_34688 : ∀ i, 34624 ≤ i → i < 34688 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34624) (count := 64) rfl

private theorem checked34560_34688 : ∀ i, 34560 ≤ i → i < 34688 → checkLeaf grouped i = true :=
  replay_split checked34560_34624 checked34624_34688

set_option maxHeartbeats 600000 in
private theorem checked34688_34752 : ∀ i, 34688 ≤ i → i < 34752 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34688) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked34752_34816 : ∀ i, 34752 ≤ i → i < 34816 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34752) (count := 64) rfl

private theorem checked34688_34816 : ∀ i, 34688 ≤ i → i < 34816 → checkLeaf grouped i = true :=
  replay_split checked34688_34752 checked34752_34816

private theorem checked34560_34816 : ∀ i, 34560 ≤ i → i < 34816 → checkLeaf grouped i = true :=
  replay_split checked34560_34688 checked34688_34816

private theorem checked34304_34816 : ∀ i, 34304 ≤ i → i < 34816 → checkLeaf grouped i = true :=
  replay_split checked34304_34560 checked34560_34816

private theorem checked33792_34816 : ∀ i, 33792 ≤ i → i < 34816 → checkLeaf grouped i = true :=
  replay_split checked33792_34304 checked34304_34816

theorem checked32768_34816 : ∀ i, 32768 ≤ i → i < 34816 → checkLeaf grouped i = true :=
  replay_split checked32768_33792 checked33792_34816

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves32768
