/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns95632
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns95632

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked5632_5640 : ∀ i, 5632 ≤ i → i < 5640 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5632) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5640_5648 : ∀ i, 5640 ≤ i → i < 5648 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5640) (count := 8) rfl

private theorem checked5632_5648 : ∀ i, 5632 ≤ i → i < 5648 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5632_5640 checked5640_5648

set_option maxHeartbeats 1000000 in
private theorem checked5648_5656 : ∀ i, 5648 ≤ i → i < 5656 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5648) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5656_5664 : ∀ i, 5656 ≤ i → i < 5664 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5656) (count := 8) rfl

private theorem checked5648_5664 : ∀ i, 5648 ≤ i → i < 5664 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5648_5656 checked5656_5664

private theorem checked5632_5664 : ∀ i, 5632 ≤ i → i < 5664 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5632_5648 checked5648_5664

set_option maxHeartbeats 1000000 in
private theorem checked5664_5672 : ∀ i, 5664 ≤ i → i < 5672 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5664) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5672_5680 : ∀ i, 5672 ≤ i → i < 5680 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5672) (count := 8) rfl

private theorem checked5664_5680 : ∀ i, 5664 ≤ i → i < 5680 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5664_5672 checked5672_5680

set_option maxHeartbeats 1000000 in
private theorem checked5680_5688 : ∀ i, 5680 ≤ i → i < 5688 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5680) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5688_5696 : ∀ i, 5688 ≤ i → i < 5696 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5688) (count := 8) rfl

private theorem checked5680_5696 : ∀ i, 5680 ≤ i → i < 5696 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5680_5688 checked5688_5696

private theorem checked5664_5696 : ∀ i, 5664 ≤ i → i < 5696 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5664_5680 checked5680_5696

private theorem checked5632_5696 : ∀ i, 5632 ≤ i → i < 5696 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5632_5664 checked5664_5696

set_option maxHeartbeats 1000000 in
private theorem checked5696_5704 : ∀ i, 5696 ≤ i → i < 5704 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5696) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5704_5712 : ∀ i, 5704 ≤ i → i < 5712 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5704) (count := 8) rfl

private theorem checked5696_5712 : ∀ i, 5696 ≤ i → i < 5712 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5696_5704 checked5704_5712

set_option maxHeartbeats 1000000 in
private theorem checked5712_5720 : ∀ i, 5712 ≤ i → i < 5720 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5712) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5720_5728 : ∀ i, 5720 ≤ i → i < 5728 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5720) (count := 8) rfl

private theorem checked5712_5728 : ∀ i, 5712 ≤ i → i < 5728 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5712_5720 checked5720_5728

private theorem checked5696_5728 : ∀ i, 5696 ≤ i → i < 5728 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5696_5712 checked5712_5728

set_option maxHeartbeats 1000000 in
private theorem checked5728_5736 : ∀ i, 5728 ≤ i → i < 5736 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5728) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5736_5744 : ∀ i, 5736 ≤ i → i < 5744 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5736) (count := 8) rfl

private theorem checked5728_5744 : ∀ i, 5728 ≤ i → i < 5744 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5728_5736 checked5736_5744

set_option maxHeartbeats 1000000 in
private theorem checked5744_5752 : ∀ i, 5744 ≤ i → i < 5752 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5744) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5752_5760 : ∀ i, 5752 ≤ i → i < 5760 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5752) (count := 8) rfl

private theorem checked5744_5760 : ∀ i, 5744 ≤ i → i < 5760 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5744_5752 checked5752_5760

private theorem checked5728_5760 : ∀ i, 5728 ≤ i → i < 5760 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5728_5744 checked5744_5760

private theorem checked5696_5760 : ∀ i, 5696 ≤ i → i < 5760 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5696_5728 checked5728_5760

private theorem checked5632_5760 : ∀ i, 5632 ≤ i → i < 5760 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5632_5696 checked5696_5760

set_option maxHeartbeats 1000000 in
private theorem checked5760_5768 : ∀ i, 5760 ≤ i → i < 5768 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5760) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5768_5776 : ∀ i, 5768 ≤ i → i < 5776 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5768) (count := 8) rfl

private theorem checked5760_5776 : ∀ i, 5760 ≤ i → i < 5776 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5760_5768 checked5768_5776

set_option maxHeartbeats 1000000 in
private theorem checked5776_5784 : ∀ i, 5776 ≤ i → i < 5784 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5776) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5784_5792 : ∀ i, 5784 ≤ i → i < 5792 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5784) (count := 8) rfl

private theorem checked5776_5792 : ∀ i, 5776 ≤ i → i < 5792 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5776_5784 checked5784_5792

private theorem checked5760_5792 : ∀ i, 5760 ≤ i → i < 5792 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5760_5776 checked5776_5792

set_option maxHeartbeats 1000000 in
private theorem checked5792_5800 : ∀ i, 5792 ≤ i → i < 5800 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5792) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5800_5808 : ∀ i, 5800 ≤ i → i < 5808 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5800) (count := 8) rfl

private theorem checked5792_5808 : ∀ i, 5792 ≤ i → i < 5808 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5792_5800 checked5800_5808

set_option maxHeartbeats 1000000 in
private theorem checked5808_5816 : ∀ i, 5808 ≤ i → i < 5816 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5808) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5816_5824 : ∀ i, 5816 ≤ i → i < 5824 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5816) (count := 8) rfl

private theorem checked5808_5824 : ∀ i, 5808 ≤ i → i < 5824 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5808_5816 checked5816_5824

private theorem checked5792_5824 : ∀ i, 5792 ≤ i → i < 5824 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5792_5808 checked5808_5824

private theorem checked5760_5824 : ∀ i, 5760 ≤ i → i < 5824 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5760_5792 checked5792_5824

set_option maxHeartbeats 1000000 in
private theorem checked5824_5832 : ∀ i, 5824 ≤ i → i < 5832 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5824) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5832_5840 : ∀ i, 5832 ≤ i → i < 5840 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5832) (count := 8) rfl

private theorem checked5824_5840 : ∀ i, 5824 ≤ i → i < 5840 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5824_5832 checked5832_5840

set_option maxHeartbeats 1000000 in
private theorem checked5840_5848 : ∀ i, 5840 ≤ i → i < 5848 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5840) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5848_5856 : ∀ i, 5848 ≤ i → i < 5856 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5848) (count := 8) rfl

private theorem checked5840_5856 : ∀ i, 5840 ≤ i → i < 5856 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5840_5848 checked5848_5856

private theorem checked5824_5856 : ∀ i, 5824 ≤ i → i < 5856 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5824_5840 checked5840_5856

set_option maxHeartbeats 1000000 in
private theorem checked5856_5864 : ∀ i, 5856 ≤ i → i < 5864 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5856) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5864_5872 : ∀ i, 5864 ≤ i → i < 5872 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5864) (count := 8) rfl

private theorem checked5856_5872 : ∀ i, 5856 ≤ i → i < 5872 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5856_5864 checked5864_5872

set_option maxHeartbeats 1000000 in
private theorem checked5872_5880 : ∀ i, 5872 ≤ i → i < 5880 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5872) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5880_5888 : ∀ i, 5880 ≤ i → i < 5888 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5880) (count := 8) rfl

private theorem checked5872_5888 : ∀ i, 5872 ≤ i → i < 5888 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5872_5880 checked5880_5888

private theorem checked5856_5888 : ∀ i, 5856 ≤ i → i < 5888 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5856_5872 checked5872_5888

private theorem checked5824_5888 : ∀ i, 5824 ≤ i → i < 5888 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5824_5856 checked5856_5888

private theorem checked5760_5888 : ∀ i, 5760 ≤ i → i < 5888 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5760_5824 checked5824_5888

theorem checked5632_5888 : ∀ i, 5632 ≤ i → i < 5888 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5632_5760 checked5760_5888

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns95632
