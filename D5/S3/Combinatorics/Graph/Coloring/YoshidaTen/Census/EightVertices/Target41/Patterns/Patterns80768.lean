/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target41/Patterns/Patterns80768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target41/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target41/Patterns/Patterns80768.checked768_847
   digest: Check patterns80768 in the prefix replay for G?C@MG. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target41.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target41.Patterns80768

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
private theorem checked768_776 : ∀ i, 768 ≤ i → i < 776 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 768) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked776_784 : ∀ i, 776 ≤ i → i < 784 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 776) (count := 8) rfl

private theorem checked768_784 : ∀ i, 768 ≤ i → i < 784 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked768_776 checked776_784

set_option maxHeartbeats 800000 in
private theorem checked784_792 : ∀ i, 784 ≤ i → i < 792 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 784) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked792_800 : ∀ i, 792 ≤ i → i < 800 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 792) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked800_808 : ∀ i, 800 ≤ i → i < 808 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 800) (count := 8) rfl

private theorem checked792_808 : ∀ i, 792 ≤ i → i < 808 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked792_800 checked800_808

private theorem checked784_808 : ∀ i, 784 ≤ i → i < 808 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked784_792 checked792_808

private theorem checked768_808 : ∀ i, 768 ≤ i → i < 808 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked768_784 checked784_808

set_option maxHeartbeats 800000 in
private theorem checked808_816 : ∀ i, 808 ≤ i → i < 816 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 808) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked816_824 : ∀ i, 816 ≤ i → i < 824 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 816) (count := 8) rfl

private theorem checked808_824 : ∀ i, 808 ≤ i → i < 824 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked808_816 checked816_824

set_option maxHeartbeats 800000 in
private theorem checked824_832 : ∀ i, 824 ≤ i → i < 832 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 824) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked832_840 : ∀ i, 832 ≤ i → i < 840 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 832) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked840_847 : ∀ i, 840 ≤ i → i < 847 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 840) (count := 7) rfl

private theorem checked832_847 : ∀ i, 832 ≤ i → i < 847 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked832_840 checked840_847

private theorem checked824_847 : ∀ i, 824 ≤ i → i < 847 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked824_832 checked832_847

private theorem checked808_847 : ∀ i, 808 ≤ i → i < 847 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked808_824 checked824_847

theorem checked768_847 : ∀ i, 768 ≤ i → i < 847 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked768_808 checked808_847

set_option linter.style.longLine.maxLineLength 257

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target41.Patterns80768
