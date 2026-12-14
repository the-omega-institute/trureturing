/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents24576
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Incidents/Block01/Incidents24576.checked24576_26624
   digest: Check incidents24576 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents24576

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked24576_24640 : ∀ i, 24576 ≤ i → i < 24640 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24576) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked24640_24704 : ∀ i, 24640 ≤ i → i < 24704 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24640) (count := 64) rfl

private theorem checked24576_24704 : ∀ i, 24576 ≤ i → i < 24704 → checkIncident grouped i = true :=
  replay_split checked24576_24640 checked24640_24704

set_option maxHeartbeats 600000 in
private theorem checked24704_24768 : ∀ i, 24704 ≤ i → i < 24768 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24704) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked24768_24832 : ∀ i, 24768 ≤ i → i < 24832 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24768) (count := 64) rfl

private theorem checked24704_24832 : ∀ i, 24704 ≤ i → i < 24832 → checkIncident grouped i = true :=
  replay_split checked24704_24768 checked24768_24832

private theorem checked24576_24832 : ∀ i, 24576 ≤ i → i < 24832 → checkIncident grouped i = true :=
  replay_split checked24576_24704 checked24704_24832

set_option maxHeartbeats 600000 in
private theorem checked24832_24896 : ∀ i, 24832 ≤ i → i < 24896 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24832) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked24896_24960 : ∀ i, 24896 ≤ i → i < 24960 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24896) (count := 64) rfl

private theorem checked24832_24960 : ∀ i, 24832 ≤ i → i < 24960 → checkIncident grouped i = true :=
  replay_split checked24832_24896 checked24896_24960

set_option maxHeartbeats 600000 in
private theorem checked24960_25024 : ∀ i, 24960 ≤ i → i < 25024 → checkIncident grouped i = true :=
  checkBlock_sound (start := 24960) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked25024_25088 : ∀ i, 25024 ≤ i → i < 25088 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25024) (count := 64) rfl

private theorem checked24960_25088 : ∀ i, 24960 ≤ i → i < 25088 → checkIncident grouped i = true :=
  replay_split checked24960_25024 checked25024_25088

private theorem checked24832_25088 : ∀ i, 24832 ≤ i → i < 25088 → checkIncident grouped i = true :=
  replay_split checked24832_24960 checked24960_25088

private theorem checked24576_25088 : ∀ i, 24576 ≤ i → i < 25088 → checkIncident grouped i = true :=
  replay_split checked24576_24832 checked24832_25088

set_option maxHeartbeats 600000 in
private theorem checked25088_25152 : ∀ i, 25088 ≤ i → i < 25152 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25088) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked25152_25216 : ∀ i, 25152 ≤ i → i < 25216 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25152) (count := 64) rfl

private theorem checked25088_25216 : ∀ i, 25088 ≤ i → i < 25216 → checkIncident grouped i = true :=
  replay_split checked25088_25152 checked25152_25216

set_option maxHeartbeats 600000 in
private theorem checked25216_25280 : ∀ i, 25216 ≤ i → i < 25280 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25216) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked25280_25344 : ∀ i, 25280 ≤ i → i < 25344 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25280) (count := 64) rfl

private theorem checked25216_25344 : ∀ i, 25216 ≤ i → i < 25344 → checkIncident grouped i = true :=
  replay_split checked25216_25280 checked25280_25344

private theorem checked25088_25344 : ∀ i, 25088 ≤ i → i < 25344 → checkIncident grouped i = true :=
  replay_split checked25088_25216 checked25216_25344

set_option maxHeartbeats 600000 in
private theorem checked25344_25408 : ∀ i, 25344 ≤ i → i < 25408 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25344) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked25408_25472 : ∀ i, 25408 ≤ i → i < 25472 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25408) (count := 64) rfl

private theorem checked25344_25472 : ∀ i, 25344 ≤ i → i < 25472 → checkIncident grouped i = true :=
  replay_split checked25344_25408 checked25408_25472

set_option maxHeartbeats 600000 in
private theorem checked25472_25536 : ∀ i, 25472 ≤ i → i < 25536 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25472) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked25536_25600 : ∀ i, 25536 ≤ i → i < 25600 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25536) (count := 64) rfl

private theorem checked25472_25600 : ∀ i, 25472 ≤ i → i < 25600 → checkIncident grouped i = true :=
  replay_split checked25472_25536 checked25536_25600

private theorem checked25344_25600 : ∀ i, 25344 ≤ i → i < 25600 → checkIncident grouped i = true :=
  replay_split checked25344_25472 checked25472_25600

private theorem checked25088_25600 : ∀ i, 25088 ≤ i → i < 25600 → checkIncident grouped i = true :=
  replay_split checked25088_25344 checked25344_25600

private theorem checked24576_25600 : ∀ i, 24576 ≤ i → i < 25600 → checkIncident grouped i = true :=
  replay_split checked24576_25088 checked25088_25600

set_option maxHeartbeats 600000 in
private theorem checked25600_25664 : ∀ i, 25600 ≤ i → i < 25664 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25600) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked25664_25728 : ∀ i, 25664 ≤ i → i < 25728 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25664) (count := 64) rfl

private theorem checked25600_25728 : ∀ i, 25600 ≤ i → i < 25728 → checkIncident grouped i = true :=
  replay_split checked25600_25664 checked25664_25728

set_option maxHeartbeats 600000 in
private theorem checked25728_25792 : ∀ i, 25728 ≤ i → i < 25792 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25728) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked25792_25856 : ∀ i, 25792 ≤ i → i < 25856 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25792) (count := 64) rfl

private theorem checked25728_25856 : ∀ i, 25728 ≤ i → i < 25856 → checkIncident grouped i = true :=
  replay_split checked25728_25792 checked25792_25856

private theorem checked25600_25856 : ∀ i, 25600 ≤ i → i < 25856 → checkIncident grouped i = true :=
  replay_split checked25600_25728 checked25728_25856

set_option maxHeartbeats 600000 in
private theorem checked25856_25920 : ∀ i, 25856 ≤ i → i < 25920 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25856) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked25920_25984 : ∀ i, 25920 ≤ i → i < 25984 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25920) (count := 64) rfl

private theorem checked25856_25984 : ∀ i, 25856 ≤ i → i < 25984 → checkIncident grouped i = true :=
  replay_split checked25856_25920 checked25920_25984

set_option maxHeartbeats 600000 in
private theorem checked25984_26048 : ∀ i, 25984 ≤ i → i < 26048 → checkIncident grouped i = true :=
  checkBlock_sound (start := 25984) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26048_26112 : ∀ i, 26048 ≤ i → i < 26112 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26048) (count := 64) rfl

private theorem checked25984_26112 : ∀ i, 25984 ≤ i → i < 26112 → checkIncident grouped i = true :=
  replay_split checked25984_26048 checked26048_26112

private theorem checked25856_26112 : ∀ i, 25856 ≤ i → i < 26112 → checkIncident grouped i = true :=
  replay_split checked25856_25984 checked25984_26112

private theorem checked25600_26112 : ∀ i, 25600 ≤ i → i < 26112 → checkIncident grouped i = true :=
  replay_split checked25600_25856 checked25856_26112

set_option maxHeartbeats 600000 in
private theorem checked26112_26176 : ∀ i, 26112 ≤ i → i < 26176 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26112) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26176_26240 : ∀ i, 26176 ≤ i → i < 26240 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26176) (count := 64) rfl

private theorem checked26112_26240 : ∀ i, 26112 ≤ i → i < 26240 → checkIncident grouped i = true :=
  replay_split checked26112_26176 checked26176_26240

set_option maxHeartbeats 600000 in
private theorem checked26240_26304 : ∀ i, 26240 ≤ i → i < 26304 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26240) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26304_26368 : ∀ i, 26304 ≤ i → i < 26368 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26304) (count := 64) rfl

private theorem checked26240_26368 : ∀ i, 26240 ≤ i → i < 26368 → checkIncident grouped i = true :=
  replay_split checked26240_26304 checked26304_26368

private theorem checked26112_26368 : ∀ i, 26112 ≤ i → i < 26368 → checkIncident grouped i = true :=
  replay_split checked26112_26240 checked26240_26368

set_option maxHeartbeats 600000 in
private theorem checked26368_26432 : ∀ i, 26368 ≤ i → i < 26432 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26368) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26432_26496 : ∀ i, 26432 ≤ i → i < 26496 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26432) (count := 64) rfl

private theorem checked26368_26496 : ∀ i, 26368 ≤ i → i < 26496 → checkIncident grouped i = true :=
  replay_split checked26368_26432 checked26432_26496

set_option maxHeartbeats 600000 in
private theorem checked26496_26560 : ∀ i, 26496 ≤ i → i < 26560 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26496) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26560_26624 : ∀ i, 26560 ≤ i → i < 26624 → checkIncident grouped i = true :=
  checkBlock_sound (start := 26560) (count := 64) rfl

private theorem checked26496_26624 : ∀ i, 26496 ≤ i → i < 26624 → checkIncident grouped i = true :=
  replay_split checked26496_26560 checked26560_26624

private theorem checked26368_26624 : ∀ i, 26368 ≤ i → i < 26624 → checkIncident grouped i = true :=
  replay_split checked26368_26496 checked26496_26624

private theorem checked26112_26624 : ∀ i, 26112 ≤ i → i < 26624 → checkIncident grouped i = true :=
  replay_split checked26112_26368 checked26368_26624

private theorem checked25600_26624 : ∀ i, 25600 ≤ i → i < 26624 → checkIncident grouped i = true :=
  replay_split checked25600_26112 checked26112_26624

theorem checked24576_26624 : ∀ i, 24576 ≤ i → i < 26624 → checkIncident grouped i = true :=
  replay_split checked24576_25600 checked25600_26624

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Incidents24576
