/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target22/Patterns80768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target22/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target22/Patterns80768.checked768_807
   digest: Check patterns on eight vertices for F?G]_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target22.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target22.Patterns80768

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 500000 in
private theorem checked768_776 : ∀ i, 768 ≤ i → i < 776 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 768) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked776_784 : ∀ i, 776 ≤ i → i < 784 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 776) (count := 8) rfl

private theorem checked768_784 : ∀ i, 768 ≤ i → i < 784 → checkPattern8 edges grouped i = true :=
  replay_split checked768_776 checked776_784

set_option maxHeartbeats 500000 in
private theorem checked784_792 : ∀ i, 784 ≤ i → i < 792 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 784) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked792_800 : ∀ i, 792 ≤ i → i < 800 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 792) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked800_807 : ∀ i, 800 ≤ i → i < 807 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 800) (count := 7) rfl

private theorem checked792_807 : ∀ i, 792 ≤ i → i < 807 → checkPattern8 edges grouped i = true :=
  replay_split checked792_800 checked800_807

private theorem checked784_807 : ∀ i, 784 ≤ i → i < 807 → checkPattern8 edges grouped i = true :=
  replay_split checked784_792 checked792_807

theorem checked768_807 :
     ∀ i, 768 ≤ i → i < 807 → checkPattern8 edges grouped i = true :=
  replay_split checked768_784 checked784_807

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 223

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target22.Patterns80768
