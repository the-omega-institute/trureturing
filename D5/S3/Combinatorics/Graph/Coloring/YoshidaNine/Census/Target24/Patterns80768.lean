/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target24/Patterns80768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target24/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target24/Patterns80768.checked768_789
   digest: Check patterns on eight vertices for F?_ZG. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target24.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target24.Patterns80768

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

set_option maxHeartbeats 500000 in
private theorem checked784_789 : ∀ i, 784 ≤ i → i < 789 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 784) (count := 5) rfl

private theorem checked776_789 : ∀ i, 776 ≤ i → i < 789 → checkPattern8 edges grouped i = true :=
  replay_split checked776_784 checked784_789

theorem checked768_789 :
     ∀ i, 768 ≤ i → i < 789 → checkPattern8 edges grouped i = true :=
  replay_split checked768_776 checked776_789

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 223

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target24.Patterns80768
