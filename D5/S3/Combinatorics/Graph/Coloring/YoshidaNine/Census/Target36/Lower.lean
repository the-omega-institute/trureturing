/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Lower.lower_bound
   digest: Check the eight-vertex avoiding coloring G???F{ for G???^_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness YoshidaRamseyBounds Replay

private def avoidMask : Nat := graph6Mask 8 "G???F{"

private def orderFn : Fin 8 → Fin 8 := ![6, 7, 1, 2, 3, 4, 5, 0]
private def orderInv : Fin 8 → Fin 8 := ![7, 2, 3, 4, 5, 6, 0, 1]
private def order : Equiv.Perm (Fin 8) where
  toFun := orderFn
  invFun := orderInv
  left_inv := by decide
  right_inv := by decide
private def reordered : Edges 8 := fun i => (order (edges i).1, order (edges i).2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem blue_checked : checkAvoider reordered avoidMask false = true := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem red_checked : checkAvoider reordered avoidMask true = true := rfl

theorem lower_bound {m : Nat} (hm : m ≤ 8) :
    ¬ OrdinaryForces (graph edges edges_ne) m :=
  lower_of_reordered_avoider edges_ne order (fun b => by
    cases b
    · exact blue_checked
    · exact red_checked) hm

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 200

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36
