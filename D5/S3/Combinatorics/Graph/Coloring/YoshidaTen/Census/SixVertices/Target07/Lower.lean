/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Lower.lower_bound
   digest: The nine-vertex coloring H?BvVjt avoids EwCW in both colors. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Avoider
namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaRamseyBounds

private def avoidMask : Nat := graph6Mask 9 "H?BvVjt"

private def orderFn : Fin 6 → Fin 6 := ![0, 3, 1, 4, 2, 5]
private def orderInv : Fin 6 → Fin 6 := ![0, 2, 4, 1, 3, 5]
private def order : Equiv.Perm (Fin 6) where
  toFun := orderFn
  invFun := orderInv
  left_inv := by decide
  right_inv := by decide
private def reordered : Edges 6 := fun i => (order (edges i).1, order (edges i).2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem blue_checked : checkAvoider 9 reordered avoidMask false = true := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem red_checked : checkAvoider 9 reordered avoidMask true = true := rfl

theorem lower_bound {m : Nat} (hm : m ≤ 9) : ¬ OrdinaryForces target m :=
  lower_of_reordered_avoider edges_ne order (fun b => by
    cases b
    · exact blue_checked
    · exact red_checked) hm

set_option linter.style.longLine.maxLineLength 222

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07
