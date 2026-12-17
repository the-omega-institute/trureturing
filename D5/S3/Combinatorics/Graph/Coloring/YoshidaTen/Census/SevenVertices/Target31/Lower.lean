/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Lower.lower_bound
   digest: The nine-vertex coloring H?zVf_{ avoids F??Ng in both colors. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Data
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Avoider
namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaRamseyBounds

private def avoidMask : Nat := graph6Mask 9 "H?zVf_{"

private def orderFn : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 0]
private def orderInv : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
private def order : Equiv.Perm (Fin 7) where
  toFun := orderFn
  invFun := orderInv
  left_inv := by decide
  right_inv := by decide
private def reordered : Edges 7 := fun i => (order (edges i).1, order (edges i).2)
private def replayEdges : Edges 7 := ![(1, 6), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)]
private theorem reordered_eq : reordered = replayEdges := by
  funext i
  revert i
  decide

private theorem avoidMask_eq : avoidMask = 16138087872 := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem blue_checked : checkAvoider 9 reordered avoidMask false = true := by
  rw [reordered_eq, avoidMask_eq]
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem red_checked : checkAvoider 9 reordered avoidMask true = true := by
  rw [reordered_eq, avoidMask_eq]
  rfl

theorem lower_bound {m : Nat} (hm : m ≤ 9) : ¬ OrdinaryForces target m :=
  lower_of_reordered_avoider edges_ne order (fun b => by
    cases b
    · exact blue_checked
    · exact red_checked) hm

set_option linter.style.longLine.maxLineLength 226

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31
