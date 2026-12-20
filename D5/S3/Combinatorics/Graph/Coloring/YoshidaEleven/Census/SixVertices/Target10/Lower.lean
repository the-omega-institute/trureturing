/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Lower.lower_bound
   digest: Check an ordinary ten-vertex avoider for E@ow. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target10.Data
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Avoider

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target10

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaRamseyBounds

private def avoidMask : Nat := graph6Mask 10 "I~{?GKF@w"

private def orderFn : Fin 6 → Fin 6 := ![2, 4, 5, 3, 0, 1]
private def orderInv : Fin 6 → Fin 6 := ![4, 5, 0, 3, 1, 2]
private def order : Equiv.Perm (Fin 6) where
  toFun := orderFn
  invFun := orderInv
  left_inv := by decide
  right_inv := by decide

private def reordered : Edges 6 := ![(2, 3), (4, 0), (5, 0), (2, 1), (3, 1), (0, 1)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem checked (b : Bool) : checkAvoider 10 reordered avoidMask b = true := by
  cases b <;> rfl

theorem lower_bound {m : Nat} (hm : m ≤ 10) : ¬ OrdinaryForces target m :=
  lower_of_reordered_avoider edges_ne order checked hm

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target10
