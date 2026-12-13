/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target41/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target41.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target41/Lower.lower_bound
   digest: The nine-vertex coloring H???F~~ avoids G?C@MG in both colors. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target41.Data
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.TwinAvoider
namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target41

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaRamseyBounds

private def avoidMask : Nat := graph6Mask 9 "H???F~~"

private def classes : Fin 9 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0, 1, 1]
private def capacity : Fin 2 → Nat := ![7, 2]
private def color : Fin 2 → Fin 2 → Bool := ![![false, true], ![true, true]]

private theorem sizes : ∀ c, classCount classes c = capacity c := by decide

private theorem colors : ∀ a b : Fin 9, a ≠ b →
    packedColoring 9 avoidMask s(a,b) = color (classes a) (classes b) := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem blue_checked : ∀ f : Fin 8 → Fin 2,
    ¬ ClassPlacement edges capacity color false f := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem red_checked : ∀ f : Fin 8 → Fin 2,
    ¬ ClassPlacement edges capacity color true f := by decide

private theorem avoider_noMono (f : Fin 8 ↪ Fin 9) (b : Bool) :
    ¬ ∀ i, packedColoring 9 avoidMask (placed edges f i) = b := by
  cases b
  · exact twin_avoider_sound edges_ne classes capacity color sizes colors blue_checked f
  · exact twin_avoider_sound edges_ne classes capacity color sizes colors red_checked f

theorem lower_bound {m : Nat} (hm : m ≤ 9) : ¬ OrdinaryForces target m :=
  lower_of_avoider edges_ne (packedColoring 9 avoidMask) avoider_noMono hm

set_option linter.style.longLine.maxLineLength 226

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target41
