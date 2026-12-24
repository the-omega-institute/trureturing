/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges.census_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Lower.lower_bound
   digest: Replay the ordinary twelve-vertex avoider in both colors. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Target
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.TwinAvoider
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Replay

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges

open D5.S3.Combinatorics.Graph.Coloring
open YoshidaSeven.ChainWitness YoshidaCycleProbe YoshidaTen YoshidaTargetRamsey YoshidaRamseyBounds

private def avoidMask : Nat := graph6Mask 12 "K~~~~{??????"

private def classes (a : Fin 12) : Fin 2 := if a.val < 8 then 0 else 1
private def capacity : Fin 2 → Nat := ![8, 4]
private def color (a b : Fin 2) : Bool := decide (a = 0 ∧ b = 0)

private theorem sizes : ∀ c, classCount classes c = capacity c := by decide

private theorem colors : ∀ a b : Fin 12, a ≠ b →
    packedColoring 12 avoidMask s(a,b) = color (classes a) (classes b) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rejects (b : Bool) :
    ∀ i < 512, rejectsClass edges capacity color b i = true := by
  intro i hi
  cases b
  · exact checkBlock_sound (f := rejectsClass edges capacity color false)
      (start := 0) (count := 512) rfl i (Nat.zero_le _) hi
  · exact checkBlock_sound (f := rejectsClass edges capacity color true)
      (start := 0) (count := 512) rfl i (Nat.zero_le _) hi

private theorem avoider_noMono (f : Fin 9 ↪ Fin 12) (b : Bool) :
    ¬ ∀ i, packedColoring 12 avoidMask (placed edges f i) = b :=
  twin_avoider_sound edges_ne classes capacity color sizes colors
    (rejectsClass_sound (rejects b)) f

/-- The ordinary avoider restricts to every host of order at most twelve. -/
theorem lower_bound {m : Nat} (hm : m ≤ 12) : ¬ OrdinaryForces target m :=
  lower_of_avoider edges_ne (packedColoring 12 avoidMask) avoider_noMono hm

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges
