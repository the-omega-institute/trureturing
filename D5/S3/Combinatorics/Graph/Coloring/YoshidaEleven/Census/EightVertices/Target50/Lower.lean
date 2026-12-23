/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Lower.lower_bound
   digest: Check an ordinary ten-vertex avoider for G`?GOK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Data
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.TwinAvoider

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaRamseyBounds YoshidaTen

private def avoidMask : Nat := graph6Mask 10 "I~~~w????"

private def classes : Fin 10 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1]
private def capacity : Fin 2 → Nat := ![7, 3]
private def color : Fin 2 → Fin 2 → Bool := ![![true, false], ![false, false]]

private theorem sizes : ∀ c, classCount classes c = capacity c := by decide

private theorem colors : ∀ a b : Fin 10, a ≠ b →
    packedColoring 10 avoidMask s(a,b) = color (classes a) (classes b) := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem checked (b : Bool) : ∀ i : Fin (2 ^ 8),
    rejectsClass edges capacity color b i.val = true := by
  cases b <;> decide

private theorem rejects (b : Bool) (f : Fin 8 → Fin 2) :
    ¬ ClassPlacement edges capacity color b f :=
  rejectsClass_sound (fun i hi => checked b ⟨i, hi⟩) f

private theorem avoider_noMono (f : Fin 8 ↪ Fin 10) (b : Bool) :
    ¬ ∀ i, packedColoring 10 avoidMask (placed edges f i) = b :=
  twin_avoider_sound edges_ne classes capacity color sizes colors (rejects b) f

theorem lower_bound {m : Nat} (hm : m ≤ 10) : ¬ OrdinaryForces target m :=
  lower_of_avoider edges_ne (packedColoring 10 avoidMask) avoider_noMono hm


end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50
