/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Lower.lower_bound
   digest: Check a two-class ten-vertex avoider for H???Gr_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Data
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.TwinAvoider

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51

open YoshidaCycleProbe YoshidaSeven.ChainWitness
open YoshidaTargetRamsey YoshidaRamseyBounds YoshidaTen

private def avoidMask : Nat := graph6Mask 10 "I~~~~{???"

private def classes : Fin 10 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
private def capacity : Fin 2 → Nat := ![8, 2]
private def classColor : Fin 2 → Fin 2 → Bool := ![![true, false], ![false, false]]

private theorem sizes : ∀ c, classCount classes c = capacity c := by decide

private theorem colors : ∀ a b : Fin 10, a ≠ b →
    packedColoring 10 avoidMask s(a,b) = classColor (classes a) (classes b) := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem checked (b : Bool) : ∀ i : Fin (2 ^ 9),
    rejectsClass edges capacity classColor b i.val = true := by
  cases b <;> decide

private theorem rejects (b : Bool) (f : Fin 9 → Fin 2) :
    ¬ ClassPlacement edges capacity classColor b f :=
  rejectsClass_sound (fun i hi => checked b ⟨i, hi⟩) f

private theorem avoider_noMono (f : Fin 9 ↪ Fin 10) (b : Bool) :
    ¬ ∀ i, packedColoring 10 avoidMask (placed edges f i) = b :=
  twin_avoider_sound edges_ne classes capacity classColor sizes colors (rejects b) f

/-- Restrict the checked ten-vertex avoider to any host of order at most ten. -/
theorem lower_bound {m : Nat} (hm : m ≤ 10) : ¬ OrdinaryForces target m :=
  lower_of_avoider edges_ne (packedColoring 10 avoidMask) avoider_noMono hm

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51
