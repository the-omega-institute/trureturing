/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Lower.lower_bound
   digest: Rule out monochromatic copies in an explicit eleven-vertex coloring. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Lower

/-! The red clique and the blue vertex cover obstruct the two colors. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54

open YoshidaTargetRamsey

private theorem incident (v : Fin 9) : ∃ i, (edges i).1 = v ∨ (edges i).2 = v := by
  revert v
  decide

private def matching : Fin 4 → Fin 6 := ![0, 1, 2, 4]

private def endpoint (x : Fin 4 × Bool) : Fin 9 :=
  if x.2 then (edges (matching x.1)).1 else (edges (matching x.1)).2

private theorem endpoint_injective : Function.Injective endpoint := by decide

theorem lower_bound {m : Nat} (hm : m ≤ 11) : ¬ OrdinaryForces target m :=
  lower_of_clique_and_matching edges_ne incident matching endpoint_injective hm

set_option linter.style.longLine.maxLineLength 106

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54
