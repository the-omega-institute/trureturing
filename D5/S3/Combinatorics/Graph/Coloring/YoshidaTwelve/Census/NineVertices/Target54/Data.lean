/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Patterns.patterns_checked
   digest: Decode the chain patterns for H?C?HB@. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Packed.Order9.Order9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Packed.Order10.Order10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Packed.Order11.Order11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Packed.Order12.Order12

/-! Decode the chain patterns for H?C?HB@. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54

open YoshidaCycleProbe YoshidaEleven YoshidaSeven.ChainWitness

def edges : Edges 9 := ![(0, 5), (1, 6), (2, 7), (0, 8), (3, 8), (4, 8)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

/-- Pattern IDs are local to the host order. -/
def table : PatternTable where
  count
    | 9 => 7310
    | 10 => 1178
    | 11 => 293
    | 12 => 16
    | _ => 0
  read n i :=
    let packed := match n with
      | 9 => Packed.packed9
      | 10 => Packed.packed10
      | 11 => Packed.packed11
      | 12 => Packed.packed12
      | _ => .page 0
    let width := edgeWidth n
    YoshidaNine.Replay.unpackPattern 258 width (packed.read (258 + 2 * width) i)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54
