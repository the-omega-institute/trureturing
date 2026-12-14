/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked
   digest: Decode the chain patterns for H`??OGB. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Packed.Order9.Order9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Packed.Order10.Order10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Packed.Order11.Order11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Packed.Order12.Order12

/-! Decode the chain patterns for H`??OGB. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56

open YoshidaCycleProbe YoshidaEleven YoshidaSeven.ChainWitness

def edges : Edges 9 := ![(0, 4), (1, 5), (2, 6), (3, 7), (0, 8), (1, 8)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

abbrev target := graph edges edges_ne

/-- Pattern IDs are local to the host order. -/
def table : PatternTable where
  count
    | 9 => 10087
    | 10 => 2987
    | 11 => 500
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56
