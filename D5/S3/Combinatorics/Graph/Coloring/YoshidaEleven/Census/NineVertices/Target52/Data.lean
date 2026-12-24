/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.patterns_checked
   digest: Decode the packed chain patterns for H??E@GW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Packed.Packed9.Packed9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Packed.Packed10.Packed10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Packed.Packed11.Packed11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaChainProjection

def edges : Edges 9 := ![(0, 6), (1, 6), (2, 7), (3, 7), (4, 8), (5, 8)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

def table : PatternTable where
  count
    | 9 => 3560
    | 10 => 1006
    | 11 => 63
    | _ => 0
  read n i :=
    let packed := match n with
      | 9 => Packed.packed9
      | 10 => Packed.packed10
      | 11 => Packed.packed11
      | _ => .page 0
    let width := edgeWidth n
    _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern 258 width (packed.read (258 + 2 * width) i)

set_option linter.style.longLine.maxLineLength 123

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52
