/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target32/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target32/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target32/Upper.roots_checked
   digest: Store packed projected chains and assignments for F@MAG. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target32.Packed.Patterns8.Patterns8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target32.Packed.Patterns9.Patterns9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target32.Packed.Patterns10.Patterns10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target32.Packed.Ids8.Ids8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target32.Packed.Ids9.Ids9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target32.Packed.Ids10.Ids10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Replay
namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target32

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

def edges : Edges 7 := ![(0, 3), (1, 4), (0, 5), (2, 5), (1, 6), (4, 6)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide
theorem edges_distinct : Function.Injective (edge edges) := by decide
abbrev target := graph edges edges_ne

private def patterns8 : PackedTable := Packed.patterns8

private def patterns9 : PackedTable := Packed.patterns9

private def patterns10 : PackedTable := Packed.patterns10

private def ids8 : PackedTable := Packed.ids8

private def ids9 : PackedTable := Packed.ids9

private def ids10 : PackedTable := Packed.ids10

def grouped : Grouped where
  count8 := 623
  count9 := 32
  count10 := 7
  patterns8 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    210 28 (patterns8.read 266 i)
  patterns9 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    210 36 (patterns9.read 282 i)
  patterns10 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    210 45 (patterns10.read 300 i)
  ids8 := ids8.read 10
  ids9 := ids9.read 6
  ids10 := ids10.read 3
  branches8 := [
    85, 86, 343, 344, 711, 712, 866, 867, 897, 899, 903, 905, 906, 907, 908]
  branches9 := [
    127, 191, 255, 319, 383, 447, 511, 3040, 3552, 3808]

set_option linter.style.longLine.maxLineLength 239

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target32
