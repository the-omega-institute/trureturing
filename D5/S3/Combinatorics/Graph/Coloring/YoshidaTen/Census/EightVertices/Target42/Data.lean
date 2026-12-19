/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Upper.roots_checked
   digest: Store packed projected chains and assignments for G?o__K. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Packed.Patterns8.Patterns8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Packed.Patterns9.Patterns9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Packed.Patterns10.Patterns10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Packed.Ids8.Ids8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Packed.Ids9.Ids9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Packed.Ids10.Ids10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Replay
namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

def edges : Edges 8 := ![(0, 4), (1, 5), (2, 6), (3, 6), (0, 7), (1, 7)]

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
  count8 := 664
  count9 := 92
  count10 := 14
  patterns8 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    234 28 (patterns8.read 290 i)
  patterns9 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    234 36 (patterns9.read 306 i)
  patterns10 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    234 45 (patterns10.read 324 i)
  ids8 := ids8.read 10
  ids9 := ids9.read 7
  ids10 := ids10.read 4
  branches8 := [
    7, 23, 46, 66, 78, 81, 82, 83, 84, 85, 86, 108, 136, 181, 193, 230, 260, 280, 302, 314, 328,
    336, 342, 343, 344, 359, 552, 712, 875, 897, 926, 974, 1028, 1175, 1267, 1733, 2078]
  branches9 := [
    127, 255, 383, 511, 2496, 2497, 2498, 2500, 2504, 2512, 2528, 2752, 2753, 2754, 2756, 2760,
    2768, 2784, 6080, 6336]

set_option linter.style.longLine.maxLineLength 239

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42
