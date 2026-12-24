/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Upper.roots_checked
   digest: Store packed projected chains and assignments for F??Ng. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Packed.Patterns8.Patterns8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Packed.Patterns9.Patterns9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Packed.Patterns10.Patterns10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Packed.Ids8.Ids8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Packed.Ids9.Ids9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Packed.Ids10.Ids10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Replay
namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

def edges : Edges 7 := ![(0, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6)]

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
  count8 := 1304
  count9 := 460
  count10 := 124
  patterns8 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    210 28 (patterns8.read 266 i)
  patterns9 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    210 36 (patterns9.read 282 i)
  patterns10 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    210 45 (patterns10.read 300 i)
  ids8 := ids8.read 11
  ids9 := ids9.read 9
  ids10 := ids10.read 7
  branches8 := [
    4208, 4562, 4771, 4772, 4773, 4790, 4793, 4818, 4838, 4870, 5500, 5705, 5839, 5859, 5880,
    5906, 5910, 5911, 5962, 5976, 5978, 5986, 5990, 6006, 6035, 6045, 6051, 6061, 6071, 6077,
    6092, 6095, 6098, 6101, 6103, 6110, 6111, 6113, 6115, 6116, 6124, 6131, 6132, 6133, 6135,
    6138, 6139, 6140, 6141, 6142, 6166, 6168, 6169, 6170, 6171, 6172, 6173, 6174, 6175, 6176,
    6177]
  branches9 := [
    1340, 1551, 1807, 4668, 4917, 5150, 5436, 5647, 6969, 7183, 7439, 7996, 8207, 8463, 10255,
    11577, 11791, 13176, 13404, 13628, 13882, 14131, 14387, 14712, 14962, 15217, 15383]

set_option linter.style.longLine.maxLineLength 239

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31
