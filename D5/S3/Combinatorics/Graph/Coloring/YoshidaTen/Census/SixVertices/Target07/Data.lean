/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.roots_checked
   digest: Store packed projected chains and assignments for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Packed.Patterns8.Patterns8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Packed.Patterns9.Patterns9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Packed.Patterns10.Patterns10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Packed.Ids8.Ids8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Packed.Ids9.Ids9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Packed.Ids10.Ids10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Replay
namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

def edges : Edges 6 := ![(0, 2), (1, 3), (0, 4), (2, 4), (1, 5), (3, 5)]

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
  count8 := 645
  count9 := 271
  count10 := 120
  patterns8 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    186 28 (patterns8.read 242 i)
  patterns9 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    186 36 (patterns9.read 258 i)
  patterns10 i := _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern
    186 45 (patterns10.read 276 i)
  ids8 := ids8.read 10
  ids9 := ids9.read 9
  ids10 := ids10.read 7
  branches8 := [
    80, 81, 82, 83, 84, 85, 86, 309, 312, 331, 333, 335, 878, 879, 880, 882, 886, 887, 888, 889,
    890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907,
    908, 2421, 2424, 2428, 2430, 2434, 2438, 2440, 2444, 2445, 2451, 2472, 2474, 2475, 2478,
    2479, 2480, 2486, 2487, 2488, 2865, 2866, 2871, 2877, 2878, 2885, 2921, 2922, 2924, 2973,
    3118, 3119, 3120, 3129, 3157, 3159, 3185, 3186, 3187, 3196, 3204, 3206, 3207, 3208, 3209,
    3210, 3211, 3217, 4270, 4272, 4277, 4323, 4362, 4446, 4448, 4457, 4461, 4462, 4472, 4476,
    4478, 4667, 4771, 4772, 4790, 4825, 4838, 4870]
  branches9 := [
    3759, 3771, 3773, 3774, 3775, 4015, 4027, 4029, 4030, 4031, 4271, 4283, 4285, 4286, 4287,
    5551, 5559, 5563, 5565, 5566, 5567, 5807, 5815, 5819, 5821, 5822, 5823, 6063, 6071, 6075,
    6077, 6078, 6079, 6359, 6363, 6365, 6366, 6367, 6935, 6939, 6941, 6942, 6943, 7195, 7197,
    7198, 7199, 7447, 7451, 7453, 7454, 7455, 7965, 7966, 7967, 8219, 8221, 8222, 8223, 8471,
    8475, 8477, 8478, 8479, 9135, 9143, 9147, 9149, 9150, 9151, 9743, 9751, 9755, 9757, 9758,
    9759, 10161, 10163, 10165, 10167, 10169, 10171, 10173, 10175, 10225, 10417, 10421, 10425,
    10429, 10481, 10559, 10673, 10675, 10677, 10679, 10681, 10683, 10685, 10687, 10929, 10937,
    10993, 11121, 11185, 11249, 11598, 11953, 11961, 12209, 12465, 15313, 15321, 15345, 15569,
    15573, 15577, 15581, 16081, 16113, 17841, 20143, 23729, 23793, 23985, 23993, 26608]

set_option linter.style.longLine.maxLineLength 235

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07
