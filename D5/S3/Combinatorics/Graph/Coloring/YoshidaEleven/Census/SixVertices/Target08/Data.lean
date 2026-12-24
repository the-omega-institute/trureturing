/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08/Upper.forces_eleven; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08/Upper.roots_checked
   digest: Decode packed chains and prefix trees for E?Fw. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Packed.Packed8.Packed8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Packed.Packed9.Packed9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Packed.Packed10.Packed10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Packed.Packed11.Packed11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.Packed.RootIds.RootIds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.TreeData.Block00
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.TreeData.Block01
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08.TreeData.Block02
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaChainProjection

def edges : Edges 6 := ![(0, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

def table : PatternTable where
  count
    | 8 => 1181
    | 9 => 959
    | 10 => 123
    | 11 => 19
    | _ => 0
  read n i :=
    let packed := match n with
      | 8 => Packed.packed8
      | 9 => Packed.packed9
      | 10 => Packed.packed10
      | 11 => Packed.packed11
      | _ => .page 0
    let width := edgeWidth n
    _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern 186 width (packed.read (186 + 2 * width) i)

def root : Nat → Tree 3
  | 904 => TreeData.prefix904
  | 4208 => TreeData.prefix4208
  | 4562 => TreeData.prefix4562
  | 4771 => TreeData.prefix4771
  | 4772 => TreeData.prefix4772
  | 4773 => TreeData.prefix4773
  | 4790 => TreeData.prefix4790
  | 4793 => TreeData.prefix4793
  | 4818 => TreeData.prefix4818
  | 4838 => TreeData.prefix4838
  | 4870 => TreeData.prefix4870
  | 5500 => TreeData.prefix5500
  | 5705 => TreeData.prefix5705
  | 5839 => TreeData.prefix5839
  | 5859 => TreeData.prefix5859
  | 5880 => TreeData.prefix5880
  | 5906 => TreeData.prefix5906
  | 5910 => TreeData.prefix5910
  | 5911 => TreeData.prefix5911
  | 5962 => TreeData.prefix5962
  | 5976 => TreeData.prefix5976
  | 5978 => TreeData.prefix5978
  | 5986 => TreeData.prefix5986
  | 5990 => TreeData.prefix5990
  | 6006 => TreeData.prefix6006
  | 6035 => TreeData.prefix6035
  | 6045 => TreeData.prefix6045
  | 6051 => TreeData.prefix6051
  | 6061 => TreeData.prefix6061
  | 6071 => TreeData.prefix6071
  | 6077 => TreeData.prefix6077
  | 6092 => TreeData.prefix6092
  | 6095 => TreeData.prefix6095
  | 6098 => TreeData.prefix6098
  | 6101 => TreeData.prefix6101
  | 6103 => TreeData.prefix6103
  | 6110 => TreeData.prefix6110
  | 6111 => TreeData.prefix6111
  | 6113 => TreeData.prefix6113
  | 6115 => TreeData.prefix6115
  | 6116 => TreeData.prefix6116
  | 6124 => TreeData.prefix6124
  | 6131 => TreeData.prefix6131
  | 6132 => TreeData.prefix6132
  | 6133 => TreeData.prefix6133
  | 6135 => TreeData.prefix6135
  | 6138 => TreeData.prefix6138
  | 6139 => TreeData.prefix6139
  | 6140 => TreeData.prefix6140
  | 6141 => TreeData.prefix6141
  | 6142 => TreeData.prefix6142
  | 6166 => TreeData.prefix6166
  | 6168 => TreeData.prefix6168
  | 6169 => TreeData.prefix6169
  | 6170 => TreeData.prefix6170
  | 6171 => TreeData.prefix6171
  | 6172 => TreeData.prefix6172
  | 6173 => TreeData.prefix6173
  | 6174 => TreeData.prefix6174
  | 6175 => TreeData.prefix6175
  | 6176 => TreeData.prefix6176
  | 6177 => TreeData.prefix6177
  | i => leaf (Packed.rootIds.read 11 i)

def checkRoot (i : Nat) : Bool :=
  checkTree table 3 8 (catalog8 i) (root i)

set_option linter.style.longLine.maxLineLength 123

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target08
