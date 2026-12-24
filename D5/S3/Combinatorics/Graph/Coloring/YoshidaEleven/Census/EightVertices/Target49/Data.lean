/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Upper.forces_eleven; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Upper.roots_checked
   digest: Decode packed chains and prefix trees for G_K?GK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Packed.Packed8.Packed8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Packed.Packed9.Packed9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Packed.Packed10.Packed10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Packed.Packed11.Packed11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Packed.RootIds.RootIds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.TreeData.Prefix86
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.TreeData.Block00
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.TreeData.Block01
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaChainProjection

def edges : Edges 8 := ![(0, 4), (1, 5), (2, 6), (3, 6), (0, 7), (4, 7)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

def table : PatternTable where
  count
    | 8 => 882
    | 9 => 280
    | 10 => 91
    | 11 => 8
    | _ => 0
  read n i :=
    let packed := match n with
      | 8 => Packed.packed8
      | 9 => Packed.packed9
      | 10 => Packed.packed10
      | 11 => Packed.packed11
      | _ => .page 0
    let width := edgeWidth n
    _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern 234 width (packed.read (234 + 2 * width) i)

def root : Nat → Tree 3
  | 7 => TreeData.prefix7
  | 23 => TreeData.prefix23
  | 46 => TreeData.prefix46
  | 66 => TreeData.prefix66
  | 78 => TreeData.prefix78
  | 84 => TreeData.prefix84
  | 86 => TreeData.prefix86
  | 108 => TreeData.prefix108
  | 136 => TreeData.prefix136
  | 181 => TreeData.prefix181
  | 193 => TreeData.prefix193
  | 230 => TreeData.prefix230
  | 260 => TreeData.prefix260
  | 280 => TreeData.prefix280
  | 302 => TreeData.prefix302
  | 314 => TreeData.prefix314
  | 328 => TreeData.prefix328
  | 336 => TreeData.prefix336
  | 342 => TreeData.prefix342
  | 344 => TreeData.prefix344
  | 359 => TreeData.prefix359
  | 399 => TreeData.prefix399
  | 431 => TreeData.prefix431
  | 464 => TreeData.prefix464
  | 510 => TreeData.prefix510
  | 537 => TreeData.prefix537
  | 552 => TreeData.prefix552
  | 581 => TreeData.prefix581
  | 599 => TreeData.prefix599
  | 613 => TreeData.prefix613
  | 631 => TreeData.prefix631
  | 647 => TreeData.prefix647
  | 673 => TreeData.prefix673
  | 688 => TreeData.prefix688
  | 692 => TreeData.prefix692
  | 700 => TreeData.prefix700
  | 710 => TreeData.prefix710
  | 712 => TreeData.prefix712
  | 729 => TreeData.prefix729
  | 757 => TreeData.prefix757
  | 779 => TreeData.prefix779
  | 795 => TreeData.prefix795
  | 817 => TreeData.prefix817
  | 824 => TreeData.prefix824
  | 837 => TreeData.prefix837
  | 848 => TreeData.prefix848
  | 852 => TreeData.prefix852
  | 858 => TreeData.prefix858
  | 865 => TreeData.prefix865
  | 867 => TreeData.prefix867
  | 877 => TreeData.prefix877
  | 889 => TreeData.prefix889
  | 895 => TreeData.prefix895
  | 897 => TreeData.prefix897
  | 899 => TreeData.prefix899
  | 901 => TreeData.prefix901
  | 902 => TreeData.prefix902
  | 903 => TreeData.prefix903
  | 907 => TreeData.prefix907
  | 908 => TreeData.prefix908
  | 926 => TreeData.prefix926
  | 974 => TreeData.prefix974
  | 1069 => TreeData.prefix1069
  | 1264 => TreeData.prefix1264
  | 1317 => TreeData.prefix1317
  | 1377 => TreeData.prefix1377
  | 1406 => TreeData.prefix1406
  | 1510 => TreeData.prefix1510
  | 1551 => TreeData.prefix1551
  | 1709 => TreeData.prefix1709
  | 1733 => TreeData.prefix1733
  | 1822 => TreeData.prefix1822
  | 2520 => TreeData.prefix2520
  | 2583 => TreeData.prefix2583
  | 3351 => TreeData.prefix3351
  | 3424 => TreeData.prefix3424
  | 3982 => TreeData.prefix3982
  | 4601 => TreeData.prefix4601
  | 4711 => TreeData.prefix4711
  | 4870 => TreeData.prefix4870
  | i => leaf (Packed.rootIds.read 10 i)

def checkRoot (i : Nat) : Bool :=
  checkTree table 3 8 (catalog8 i) (root i)

set_option linter.style.longLine.maxLineLength 123

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49
