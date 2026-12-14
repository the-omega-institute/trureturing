/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target45/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target45/Upper.forces_eleven; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target45/Upper.roots_checked
   digest: Decode packed chains and prefix trees for G?`H?c. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.Packed.Packed8.Packed8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.Packed.Packed9.Packed9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.Packed.Packed10.Packed10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.Packed.Packed11.Packed11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.Packed.RootIds.RootIds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.TreeData.Prefix85
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.TreeData.Prefix86
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.TreeData.Block00
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.TreeData.Block01
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaChainProjection

def edges : Edges 8 := ![(0, 4), (1, 5), (0, 6), (2, 6), (1, 7), (3, 7)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

def table : PatternTable where
  count
    | 8 => 712
    | 9 => 218
    | 10 => 93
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
  | 81 => TreeData.prefix81
  | 82 => TreeData.prefix82
  | 83 => TreeData.prefix83
  | 84 => TreeData.prefix84
  | 85 => TreeData.prefix85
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
  | 333 => TreeData.prefix333
  | 336 => TreeData.prefix336
  | 340 => TreeData.prefix340
  | 342 => TreeData.prefix342
  | 343 => TreeData.prefix343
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
  | 691 => TreeData.prefix691
  | 692 => TreeData.prefix692
  | 698 => TreeData.prefix698
  | 700 => TreeData.prefix700
  | 708 => TreeData.prefix708
  | 710 => TreeData.prefix710
  | 711 => TreeData.prefix711
  | 712 => TreeData.prefix712
  | 729 => TreeData.prefix729
  | 757 => TreeData.prefix757
  | 779 => TreeData.prefix779
  | 795 => TreeData.prefix795
  | 817 => TreeData.prefix817
  | 820 => TreeData.prefix820
  | 822 => TreeData.prefix822
  | 824 => TreeData.prefix824
  | 837 => TreeData.prefix837
  | 848 => TreeData.prefix848
  | 851 => TreeData.prefix851
  | 852 => TreeData.prefix852
  | 856 => TreeData.prefix856
  | 857 => TreeData.prefix857
  | 858 => TreeData.prefix858
  | 863 => TreeData.prefix863
  | 865 => TreeData.prefix865
  | 866 => TreeData.prefix866
  | 867 => TreeData.prefix867
  | 877 => TreeData.prefix877
  | 889 => TreeData.prefix889
  | 894 => TreeData.prefix894
  | 895 => TreeData.prefix895
  | 897 => TreeData.prefix897
  | 898 => TreeData.prefix898
  | 899 => TreeData.prefix899
  | 902 => TreeData.prefix902
  | 903 => TreeData.prefix903
  | 904 => TreeData.prefix904
  | 905 => TreeData.prefix905
  | 906 => TreeData.prefix906
  | 907 => TreeData.prefix907
  | 908 => TreeData.prefix908
  | 926 => TreeData.prefix926
  | 1004 => TreeData.prefix1004
  | 1028 => TreeData.prefix1028
  | 1141 => TreeData.prefix1141
  | 1249 => TreeData.prefix1249
  | 1263 => TreeData.prefix1263
  | 1267 => TreeData.prefix1267
  | 1377 => TreeData.prefix1377
  | 1476 => TreeData.prefix1476
  | 1534 => TreeData.prefix1534
  | 1685 => TreeData.prefix1685
  | 2182 => TreeData.prefix2182
  | 2371 => TreeData.prefix2371
  | 2418 => TreeData.prefix2418
  | 2437 => TreeData.prefix2437
  | 2455 => TreeData.prefix2455
  | 2471 => TreeData.prefix2471
  | 2481 => TreeData.prefix2481
  | 2484 => TreeData.prefix2484
  | 2488 => TreeData.prefix2488
  | 4710 => TreeData.prefix4710
  | 4765 => TreeData.prefix4765
  | i => leaf (Packed.rootIds.read 10 i)

def checkRoot (i : Nat) : Bool :=
  checkTree table 3 8 (catalog8 i) (root i)

set_option linter.style.longLine.maxLineLength 123

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45
