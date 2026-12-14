/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Upper.forces_eleven; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50/Upper.roots_checked
   digest: Decode packed chains and prefix trees for G`?GOK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Packed.Packed8.Packed8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Packed.Packed9.Packed9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Packed.Packed10.Packed10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Packed.Packed11.Packed11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.Packed.RootIds.RootIds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.TreeData.Prefix86
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.TreeData.Block00
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.TreeData.Block01
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50.TreeData.Block02
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaChainProjection

def edges : Edges 8 := ![(0, 4), (1, 5), (2, 6), (3, 6), (2, 7), (3, 7)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

def table : PatternTable where
  count
    | 8 => 870
    | 9 => 207
    | 10 => 63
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
  | 82 => TreeData.prefix82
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
  | 333 => TreeData.prefix333
  | 336 => TreeData.prefix336
  | 340 => TreeData.prefix340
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
  | 644 => TreeData.prefix644
  | 647 => TreeData.prefix647
  | 673 => TreeData.prefix673
  | 688 => TreeData.prefix688
  | 691 => TreeData.prefix691
  | 692 => TreeData.prefix692
  | 698 => TreeData.prefix698
  | 699 => TreeData.prefix699
  | 700 => TreeData.prefix700
  | 708 => TreeData.prefix708
  | 710 => TreeData.prefix710
  | 712 => TreeData.prefix712
  | 729 => TreeData.prefix729
  | 757 => TreeData.prefix757
  | 779 => TreeData.prefix779
  | 795 => TreeData.prefix795
  | 817 => TreeData.prefix817
  | 820 => TreeData.prefix820
  | 822 => TreeData.prefix822
  | 824 => TreeData.prefix824
  | 832 => TreeData.prefix832
  | 834 => TreeData.prefix834
  | 835 => TreeData.prefix835
  | 837 => TreeData.prefix837
  | 848 => TreeData.prefix848
  | 851 => TreeData.prefix851
  | 852 => TreeData.prefix852
  | 856 => TreeData.prefix856
  | 857 => TreeData.prefix857
  | 858 => TreeData.prefix858
  | 862 => TreeData.prefix862
  | 863 => TreeData.prefix863
  | 865 => TreeData.prefix865
  | 867 => TreeData.prefix867
  | 877 => TreeData.prefix877
  | 889 => TreeData.prefix889
  | 894 => TreeData.prefix894
  | 895 => TreeData.prefix895
  | 897 => TreeData.prefix897
  | 898 => TreeData.prefix898
  | 899 => TreeData.prefix899
  | 901 => TreeData.prefix901
  | 902 => TreeData.prefix902
  | 903 => TreeData.prefix903
  | 904 => TreeData.prefix904
  | 905 => TreeData.prefix905
  | 907 => TreeData.prefix907
  | 908 => TreeData.prefix908
  | 926 => TreeData.prefix926
  | 974 => TreeData.prefix974
  | 1028 => TreeData.prefix1028
  | 1069 => TreeData.prefix1069
  | 1141 => TreeData.prefix1141
  | 1175 => TreeData.prefix1175
  | 1223 => TreeData.prefix1223
  | 1249 => TreeData.prefix1249
  | 1263 => TreeData.prefix1263
  | 1265 => TreeData.prefix1265
  | 1317 => TreeData.prefix1317
  | 1377 => TreeData.prefix1377
  | 1406 => TreeData.prefix1406
  | 1476 => TreeData.prefix1476
  | 1510 => TreeData.prefix1510
  | 1534 => TreeData.prefix1534
  | 1550 => TreeData.prefix1550
  | 1551 => TreeData.prefix1551
  | 1598 => TreeData.prefix1598
  | 1655 => TreeData.prefix1655
  | 1656 => TreeData.prefix1656
  | 1660 => TreeData.prefix1660
  | 1675 => TreeData.prefix1675
  | 1684 => TreeData.prefix1684
  | 1685 => TreeData.prefix1685
  | 1702 => TreeData.prefix1702
  | 1709 => TreeData.prefix1709
  | 1965 => TreeData.prefix1965
  | 2051 => TreeData.prefix2051
  | 2182 => TreeData.prefix2182
  | 2254 => TreeData.prefix2254
  | 2331 => TreeData.prefix2331
  | 2371 => TreeData.prefix2371
  | 2418 => TreeData.prefix2418
  | 2437 => TreeData.prefix2437
  | 2455 => TreeData.prefix2455
  | 2471 => TreeData.prefix2471
  | 2481 => TreeData.prefix2481
  | 2484 => TreeData.prefix2484
  | 2716 => TreeData.prefix2716
  | 2717 => TreeData.prefix2717
  | 2723 => TreeData.prefix2723
  | 2739 => TreeData.prefix2739
  | 2748 => TreeData.prefix2748
  | 3041 => TreeData.prefix3041
  | 3351 => TreeData.prefix3351
  | 3423 => TreeData.prefix3423
  | 3485 => TreeData.prefix3485
  | 3515 => TreeData.prefix3515
  | 3981 => TreeData.prefix3981
  | 4607 => TreeData.prefix4607
  | 4710 => TreeData.prefix4710
  | i => leaf (Packed.rootIds.read 10 i)

def checkRoot (i : Nat) : Bool :=
  checkTree table 3 8 (catalog8 i) (root i)

set_option linter.style.longLine.maxLineLength 123

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target50
