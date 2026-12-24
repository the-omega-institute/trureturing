/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.forces_eleven; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.roots_checked
   digest: Decode packed chains and prefix trees for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Packed.Packed8.Packed8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Packed.Packed9.Packed9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Packed.Packed10.Packed10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Packed.Packed11.Packed11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Packed.RootIds.RootIds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Prefix4870
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block00
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block01
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block02
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block03
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block04
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block05
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block06
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block07
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block08
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block09
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.TreeData.Block10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaChainProjection

def edges : Edges 8 := ![(0, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

def table : PatternTable where
  count
    | 8 => 1538
    | 9 => 3302
    | 10 => 275
    | 11 => 6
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
  | 868 => TreeData.prefix868
  | 904 => TreeData.prefix904
  | 2419 => TreeData.prefix2419
  | 2426 => TreeData.prefix2426
  | 2561 => TreeData.prefix2561
  | 2847 => TreeData.prefix2847
  | 2862 => TreeData.prefix2862
  | 2890 => TreeData.prefix2890
  | 2897 => TreeData.prefix2897
  | 2914 => TreeData.prefix2914
  | 2971 => TreeData.prefix2971
  | 3168 => TreeData.prefix3168
  | 3203 => TreeData.prefix3203
  | 3212 => TreeData.prefix3212
  | 3245 => TreeData.prefix3245
  | 3248 => TreeData.prefix3248
  | 3254 => TreeData.prefix3254
  | 3285 => TreeData.prefix3285
  | 3781 => TreeData.prefix3781
  | 3784 => TreeData.prefix3784
  | 3786 => TreeData.prefix3786
  | 3796 => TreeData.prefix3796
  | 3897 => TreeData.prefix3897
  | 3933 => TreeData.prefix3933
  | 3939 => TreeData.prefix3939
  | 3944 => TreeData.prefix3944
  | 3949 => TreeData.prefix3949
  | 3967 => TreeData.prefix3967
  | 4001 => TreeData.prefix4001
  | 4144 => TreeData.prefix4144
  | 4145 => TreeData.prefix4145
  | 4146 => TreeData.prefix4146
  | 4158 => TreeData.prefix4158
  | 4178 => TreeData.prefix4178
  | 4193 => TreeData.prefix4193
  | 4208 => TreeData.prefix4208
  | 4210 => TreeData.prefix4210
  | 4231 => TreeData.prefix4231
  | 4232 => TreeData.prefix4232
  | 4246 => TreeData.prefix4246
  | 4259 => TreeData.prefix4259
  | 4265 => TreeData.prefix4265
  | 4320 => TreeData.prefix4320
  | 4354 => TreeData.prefix4354
  | 4357 => TreeData.prefix4357
  | 4368 => TreeData.prefix4368
  | 4443 => TreeData.prefix4443
  | 4450 => TreeData.prefix4450
  | 4519 => TreeData.prefix4519
  | 4540 => TreeData.prefix4540
  | 4562 => TreeData.prefix4562
  | 4567 => TreeData.prefix4567
  | 4587 => TreeData.prefix4587
  | 4592 => TreeData.prefix4592
  | 4601 => TreeData.prefix4601
  | 4607 => TreeData.prefix4607
  | 4616 => TreeData.prefix4616
  | 4623 => TreeData.prefix4623
  | 4629 => TreeData.prefix4629
  | 4665 => TreeData.prefix4665
  | 4680 => TreeData.prefix4680
  | 4689 => TreeData.prefix4689
  | 4702 => TreeData.prefix4702
  | 4703 => TreeData.prefix4703
  | 4712 => TreeData.prefix4712
  | 4723 => TreeData.prefix4723
  | 4731 => TreeData.prefix4731
  | 4738 => TreeData.prefix4738
  | 4745 => TreeData.prefix4745
  | 4751 => TreeData.prefix4751
  | 4758 => TreeData.prefix4758
  | 4771 => TreeData.prefix4771
  | 4772 => TreeData.prefix4772
  | 4773 => TreeData.prefix4773
  | 4780 => TreeData.prefix4780
  | 4790 => TreeData.prefix4790
  | 4793 => TreeData.prefix4793
  | 4794 => TreeData.prefix4794
  | 4797 => TreeData.prefix4797
  | 4818 => TreeData.prefix4818
  | 4838 => TreeData.prefix4838
  | 4839 => TreeData.prefix4839
  | 4840 => TreeData.prefix4840
  | 4844 => TreeData.prefix4844
  | 4870 => TreeData.prefix4870
  | 4871 => TreeData.prefix4871
  | 4873 => TreeData.prefix4873
  | 4874 => TreeData.prefix4874
  | 4877 => TreeData.prefix4877
  | 4888 => TreeData.prefix4888
  | 4924 => TreeData.prefix4924
  | 4945 => TreeData.prefix4945
  | 4956 => TreeData.prefix4956
  | 5039 => TreeData.prefix5039
  | 5058 => TreeData.prefix5058
  | 5125 => TreeData.prefix5125
  | 5159 => TreeData.prefix5159
  | 5236 => TreeData.prefix5236
  | 5237 => TreeData.prefix5237
  | 5251 => TreeData.prefix5251
  | 5291 => TreeData.prefix5291
  | 5297 => TreeData.prefix5297
  | 5305 => TreeData.prefix5305
  | 5336 => TreeData.prefix5336
  | 5354 => TreeData.prefix5354
  | 5356 => TreeData.prefix5356
  | 5362 => TreeData.prefix5362
  | 5394 => TreeData.prefix5394
  | 5413 => TreeData.prefix5413
  | 5467 => TreeData.prefix5467
  | 5479 => TreeData.prefix5479
  | 5482 => TreeData.prefix5482
  | 5488 => TreeData.prefix5488
  | 5492 => TreeData.prefix5492
  | 5494 => TreeData.prefix5494
  | 5500 => TreeData.prefix5500
  | 5504 => TreeData.prefix5504
  | 5549 => TreeData.prefix5549
  | 5611 => TreeData.prefix5611
  | 5612 => TreeData.prefix5612
  | 5616 => TreeData.prefix5616
  | 5634 => TreeData.prefix5634
  | 5635 => TreeData.prefix5635
  | 5667 => TreeData.prefix5667
  | 5671 => TreeData.prefix5671
  | 5675 => TreeData.prefix5675
  | 5676 => TreeData.prefix5676
  | 5678 => TreeData.prefix5678
  | 5681 => TreeData.prefix5681
  | 5682 => TreeData.prefix5682
  | 5684 => TreeData.prefix5684
  | 5686 => TreeData.prefix5686
  | 5689 => TreeData.prefix5689
  | 5690 => TreeData.prefix5690
  | 5691 => TreeData.prefix5691
  | 5692 => TreeData.prefix5692
  | 5693 => TreeData.prefix5693
  | 5695 => TreeData.prefix5695
  | 5697 => TreeData.prefix5697
  | 5699 => TreeData.prefix5699
  | 5700 => TreeData.prefix5700
  | 5701 => TreeData.prefix5701
  | 5702 => TreeData.prefix5702
  | 5703 => TreeData.prefix5703
  | 5705 => TreeData.prefix5705
  | 5706 => TreeData.prefix5706
  | 5707 => TreeData.prefix5707
  | 5709 => TreeData.prefix5709
  | 5710 => TreeData.prefix5710
  | 5713 => TreeData.prefix5713
  | 5721 => TreeData.prefix5721
  | 5723 => TreeData.prefix5723
  | 5724 => TreeData.prefix5724
  | 5730 => TreeData.prefix5730
  | 5732 => TreeData.prefix5732
  | 5736 => TreeData.prefix5736
  | 5750 => TreeData.prefix5750
  | 5765 => TreeData.prefix5765
  | 5824 => TreeData.prefix5824
  | 5839 => TreeData.prefix5839
  | 5847 => TreeData.prefix5847
  | 5849 => TreeData.prefix5849
  | 5856 => TreeData.prefix5856
  | 5859 => TreeData.prefix5859
  | 5871 => TreeData.prefix5871
  | 5874 => TreeData.prefix5874
  | 5875 => TreeData.prefix5875
  | 5879 => TreeData.prefix5879
  | 5880 => TreeData.prefix5880
  | 5883 => TreeData.prefix5883
  | 5898 => TreeData.prefix5898
  | 5906 => TreeData.prefix5906
  | 5910 => TreeData.prefix5910
  | 5911 => TreeData.prefix5911
  | 5923 => TreeData.prefix5923
  | 5926 => TreeData.prefix5926
  | 5932 => TreeData.prefix5932
  | 5939 => TreeData.prefix5939
  | 5945 => TreeData.prefix5945
  | 5948 => TreeData.prefix5948
  | 5951 => TreeData.prefix5951
  | 5957 => TreeData.prefix5957
  | 5962 => TreeData.prefix5962
  | 5963 => TreeData.prefix5963
  | 5968 => TreeData.prefix5968
  | 5970 => TreeData.prefix5970
  | 5971 => TreeData.prefix5971
  | 5972 => TreeData.prefix5972
  | 5973 => TreeData.prefix5973
  | 5976 => TreeData.prefix5976
  | 5978 => TreeData.prefix5978
  | 5980 => TreeData.prefix5980
  | 5986 => TreeData.prefix5986
  | 5990 => TreeData.prefix5990
  | 5992 => TreeData.prefix5992
  | 5993 => TreeData.prefix5993
  | 5998 => TreeData.prefix5998
  | 5999 => TreeData.prefix5999
  | 6003 => TreeData.prefix6003
  | 6006 => TreeData.prefix6006
  | 6009 => TreeData.prefix6009
  | 6012 => TreeData.prefix6012
  | 6013 => TreeData.prefix6013
  | 6014 => TreeData.prefix6014
  | 6015 => TreeData.prefix6015
  | 6016 => TreeData.prefix6016
  | 6022 => TreeData.prefix6022
  | 6026 => TreeData.prefix6026
  | 6031 => TreeData.prefix6031
  | 6035 => TreeData.prefix6035
  | 6038 => TreeData.prefix6038
  | 6039 => TreeData.prefix6039
  | 6045 => TreeData.prefix6045
  | 6051 => TreeData.prefix6051
  | 6057 => TreeData.prefix6057
  | 6059 => TreeData.prefix6059
  | 6061 => TreeData.prefix6061
  | 6064 => TreeData.prefix6064
  | 6068 => TreeData.prefix6068
  | 6069 => TreeData.prefix6069
  | 6070 => TreeData.prefix6070
  | 6071 => TreeData.prefix6071
  | 6072 => TreeData.prefix6072
  | 6077 => TreeData.prefix6077
  | 6082 => TreeData.prefix6082
  | 6084 => TreeData.prefix6084
  | 6085 => TreeData.prefix6085
  | 6088 => TreeData.prefix6088
  | 6092 => TreeData.prefix6092
  | 6095 => TreeData.prefix6095
  | 6097 => TreeData.prefix6097
  | 6098 => TreeData.prefix6098
  | 6100 => TreeData.prefix6100
  | 6101 => TreeData.prefix6101
  | 6102 => TreeData.prefix6102
  | 6103 => TreeData.prefix6103
  | 6104 => TreeData.prefix6104
  | 6106 => TreeData.prefix6106
  | 6107 => TreeData.prefix6107
  | 6110 => TreeData.prefix6110
  | 6111 => TreeData.prefix6111
  | 6113 => TreeData.prefix6113
  | 6115 => TreeData.prefix6115
  | 6116 => TreeData.prefix6116
  | 6124 => TreeData.prefix6124
  | 6127 => TreeData.prefix6127
  | 6130 => TreeData.prefix6130
  | 6131 => TreeData.prefix6131
  | 6132 => TreeData.prefix6132
  | 6133 => TreeData.prefix6133
  | 6134 => TreeData.prefix6134
  | 6135 => TreeData.prefix6135
  | 6136 => TreeData.prefix6136
  | 6138 => TreeData.prefix6138
  | 6139 => TreeData.prefix6139
  | 6140 => TreeData.prefix6140
  | 6141 => TreeData.prefix6141
  | 6142 => TreeData.prefix6142
  | 6143 => TreeData.prefix6143
  | 6144 => TreeData.prefix6144
  | 6146 => TreeData.prefix6146
  | 6149 => TreeData.prefix6149
  | 6151 => TreeData.prefix6151
  | 6153 => TreeData.prefix6153
  | 6154 => TreeData.prefix6154
  | 6155 => TreeData.prefix6155
  | 6156 => TreeData.prefix6156
  | 6157 => TreeData.prefix6157
  | 6161 => TreeData.prefix6161
  | 6163 => TreeData.prefix6163
  | 6164 => TreeData.prefix6164
  | 6165 => TreeData.prefix6165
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44
