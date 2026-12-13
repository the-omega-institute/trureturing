/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3968
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3968.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3968

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5141), (1, leaf 5142), (3, leaf 5143), (7, leaf 5144), (15, leaf 5138)],
  branch [(0, leaf 5145), (1, leaf 5146), (3, leaf 5147), (7, leaf 5148), (15, leaf 5149)],
  branch [(0, leaf 5150), (1, leaf 5151), (3, leaf 5152), (7, leaf 5153), (15, leaf 5154)],
  branch [(0, leaf 5155), (1, leaf 5156)],
  branch [(0, leaf 5157), (1, leaf 5133)],
  branch [(0, leaf 5158), (1, leaf 5159), (3, leaf 5160), (7, leaf 5161), (15, leaf 5138)],
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5162), (1, leaf 5163)],
  branch [(0, leaf 5141), (1, leaf 5142), (3, leaf 5143), (7, leaf 5144), (15, leaf 5138)],
  branch [(0, leaf 5164), (1, leaf 5140)],
  branch [(0, leaf 5165), (1, leaf 5166)],
  branch [(0, leaf 5157), (1, leaf 5133)],
  branch [(0, leaf 5167), (1, leaf 5168), (2, leaf 5169), (3, leaf 5170), (7, leaf 5171), (15, leaf 5138)],
  branch [(0, leaf 5172), (128, leaf 5173), (129, leaf 5174), (131, leaf 5175)],
  branch [(0, leaf 5176), (1, leaf 5177)],
  branch [(0, leaf 5178), (1, leaf 5179)],
  branch [(0, leaf 5180), (1, leaf 5179)],
  branch [(0, leaf 5181), (1, leaf 5182)],
  branch [(0, leaf 5183), (1, leaf 5184)],
  branch [(0, leaf 5185), (1, leaf 5182)],
  branch [(0, leaf 5186), (1, leaf 5187)],
  branch [(0, leaf 5183), (1, leaf 5184)],
  branch [(0, leaf 5186), (1, leaf 5187)],
  branch [(0, leaf 5188), (1, leaf 5189)],
  branch [(0, leaf 5190), (1, leaf 5177)],
  branch [(0, leaf 5178), (1, leaf 5179)],
  branch [(0, leaf 5191), (1, leaf 5182)],
  branch [(0, leaf 5192), (1, leaf 5184)],
  branch [(0, leaf 5180), (1, leaf 5179)],
  branch [(0, leaf 5193), (1, leaf 5184)],
  branch [(0, leaf 5185), (1, leaf 5182)],
  branch [(0, leaf 5194), (1, leaf 5184)],
  branch [(0, leaf 5186), (1, leaf 5187)],
  branch [(0, leaf 5195), (1, leaf 5189)],
  branch [(0, leaf 5190), (1, leaf 5177)],
  branch [(0, leaf 5178), (1, leaf 5179)],
  branch [(0, leaf 5192), (1, leaf 5184)],
  branch [(0, leaf 5196), (128, leaf 5197)],
  branch [(0, leaf 5198), (1, leaf 5199)],
  branch [(0, leaf 5200), (1, leaf 5201)],
  branch [(0, leaf 5202), (1, leaf 5203)],
  branch [(0, leaf 5204), (1, leaf 5205)],
  branch [(0, leaf 5206), (1, leaf 5199)],
  branch [(0, leaf 5207), (1, leaf 5201)],
  branch [(0, leaf 5208), (1, leaf 5203)],
  branch [(0, leaf 5209), (1, leaf 5210)],
  branch [(0, leaf 5198), (1, leaf 5199)],
  branch [(0, leaf 5207), (1, leaf 5201)],
  branch [(0, leaf 5208), (1, leaf 5203)],
  branch [(0, leaf 5202), (1, leaf 5203)],
  branch [(0, leaf 5211), (1, leaf 5203)],
  branch [(0, leaf 5212), (1, leaf 5210)],
  branch [(0, leaf 5213), (1, leaf 5205)],
  branch [(0, leaf 5204), (1, leaf 5205)],
  branch [(0, leaf 5206), (1, leaf 5199)],
  branch [(0, leaf 5207), (1, leaf 5201)],
  branch [(0, leaf 5208), (1, leaf 5203)],
  branch [(0, leaf 5209), (1, leaf 5210)],
  branch [(0, leaf 5214), (128, leaf 5215)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5218), (1, leaf 5219), (3, leaf 5220), (7, leaf 4862), (15, leaf 5138)],
  branch [(0, leaf 5221), (1, leaf 5222)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5223), (1, leaf 5224), (3, leaf 5225), (7, leaf 4853), (15, leaf 5138)],
  branch [(0, leaf 5226), (1, leaf 5227)],
  branch [(0, leaf 5228), (1, leaf 5229)],
  branch [(0, leaf 5226), (1, leaf 5227)],
  branch [(0, leaf 5230), (1, leaf 5231)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5232), (1, leaf 5233)],
  branch [(0, leaf 5234), (1, leaf 5235)],
  branch [(0, leaf 5236), (1, leaf 5182)],
  branch [(0, leaf 5237), (1, leaf 5233)],
  branch [(0, leaf 5232), (1, leaf 5233)],
  branch [(0, leaf 5234), (1, leaf 5235)],
  branch [(0, leaf 5236), (1, leaf 5182)],
  branch [(0, leaf 5238), (1, leaf 5184)],
  branch [(0, leaf 5239), (1, leaf 5233)],
  branch [(0, leaf 5232), (1, leaf 5233)],
  branch [(0, leaf 5240), (1, leaf 5241)],
  branch [(0, leaf 5242), (1, leaf 5243)],
  branch [(0, leaf 5244), (1, leaf 5245)],
  branch [(0, leaf 5246), (1, leaf 5245)],
  branch [(0, leaf 5247), (1, leaf 5248)],
  branch [(0, leaf 5249), (1, leaf 5250)],
  branch [(0, leaf 5251), (1, leaf 5252)],
  branch [(0, leaf 5240), (1, leaf 5241)],
  branch [(0, leaf 5246), (1, leaf 5245)],
  branch [(0, leaf 5247), (1, leaf 5248)],
  branch [(0, leaf 5249), (1, leaf 5250)],
  branch [(0, leaf 5251), (1, leaf 5252)],
  branch [(0, leaf 5240), (1, leaf 5241)],
  branch [(0, leaf 5247), (1, leaf 5248)],
  branch [(0, leaf 5249), (1, leaf 5250)],
  branch [(0, leaf 5251), (1, leaf 5252)],
  branch [(0, leaf 5240), (1, leaf 5241)],
  branch [(0, leaf 5253), (1, leaf 5245)],
  branch [(0, leaf 5244), (1, leaf 5245)],
  branch [(0, leaf 5246), (1, leaf 5245)],
  branch [(0, leaf 5240), (1, leaf 5241)],
  branch [(0, leaf 5254), (1, leaf 5255)],
  branch [(0, leaf 5256), (1, leaf 5257)],
  branch [(0, leaf 5258), (1, leaf 5259), (3, leaf 5260), (7, leaf 5261), (15, leaf 5138)],
  branch [(0, leaf 5262), (1, leaf 5263)],
  branch [(0, leaf 5264), (1, leaf 5265)],
  branch [(0, leaf 5266), (1, leaf 5189)],
  branch [(0, leaf 5267), (1, leaf 5268)],
  branch [(0, leaf 5269), (1, leaf 5189)],
  branch [(0, leaf 5270), (1, leaf 5245)],
  branch [(0, leaf 5271), (1, leaf 5272)],
  branch [(0, leaf 5239), (1, leaf 5245)],
  branch [(0, leaf 5273), (1, leaf 5205)],
  branch [(0, leaf 5274), (1, leaf 5205)],
  branch [(0, leaf 5273), (1, leaf 5205)],
  branch [(0, leaf 5221), (1, leaf 5222)],
  branch [(0, leaf 5230), (1, leaf 5231)],
  branch [(0, leaf 5239), (1, leaf 5233)],
  branch [(0, leaf 5244), (1, leaf 5245)],
  branch [(0, leaf 5253), (1, leaf 5245)],
  branch [(0, leaf 5240), (1, leaf 5241)],
  branch [(0, leaf 5239), (1, leaf 5245)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5279), (1, leaf 5280)],
  branch [(0, leaf 5281), (1, leaf 5282)],
  branch [(0, leaf 5283), (1, leaf 5284)],
  branch [(0, leaf 5285), (1, leaf 5286)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3968) (leaf 0))

private theorem checked3968_3972 (i : Nat) (hl : 3968 ≤ i) (hh : i < 3972) :
    checkRoot i = true :=
  checkBlock_sound (start := 3968) (count := 4) rfl i hl hh
private theorem checked3972_3976 (i : Nat) (hl : 3972 ≤ i) (hh : i < 3976) :
    checkRoot i = true :=
  checkBlock_sound (start := 3972) (count := 4) rfl i hl hh
private theorem checked3968_3976 (i : Nat) (hl : 3968 ≤ i) (hh : i < 3976) :
    checkRoot i = true :=
  replay_split checked3968_3972 checked3972_3976 i hl hh
private theorem checked3976_3980 (i : Nat) (hl : 3976 ≤ i) (hh : i < 3980) :
    checkRoot i = true :=
  checkBlock_sound (start := 3976) (count := 4) rfl i hl hh
private theorem checked3980_3984 (i : Nat) (hl : 3980 ≤ i) (hh : i < 3984) :
    checkRoot i = true :=
  checkBlock_sound (start := 3980) (count := 4) rfl i hl hh
private theorem checked3976_3984 (i : Nat) (hl : 3976 ≤ i) (hh : i < 3984) :
    checkRoot i = true :=
  replay_split checked3976_3980 checked3980_3984 i hl hh
private theorem checked3968_3984 (i : Nat) (hl : 3968 ≤ i) (hh : i < 3984) :
    checkRoot i = true :=
  replay_split checked3968_3976 checked3976_3984 i hl hh
private theorem checked3984_3988 (i : Nat) (hl : 3984 ≤ i) (hh : i < 3988) :
    checkRoot i = true :=
  checkBlock_sound (start := 3984) (count := 4) rfl i hl hh
private theorem checked3988_3992 (i : Nat) (hl : 3988 ≤ i) (hh : i < 3992) :
    checkRoot i = true :=
  checkBlock_sound (start := 3988) (count := 4) rfl i hl hh
private theorem checked3984_3992 (i : Nat) (hl : 3984 ≤ i) (hh : i < 3992) :
    checkRoot i = true :=
  replay_split checked3984_3988 checked3988_3992 i hl hh
private theorem checked3992_3996 (i : Nat) (hl : 3992 ≤ i) (hh : i < 3996) :
    checkRoot i = true :=
  checkBlock_sound (start := 3992) (count := 4) rfl i hl hh
private theorem checked3996_4000 (i : Nat) (hl : 3996 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  checkBlock_sound (start := 3996) (count := 4) rfl i hl hh
private theorem checked3992_4000 (i : Nat) (hl : 3992 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  replay_split checked3992_3996 checked3996_4000 i hl hh
private theorem checked3984_4000 (i : Nat) (hl : 3984 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  replay_split checked3984_3992 checked3992_4000 i hl hh
private theorem checked3968_4000 (i : Nat) (hl : 3968 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  replay_split checked3968_3984 checked3984_4000 i hl hh
private theorem checked4000_4004 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4004) :
    checkRoot i = true :=
  checkBlock_sound (start := 4000) (count := 4) rfl i hl hh
private theorem checked4004_4008 (i : Nat) (hl : 4004 ≤ i) (hh : i < 4008) :
    checkRoot i = true :=
  checkBlock_sound (start := 4004) (count := 4) rfl i hl hh
private theorem checked4000_4008 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4008) :
    checkRoot i = true :=
  replay_split checked4000_4004 checked4004_4008 i hl hh
private theorem checked4008_4012 (i : Nat) (hl : 4008 ≤ i) (hh : i < 4012) :
    checkRoot i = true :=
  checkBlock_sound (start := 4008) (count := 4) rfl i hl hh
private theorem checked4012_4016 (i : Nat) (hl : 4012 ≤ i) (hh : i < 4016) :
    checkRoot i = true :=
  checkBlock_sound (start := 4012) (count := 4) rfl i hl hh
private theorem checked4008_4016 (i : Nat) (hl : 4008 ≤ i) (hh : i < 4016) :
    checkRoot i = true :=
  replay_split checked4008_4012 checked4012_4016 i hl hh
private theorem checked4000_4016 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4016) :
    checkRoot i = true :=
  replay_split checked4000_4008 checked4008_4016 i hl hh
private theorem checked4016_4020 (i : Nat) (hl : 4016 ≤ i) (hh : i < 4020) :
    checkRoot i = true :=
  checkBlock_sound (start := 4016) (count := 4) rfl i hl hh
private theorem checked4020_4024 (i : Nat) (hl : 4020 ≤ i) (hh : i < 4024) :
    checkRoot i = true :=
  checkBlock_sound (start := 4020) (count := 4) rfl i hl hh
private theorem checked4016_4024 (i : Nat) (hl : 4016 ≤ i) (hh : i < 4024) :
    checkRoot i = true :=
  replay_split checked4016_4020 checked4020_4024 i hl hh
private theorem checked4024_4028 (i : Nat) (hl : 4024 ≤ i) (hh : i < 4028) :
    checkRoot i = true :=
  checkBlock_sound (start := 4024) (count := 4) rfl i hl hh
private theorem checked4028_4032 (i : Nat) (hl : 4028 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  checkBlock_sound (start := 4028) (count := 4) rfl i hl hh
private theorem checked4024_4032 (i : Nat) (hl : 4024 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked4024_4028 checked4028_4032 i hl hh
private theorem checked4016_4032 (i : Nat) (hl : 4016 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked4016_4024 checked4024_4032 i hl hh
private theorem checked4000_4032 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked4000_4016 checked4016_4032 i hl hh
private theorem checked3968_4032 (i : Nat) (hl : 3968 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked3968_4000 checked4000_4032 i hl hh
private theorem checked4032_4036 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4036) :
    checkRoot i = true :=
  checkBlock_sound (start := 4032) (count := 4) rfl i hl hh
private theorem checked4036_4040 (i : Nat) (hl : 4036 ≤ i) (hh : i < 4040) :
    checkRoot i = true :=
  checkBlock_sound (start := 4036) (count := 4) rfl i hl hh
private theorem checked4032_4040 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4040) :
    checkRoot i = true :=
  replay_split checked4032_4036 checked4036_4040 i hl hh
private theorem checked4040_4044 (i : Nat) (hl : 4040 ≤ i) (hh : i < 4044) :
    checkRoot i = true :=
  checkBlock_sound (start := 4040) (count := 4) rfl i hl hh
private theorem checked4044_4048 (i : Nat) (hl : 4044 ≤ i) (hh : i < 4048) :
    checkRoot i = true :=
  checkBlock_sound (start := 4044) (count := 4) rfl i hl hh
private theorem checked4040_4048 (i : Nat) (hl : 4040 ≤ i) (hh : i < 4048) :
    checkRoot i = true :=
  replay_split checked4040_4044 checked4044_4048 i hl hh
private theorem checked4032_4048 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4048) :
    checkRoot i = true :=
  replay_split checked4032_4040 checked4040_4048 i hl hh
private theorem checked4048_4052 (i : Nat) (hl : 4048 ≤ i) (hh : i < 4052) :
    checkRoot i = true :=
  checkBlock_sound (start := 4048) (count := 4) rfl i hl hh
private theorem checked4052_4056 (i : Nat) (hl : 4052 ≤ i) (hh : i < 4056) :
    checkRoot i = true :=
  checkBlock_sound (start := 4052) (count := 4) rfl i hl hh
private theorem checked4048_4056 (i : Nat) (hl : 4048 ≤ i) (hh : i < 4056) :
    checkRoot i = true :=
  replay_split checked4048_4052 checked4052_4056 i hl hh
private theorem checked4056_4060 (i : Nat) (hl : 4056 ≤ i) (hh : i < 4060) :
    checkRoot i = true :=
  checkBlock_sound (start := 4056) (count := 4) rfl i hl hh
private theorem checked4060_4064 (i : Nat) (hl : 4060 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  checkBlock_sound (start := 4060) (count := 4) rfl i hl hh
private theorem checked4056_4064 (i : Nat) (hl : 4056 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  replay_split checked4056_4060 checked4060_4064 i hl hh
private theorem checked4048_4064 (i : Nat) (hl : 4048 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  replay_split checked4048_4056 checked4056_4064 i hl hh
private theorem checked4032_4064 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  replay_split checked4032_4048 checked4048_4064 i hl hh
private theorem checked4064_4068 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4068) :
    checkRoot i = true :=
  checkBlock_sound (start := 4064) (count := 4) rfl i hl hh
private theorem checked4068_4072 (i : Nat) (hl : 4068 ≤ i) (hh : i < 4072) :
    checkRoot i = true :=
  checkBlock_sound (start := 4068) (count := 4) rfl i hl hh
private theorem checked4064_4072 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4072) :
    checkRoot i = true :=
  replay_split checked4064_4068 checked4068_4072 i hl hh
private theorem checked4072_4076 (i : Nat) (hl : 4072 ≤ i) (hh : i < 4076) :
    checkRoot i = true :=
  checkBlock_sound (start := 4072) (count := 4) rfl i hl hh
private theorem checked4076_4080 (i : Nat) (hl : 4076 ≤ i) (hh : i < 4080) :
    checkRoot i = true :=
  checkBlock_sound (start := 4076) (count := 4) rfl i hl hh
private theorem checked4072_4080 (i : Nat) (hl : 4072 ≤ i) (hh : i < 4080) :
    checkRoot i = true :=
  replay_split checked4072_4076 checked4076_4080 i hl hh
private theorem checked4064_4080 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4080) :
    checkRoot i = true :=
  replay_split checked4064_4072 checked4072_4080 i hl hh
private theorem checked4080_4084 (i : Nat) (hl : 4080 ≤ i) (hh : i < 4084) :
    checkRoot i = true :=
  checkBlock_sound (start := 4080) (count := 4) rfl i hl hh
private theorem checked4084_4088 (i : Nat) (hl : 4084 ≤ i) (hh : i < 4088) :
    checkRoot i = true :=
  checkBlock_sound (start := 4084) (count := 4) rfl i hl hh
private theorem checked4080_4088 (i : Nat) (hl : 4080 ≤ i) (hh : i < 4088) :
    checkRoot i = true :=
  replay_split checked4080_4084 checked4084_4088 i hl hh
private theorem checked4088_4092 (i : Nat) (hl : 4088 ≤ i) (hh : i < 4092) :
    checkRoot i = true :=
  checkBlock_sound (start := 4088) (count := 4) rfl i hl hh
private theorem checked4092_4096 (i : Nat) (hl : 4092 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  checkBlock_sound (start := 4092) (count := 4) rfl i hl hh
private theorem checked4088_4096 (i : Nat) (hl : 4088 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4088_4092 checked4092_4096 i hl hh
private theorem checked4080_4096 (i : Nat) (hl : 4080 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4080_4088 checked4088_4096 i hl hh
private theorem checked4064_4096 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4064_4080 checked4080_4096 i hl hh
private theorem checked4032_4096 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4032_4064 checked4064_4096 i hl hh
private theorem checked3968_4096 (i : Nat) (hl : 3968 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked3968_4032 checked4032_4096 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3968 ≤ i)
    (hh : i < 4096) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3968_4096 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3968
