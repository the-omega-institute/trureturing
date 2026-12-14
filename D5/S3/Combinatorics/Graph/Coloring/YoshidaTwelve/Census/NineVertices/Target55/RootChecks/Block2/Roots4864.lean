/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4864
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4864.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4864

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5084), (1, leaf 5081)],
  branch [(0, leaf 5085), (1, leaf 5086)],
  branch [(0, leaf 5087), (1, leaf 5088)],
  branch [(0, leaf 5080), (1, leaf 5081)],
  branch [(0, leaf 5089), (1, leaf 5081)],
  branch [(0, leaf 5090), (1, leaf 5091)],
  branch [(0, leaf 5092), (1, leaf 5093)],
  branch [(0, leaf 5094), (1, leaf 5093)],
  branch [(0, leaf 5095), (1, leaf 5093)],
  branch [(0, leaf 5096), (1, leaf 5093)],
  branch [(0, leaf 5097), (1, leaf 5093)],
  branch [(0, leaf 5095), (1, leaf 5093)],
  branch [(0, leaf 5098), (128, leaf 5099)],
  branch [(0, leaf 5092), (1, leaf 5100)],
  branch [(0, leaf 5101), (1, leaf 5100)],
  branch [(0, leaf 5102), (16, leaf 5103)],
  branch [(0, leaf 5104), (1, leaf 5105)],
  branch [(0, leaf 5104), (1, leaf 5105)],
  branch [(0, leaf 5106), (1, leaf 5107)],
  branch [(0, leaf 5106), (1, leaf 5107)],
  branch [(0, leaf 5104), (1, leaf 5105)],
  branch [(0, leaf 5108), (1, leaf 5109)],
  branch [(0, leaf 5110), (1, leaf 5111)],
  branch [(0, leaf 5106), (1, leaf 5107)],
  branch [(0, leaf 5104), (1, leaf 5105)],
  branch [(0, leaf 5112), (1, leaf 5113)],
  branch [(0, leaf 5110), (1, leaf 5111)],
  branch [(0, leaf 5114), (1, leaf 5115)],
  branch [(0, leaf 5116), (1, leaf 5117), (3, leaf 5118), (7, leaf 5119), (15, leaf 5120)],
  branch [(0, leaf 5121), (1, leaf 5122)],
  branch [(0, leaf 5123), (1, leaf 5122)],
  branch [(0, leaf 5124), (1, leaf 5125)],
  branch [(0, leaf 5126), (1, leaf 5127)],
  branch [(0, leaf 5128), (1, leaf 5129)],
  branch [(0, leaf 5128), (1, leaf 5129)],
  branch [(0, leaf 5116), (1, leaf 5130)],
  branch [(0, leaf 5121), (1, leaf 5122)],
  branch [(0, leaf 5128), (1, leaf 5129)],
  branch [(0, leaf 5123), (1, leaf 5122)],
  branch [(0, leaf 5123), (1, leaf 5122)],
  branch [(0, leaf 5131), (1, leaf 5132)],
  branch [(0, leaf 5126), (1, leaf 5127)],
  branch [(0, leaf 5124), (1, leaf 5125)],
  branch [(0, leaf 5126), (1, leaf 5127)],
  branch [(0, leaf 5128), (1, leaf 5129)],
  branch [(0, leaf 5128), (1, leaf 5129)],
  branch [(0, leaf 5133), (1, leaf 5134)],
  branch [(0, leaf 5131), (1, leaf 5132)],
  branch [(0, leaf 5126), (1, leaf 5127)],
  branch [(0, leaf 5135), (128, leaf 5136), (129, leaf 5137), (131, leaf 5138)],
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5141), (1, leaf 5142)],
  branch [(0, leaf 5143), (1, leaf 5144)],
  branch [(0, leaf 5145), (1, leaf 5146)],
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5141), (1, leaf 5142)],
  branch [(0, leaf 5147), (1, leaf 5148)],
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5147), (1, leaf 5148)],
  branch [(0, leaf 5147), (1, leaf 5148)],
  branch [(0, leaf 5149), (1, leaf 5150)],
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5141), (1, leaf 5142)],
  branch [(0, leaf 5147), (1, leaf 5148)],
  branch [(0, leaf 5149), (1, leaf 5150)],
  branch [(0, leaf 5143), (1, leaf 5144)],
  branch [(0, leaf 5151), (1, leaf 5152)],
  branch [(0, leaf 5145), (1, leaf 5146)],
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5147), (1, leaf 5148)],
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5147), (1, leaf 5148)],
  branch [(0, leaf 5149), (1, leaf 5150)],
  branch [(0, leaf 5153), (1, leaf 5154)],
  branch [(0, leaf 5139), (1, leaf 5140)],
  branch [(0, leaf 5155), (1, leaf 5156)],
  branch [(0, leaf 5157), (1, leaf 5158)],
  branch [(0, leaf 5159), (1, leaf 5160)],
  branch [(0, leaf 5161), (1, leaf 5162)],
  branch [(0, leaf 5159), (1, leaf 5160)],
  branch [(0, leaf 5163), (1, leaf 5164)],
  branch [(0, leaf 5161), (1, leaf 5162)],
  branch [(0, leaf 5165), (1, leaf 5166)],
  branch [(0, leaf 5157), (1, leaf 5158)],
  branch [(0, leaf 5159), (1, leaf 5160)],
  branch [(0, leaf 5157), (1, leaf 5158)],
  branch [(0, leaf 5159), (1, leaf 5160)],
  branch [(0, leaf 5163), (1, leaf 5164)],
  branch [(0, leaf 5133), (1, leaf 5154)],
  branch [(0, leaf 5157), (1, leaf 5158)],
  branch [(0, leaf 5141), (1, leaf 5142)],
  branch [(0, leaf 5147), (1, leaf 5148)],
  branch [(0, leaf 5151), (1, leaf 5152)],
  branch [(0, leaf 5145), (1, leaf 5146)],
  branch [(0, leaf 5153), (1, leaf 5154)],
  branch [(0, leaf 5167), (1, leaf 5168)],
  branch [(0, leaf 5169), (1, leaf 5170)],
  branch [(0, leaf 5171), (1, leaf 5172)],
  branch [(0, leaf 5133), (1, leaf 5173)],
  branch [(0, leaf 5133), (1, leaf 5174)],
  branch [(0, leaf 5175), (1, leaf 5176)],
  branch [(0, leaf 5177), (1, leaf 5178)],
  branch [(0, leaf 5179), (1, leaf 5180)],
  branch [(0, leaf 5179), (1, leaf 5180)],
  branch [(0, leaf 5181), (1, leaf 5182)],
  branch [(0, leaf 5175), (1, leaf 5176)],
  branch [(0, leaf 5177), (1, leaf 5178)],
  branch [(0, leaf 5175), (1, leaf 5176)],
  branch [(0, leaf 5179), (1, leaf 5180)],
  branch [(0, leaf 5183), (1, leaf 5184)],
  branch [(0, leaf 5181), (1, leaf 5182)],
  branch [(0, leaf 5175), (1, leaf 5176)],
  branch [(0, leaf 5179), (1, leaf 5180)],
  branch [(0, leaf 5185), (1, leaf 5186)],
  branch [(0, leaf 5181), (1, leaf 5182)],
  branch [(0, leaf 5187), (128, leaf 5188), (129, leaf 5189), (131, leaf 5190)],
  branch [(0, leaf 5191), (1, leaf 5192)],
  branch [(0, leaf 5193), (1, leaf 5194)],
  branch [(0, leaf 5195), (1, leaf 5196)],
  branch [(0, leaf 5197), (1, leaf 5198)],
  branch [(0, leaf 5191), (1, leaf 5199)],
  branch [(0, leaf 5193), (1, leaf 5200)],
  branch [(0, leaf 5195), (1, leaf 5196)],
  branch [(0, leaf 5197), (1, leaf 5198)],
  branch [(0, leaf 5191), (1, leaf 5199)],
  branch [(0, leaf 5195), (1, leaf 5201)],
  branch [(0, leaf 5197), (1, leaf 5202)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4864) (leaf 0))

private theorem checked4864_4868 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4868) :
    checkRoot i = true :=
  checkBlock_sound (start := 4864) (count := 4) rfl i hl hh
private theorem checked4868_4872 (i : Nat) (hl : 4868 ≤ i) (hh : i < 4872) :
    checkRoot i = true :=
  checkBlock_sound (start := 4868) (count := 4) rfl i hl hh
private theorem checked4864_4872 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4872) :
    checkRoot i = true :=
  replay_split checked4864_4868 checked4868_4872 i hl hh
private theorem checked4872_4876 (i : Nat) (hl : 4872 ≤ i) (hh : i < 4876) :
    checkRoot i = true :=
  checkBlock_sound (start := 4872) (count := 4) rfl i hl hh
private theorem checked4876_4880 (i : Nat) (hl : 4876 ≤ i) (hh : i < 4880) :
    checkRoot i = true :=
  checkBlock_sound (start := 4876) (count := 4) rfl i hl hh
private theorem checked4872_4880 (i : Nat) (hl : 4872 ≤ i) (hh : i < 4880) :
    checkRoot i = true :=
  replay_split checked4872_4876 checked4876_4880 i hl hh
private theorem checked4864_4880 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4880) :
    checkRoot i = true :=
  replay_split checked4864_4872 checked4872_4880 i hl hh
private theorem checked4880_4884 (i : Nat) (hl : 4880 ≤ i) (hh : i < 4884) :
    checkRoot i = true :=
  checkBlock_sound (start := 4880) (count := 4) rfl i hl hh
private theorem checked4884_4888 (i : Nat) (hl : 4884 ≤ i) (hh : i < 4888) :
    checkRoot i = true :=
  checkBlock_sound (start := 4884) (count := 4) rfl i hl hh
private theorem checked4880_4888 (i : Nat) (hl : 4880 ≤ i) (hh : i < 4888) :
    checkRoot i = true :=
  replay_split checked4880_4884 checked4884_4888 i hl hh
private theorem checked4888_4892 (i : Nat) (hl : 4888 ≤ i) (hh : i < 4892) :
    checkRoot i = true :=
  checkBlock_sound (start := 4888) (count := 4) rfl i hl hh
private theorem checked4892_4896 (i : Nat) (hl : 4892 ≤ i) (hh : i < 4896) :
    checkRoot i = true :=
  checkBlock_sound (start := 4892) (count := 4) rfl i hl hh
private theorem checked4888_4896 (i : Nat) (hl : 4888 ≤ i) (hh : i < 4896) :
    checkRoot i = true :=
  replay_split checked4888_4892 checked4892_4896 i hl hh
private theorem checked4880_4896 (i : Nat) (hl : 4880 ≤ i) (hh : i < 4896) :
    checkRoot i = true :=
  replay_split checked4880_4888 checked4888_4896 i hl hh
private theorem checked4864_4896 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4896) :
    checkRoot i = true :=
  replay_split checked4864_4880 checked4880_4896 i hl hh
private theorem checked4896_4900 (i : Nat) (hl : 4896 ≤ i) (hh : i < 4900) :
    checkRoot i = true :=
  checkBlock_sound (start := 4896) (count := 4) rfl i hl hh
private theorem checked4900_4904 (i : Nat) (hl : 4900 ≤ i) (hh : i < 4904) :
    checkRoot i = true :=
  checkBlock_sound (start := 4900) (count := 4) rfl i hl hh
private theorem checked4896_4904 (i : Nat) (hl : 4896 ≤ i) (hh : i < 4904) :
    checkRoot i = true :=
  replay_split checked4896_4900 checked4900_4904 i hl hh
private theorem checked4904_4908 (i : Nat) (hl : 4904 ≤ i) (hh : i < 4908) :
    checkRoot i = true :=
  checkBlock_sound (start := 4904) (count := 4) rfl i hl hh
private theorem checked4908_4912 (i : Nat) (hl : 4908 ≤ i) (hh : i < 4912) :
    checkRoot i = true :=
  checkBlock_sound (start := 4908) (count := 4) rfl i hl hh
private theorem checked4904_4912 (i : Nat) (hl : 4904 ≤ i) (hh : i < 4912) :
    checkRoot i = true :=
  replay_split checked4904_4908 checked4908_4912 i hl hh
private theorem checked4896_4912 (i : Nat) (hl : 4896 ≤ i) (hh : i < 4912) :
    checkRoot i = true :=
  replay_split checked4896_4904 checked4904_4912 i hl hh
private theorem checked4912_4916 (i : Nat) (hl : 4912 ≤ i) (hh : i < 4916) :
    checkRoot i = true :=
  checkBlock_sound (start := 4912) (count := 4) rfl i hl hh
private theorem checked4916_4920 (i : Nat) (hl : 4916 ≤ i) (hh : i < 4920) :
    checkRoot i = true :=
  checkBlock_sound (start := 4916) (count := 4) rfl i hl hh
private theorem checked4912_4920 (i : Nat) (hl : 4912 ≤ i) (hh : i < 4920) :
    checkRoot i = true :=
  replay_split checked4912_4916 checked4916_4920 i hl hh
private theorem checked4920_4924 (i : Nat) (hl : 4920 ≤ i) (hh : i < 4924) :
    checkRoot i = true :=
  checkBlock_sound (start := 4920) (count := 4) rfl i hl hh
private theorem checked4924_4928 (i : Nat) (hl : 4924 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  checkBlock_sound (start := 4924) (count := 4) rfl i hl hh
private theorem checked4920_4928 (i : Nat) (hl : 4920 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  replay_split checked4920_4924 checked4924_4928 i hl hh
private theorem checked4912_4928 (i : Nat) (hl : 4912 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  replay_split checked4912_4920 checked4920_4928 i hl hh
private theorem checked4896_4928 (i : Nat) (hl : 4896 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  replay_split checked4896_4912 checked4912_4928 i hl hh
private theorem checked4864_4928 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  replay_split checked4864_4896 checked4896_4928 i hl hh
private theorem checked4928_4932 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4932) :
    checkRoot i = true :=
  checkBlock_sound (start := 4928) (count := 4) rfl i hl hh
private theorem checked4932_4936 (i : Nat) (hl : 4932 ≤ i) (hh : i < 4936) :
    checkRoot i = true :=
  checkBlock_sound (start := 4932) (count := 4) rfl i hl hh
private theorem checked4928_4936 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4936) :
    checkRoot i = true :=
  replay_split checked4928_4932 checked4932_4936 i hl hh
private theorem checked4936_4940 (i : Nat) (hl : 4936 ≤ i) (hh : i < 4940) :
    checkRoot i = true :=
  checkBlock_sound (start := 4936) (count := 4) rfl i hl hh
private theorem checked4940_4944 (i : Nat) (hl : 4940 ≤ i) (hh : i < 4944) :
    checkRoot i = true :=
  checkBlock_sound (start := 4940) (count := 4) rfl i hl hh
private theorem checked4936_4944 (i : Nat) (hl : 4936 ≤ i) (hh : i < 4944) :
    checkRoot i = true :=
  replay_split checked4936_4940 checked4940_4944 i hl hh
private theorem checked4928_4944 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4944) :
    checkRoot i = true :=
  replay_split checked4928_4936 checked4936_4944 i hl hh
private theorem checked4944_4948 (i : Nat) (hl : 4944 ≤ i) (hh : i < 4948) :
    checkRoot i = true :=
  checkBlock_sound (start := 4944) (count := 4) rfl i hl hh
private theorem checked4948_4952 (i : Nat) (hl : 4948 ≤ i) (hh : i < 4952) :
    checkRoot i = true :=
  checkBlock_sound (start := 4948) (count := 4) rfl i hl hh
private theorem checked4944_4952 (i : Nat) (hl : 4944 ≤ i) (hh : i < 4952) :
    checkRoot i = true :=
  replay_split checked4944_4948 checked4948_4952 i hl hh
private theorem checked4952_4956 (i : Nat) (hl : 4952 ≤ i) (hh : i < 4956) :
    checkRoot i = true :=
  checkBlock_sound (start := 4952) (count := 4) rfl i hl hh
private theorem checked4956_4960 (i : Nat) (hl : 4956 ≤ i) (hh : i < 4960) :
    checkRoot i = true :=
  checkBlock_sound (start := 4956) (count := 4) rfl i hl hh
private theorem checked4952_4960 (i : Nat) (hl : 4952 ≤ i) (hh : i < 4960) :
    checkRoot i = true :=
  replay_split checked4952_4956 checked4956_4960 i hl hh
private theorem checked4944_4960 (i : Nat) (hl : 4944 ≤ i) (hh : i < 4960) :
    checkRoot i = true :=
  replay_split checked4944_4952 checked4952_4960 i hl hh
private theorem checked4928_4960 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4960) :
    checkRoot i = true :=
  replay_split checked4928_4944 checked4944_4960 i hl hh
private theorem checked4960_4964 (i : Nat) (hl : 4960 ≤ i) (hh : i < 4964) :
    checkRoot i = true :=
  checkBlock_sound (start := 4960) (count := 4) rfl i hl hh
private theorem checked4964_4968 (i : Nat) (hl : 4964 ≤ i) (hh : i < 4968) :
    checkRoot i = true :=
  checkBlock_sound (start := 4964) (count := 4) rfl i hl hh
private theorem checked4960_4968 (i : Nat) (hl : 4960 ≤ i) (hh : i < 4968) :
    checkRoot i = true :=
  replay_split checked4960_4964 checked4964_4968 i hl hh
private theorem checked4968_4972 (i : Nat) (hl : 4968 ≤ i) (hh : i < 4972) :
    checkRoot i = true :=
  checkBlock_sound (start := 4968) (count := 4) rfl i hl hh
private theorem checked4972_4976 (i : Nat) (hl : 4972 ≤ i) (hh : i < 4976) :
    checkRoot i = true :=
  checkBlock_sound (start := 4972) (count := 4) rfl i hl hh
private theorem checked4968_4976 (i : Nat) (hl : 4968 ≤ i) (hh : i < 4976) :
    checkRoot i = true :=
  replay_split checked4968_4972 checked4972_4976 i hl hh
private theorem checked4960_4976 (i : Nat) (hl : 4960 ≤ i) (hh : i < 4976) :
    checkRoot i = true :=
  replay_split checked4960_4968 checked4968_4976 i hl hh
private theorem checked4976_4980 (i : Nat) (hl : 4976 ≤ i) (hh : i < 4980) :
    checkRoot i = true :=
  checkBlock_sound (start := 4976) (count := 4) rfl i hl hh
private theorem checked4980_4984 (i : Nat) (hl : 4980 ≤ i) (hh : i < 4984) :
    checkRoot i = true :=
  checkBlock_sound (start := 4980) (count := 4) rfl i hl hh
private theorem checked4976_4984 (i : Nat) (hl : 4976 ≤ i) (hh : i < 4984) :
    checkRoot i = true :=
  replay_split checked4976_4980 checked4980_4984 i hl hh
private theorem checked4984_4988 (i : Nat) (hl : 4984 ≤ i) (hh : i < 4988) :
    checkRoot i = true :=
  checkBlock_sound (start := 4984) (count := 4) rfl i hl hh
private theorem checked4988_4992 (i : Nat) (hl : 4988 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  checkBlock_sound (start := 4988) (count := 4) rfl i hl hh
private theorem checked4984_4992 (i : Nat) (hl : 4984 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4984_4988 checked4988_4992 i hl hh
private theorem checked4976_4992 (i : Nat) (hl : 4976 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4976_4984 checked4984_4992 i hl hh
private theorem checked4960_4992 (i : Nat) (hl : 4960 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4960_4976 checked4976_4992 i hl hh
private theorem checked4928_4992 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4928_4960 checked4960_4992 i hl hh
private theorem checked4864_4992 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4864_4928 checked4928_4992 i hl hh

theorem covered (i : Nat) (hl : 4864 ≤ i)
    (hh : i < 4992) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4864_4992 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4864
