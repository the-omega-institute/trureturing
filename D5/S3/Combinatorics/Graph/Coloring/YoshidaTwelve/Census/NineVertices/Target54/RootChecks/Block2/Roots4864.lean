/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4864
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4864.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4864

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6023), (1, leaf 6020)],
  branch [(0, leaf 6024), (1, leaf 6025)],
  branch [(0, leaf 6026), (1, leaf 6027)],
  branch [(0, leaf 6019), (1, leaf 6020)],
  branch [(0, leaf 6028), (1, leaf 6020)],
  branch [(0, leaf 6029), (1, leaf 6030)],
  branch [(0, leaf 6031), (1, leaf 6032), (4, leaf 6033)],
  branch [(0, leaf 6034), (1, leaf 6035)],
  branch [(0, leaf 6036), (1, leaf 6037)],
  branch [(0, leaf 6038), (16, leaf 6039)],
  branch [(0, leaf 6036), (1, leaf 6035)],
  branch [(0, leaf 6040), (16, leaf 6041)],
  branch [(0, leaf 6042), (16, leaf 6043), (128, leaf 6044)],
  branch [(0, leaf 6045), (1, leaf 6046)],
  branch [(0, leaf 6047), (1, leaf 6048)],
  branch [(0, leaf 6047), (1, leaf 6049)],
  branch [(0, leaf 6050), (1, leaf 6051), (3, leaf 6052)],
  branch [(0, leaf 6053), (1, leaf 6054), (3, leaf 6052)],
  branch [(0, leaf 6055), (1, leaf 6056)],
  branch [(0, leaf 6055), (1, leaf 6056)],
  branch [(0, leaf 6057), (1, leaf 6058)],
  branch [(0, leaf 6059), (1, leaf 6060)],
  branch [(0, leaf 6061), (1, leaf 6062)],
  branch [(0, leaf 6055), (1, leaf 6056)],
  branch [(0, leaf 6057), (1, leaf 6058)],
  branch [(0, leaf 6063), (1, leaf 6064)],
  branch [(0, leaf 6061), (1, leaf 6062)],
  branch [(0, leaf 6065), (1, leaf 6066)],
  branch [(0, leaf 6067), (1, leaf 6068), (3, leaf 6069), (7, leaf 6070), (15, leaf 6071)],
  branch [(0, leaf 6072), (1, leaf 6073)],
  branch [(0, leaf 6074), (1, leaf 6073)],
  branch [(0, leaf 6075), (1, leaf 6076)],
  branch [(0, leaf 6077), (1, leaf 6078)],
  branch [(0, leaf 6079), (1, leaf 6080)],
  branch [(0, leaf 6079), (1, leaf 6080)],
  branch [(0, leaf 6067), (1, leaf 6081)],
  branch [(0, leaf 6072), (1, leaf 6073)],
  branch [(0, leaf 6079), (1, leaf 6080)],
  branch [(0, leaf 6074), (1, leaf 6073)],
  branch [(0, leaf 6074), (1, leaf 6073)],
  branch [(0, leaf 6082), (1, leaf 6083)],
  branch [(0, leaf 6077), (1, leaf 6078)],
  branch [(0, leaf 6075), (1, leaf 6076)],
  branch [(0, leaf 6077), (1, leaf 6078)],
  branch [(0, leaf 6079), (1, leaf 6080)],
  branch [(0, leaf 6079), (1, leaf 6080)],
  branch [(0, leaf 6084), (1, leaf 6085)],
  branch [(0, leaf 6082), (1, leaf 6083)],
  branch [(0, leaf 6077), (1, leaf 6078)],
  branch [(0, leaf 6086), (128, leaf 6087), (129, leaf 6088), (131, leaf 6089)],
  branch [(0, leaf 6090), (1, leaf 6091)],
  branch [(0, leaf 6092), (1, leaf 6093)],
  branch [(0, leaf 6094), (1, leaf 6095)],
  branch [(0, leaf 6096), (1, leaf 6097)],
  branch [(0, leaf 6090), (1, leaf 6091)],
  branch [(0, leaf 6092), (1, leaf 6093)],
  branch [(0, leaf 6098), (1, leaf 6099)],
  branch [(0, leaf 6090), (1, leaf 6091)],
  branch [(0, leaf 6098), (1, leaf 6099)],
  branch [(0, leaf 6098), (1, leaf 6099)],
  branch [(0, leaf 6100), (1, leaf 6101)],
  branch [(0, leaf 6090), (1, leaf 6091)],
  branch [(0, leaf 6092), (1, leaf 6093)],
  branch [(0, leaf 6098), (1, leaf 6099)],
  branch [(0, leaf 6100), (1, leaf 6101)],
  branch [(0, leaf 6094), (1, leaf 6095)],
  branch [(0, leaf 6102), (1, leaf 6103)],
  branch [(0, leaf 6096), (1, leaf 6097)],
  branch [(0, leaf 6090), (1, leaf 6091)],
  branch [(0, leaf 6098), (1, leaf 6099)],
  branch [(0, leaf 6090), (1, leaf 6091)],
  branch [(0, leaf 6090), (1, leaf 6091)],
  branch [(0, leaf 6098), (1, leaf 6099)],
  branch [(0, leaf 6100), (1, leaf 6101)],
  branch [(0, leaf 6104), (1, leaf 6066)],
  branch [(0, leaf 6090), (1, leaf 6091)],
  branch [(0, leaf 6105), (1, leaf 6106)],
  branch [(0, leaf 6107), (1, leaf 6108)],
  branch [(0, leaf 6109), (1, leaf 6110)],
  branch [(0, leaf 6111), (1, leaf 6112)],
  branch [(0, leaf 6109), (1, leaf 6110)],
  branch [(0, leaf 6113), (1, leaf 6114)],
  branch [(0, leaf 6111), (1, leaf 6112)],
  branch [(0, leaf 6115), (1, leaf 6116)],
  branch [(0, leaf 6107), (1, leaf 6108)],
  branch [(0, leaf 6109), (1, leaf 6110)],
  branch [(0, leaf 6107), (1, leaf 6108)],
  branch [(0, leaf 6109), (1, leaf 6110)],
  branch [(0, leaf 6113), (1, leaf 6114)],
  branch [(0, leaf 6117), (1, leaf 6118)],
  branch [(0, leaf 6107), (1, leaf 6108)],
  branch [(0, leaf 6119), (1, leaf 6120)],
  branch [(0, leaf 6098), (1, leaf 6121)],
  branch [(0, leaf 6102), (1, leaf 6103)],
  branch [(0, leaf 6096), (1, leaf 6097)],
  branch [(0, leaf 6122), (1, leaf 6066)],
  branch [(0, leaf 6123), (1, leaf 6124)],
  branch [(0, leaf 6125), (1, leaf 6126)],
  branch [(0, leaf 6127), (1, leaf 6128)],
  branch [(0, leaf 6117), (1, leaf 6118)],
  branch [(0, leaf 6117), (1, leaf 6118)],
  branch [(0, leaf 6129), (1, leaf 6130)],
  branch [(0, leaf 6131), (1, leaf 6132)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6135), (1, leaf 6136)],
  branch [(0, leaf 6129), (1, leaf 6130)],
  branch [(0, leaf 6131), (1, leaf 6132)],
  branch [(0, leaf 6129), (1, leaf 6130)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6137), (1, leaf 6138)],
  branch [(0, leaf 6135), (1, leaf 6136)],
  branch [(0, leaf 6129), (1, leaf 6130)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6139), (1, leaf 6138)],
  branch [(0, leaf 6135), (1, leaf 6136)],
  branch [(0, leaf 6140), (128, leaf 6141), (129, leaf 6138)],
  branch [(0, leaf 6142), (1, leaf 6143)],
  branch [(0, leaf 6144), (1, leaf 6145)],
  branch [(0, leaf 6146), (1, leaf 6147)],
  branch [(0, leaf 6148), (1, leaf 6149)],
  branch [(0, leaf 6142), (1, leaf 6150)],
  branch [(0, leaf 6144), (1, leaf 6151)],
  branch [(0, leaf 6146), (1, leaf 6147)],
  branch [(0, leaf 6148), (1, leaf 6149)],
  branch [(0, leaf 6142), (1, leaf 6150)],
  branch [(0, leaf 6146), (1, leaf 6152)],
  branch [(0, leaf 6148), (1, leaf 6153)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4864 ≤ i)
    (hh : i < 4992) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4864_4992 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4864
