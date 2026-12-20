/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4864
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4864.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4864

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 8779), (1, leaf 8727)],
  branch [(0, leaf 8732), (1, leaf 8780)],
  branch [(0, leaf 8781), (1, leaf 8782)],
  branch [(0, leaf 8777), (1, leaf 8725)],
  branch [(0, leaf 8778), (1, leaf 8753)],
  branch [(0, leaf 8783), (1, leaf 8784)],
  branch [(0, leaf 8785), (1, leaf 8786)],
  branch [(0, leaf 8787), (1, leaf 8786)],
  branch [(0, leaf 8788), (1, leaf 8786)],
  branch [(0, leaf 8789), (16, leaf 8790)],
  branch [(0, leaf 8788), (1, leaf 8786)],
  branch [(0, leaf 8791), (16, leaf 8790)],
  branch [(0, leaf 8792), (16, leaf 8790), (128, leaf 8793)],
  branch [(0, leaf 8785), (1, leaf 8786)],
  branch [(0, leaf 8788), (1, leaf 8786)],
  branch [(0, leaf 8788), (1, leaf 8786)],
  branch [(0, leaf 8794), (1, leaf 8795)],
  branch [(0, leaf 8796), (1, leaf 8797), (3, leaf 8798)],
  branch [(0, leaf 8799), (1, leaf 8800)],
  branch [(0, leaf 8799), (1, leaf 8800)],
  branch [(0, leaf 8794), (1, leaf 8795)],
  branch [(0, leaf 8801), (1, leaf 8802)],
  branch [(0, leaf 8803), (1, leaf 8804)],
  branch [(0, leaf 8799), (1, leaf 8800)],
  branch [(0, leaf 8794), (1, leaf 8795)],
  branch [(0, leaf 8805), (1, leaf 8806)],
  branch [(0, leaf 8803), (1, leaf 8804)],
  branch [(0, leaf 8807), (1, leaf 8808)],
  branch [(0, leaf 8809), (1, leaf 8810), (3, leaf 8811), (7, leaf 8812), (15, leaf 8813)],
  branch [(0, leaf 8814), (1, leaf 8815)],
  branch [(0, leaf 8816), (1, leaf 8815)],
  branch [(0, leaf 8817), (1, leaf 8818)],
  branch [(0, leaf 8819), (1, leaf 8820)],
  branch [(0, leaf 8821), (1, leaf 8822)],
  branch [(0, leaf 8823), (1, leaf 8822)],
  branch [(0, leaf 8809), (1, leaf 8810), (3, leaf 8824)],
  branch [(0, leaf 8814), (1, leaf 8815)],
  branch [(0, leaf 8823), (1, leaf 8822)],
  branch [(0, leaf 8816), (1, leaf 8815)],
  branch [(0, leaf 8816), (1, leaf 8815)],
  branch [(0, leaf 8825), (1, leaf 8826)],
  branch [(0, leaf 8819), (1, leaf 8820)],
  branch [(0, leaf 8817), (1, leaf 8818)],
  branch [(0, leaf 8819), (1, leaf 8820)],
  branch [(0, leaf 8821), (1, leaf 8822)],
  branch [(0, leaf 8823), (1, leaf 8822)],
  branch [(0, leaf 8827), (1, leaf 8828)],
  branch [(0, leaf 8825), (1, leaf 8826)],
  branch [(0, leaf 8819), (1, leaf 8820)],
  branch [(0, leaf 8829), (128, leaf 8830), (129, leaf 8831), (131, leaf 8832)],
  branch [(0, leaf 8833), (1, leaf 8834)],
  branch [(0, leaf 8835), (1, leaf 8836)],
  branch [(0, leaf 8837), (1, leaf 8838)],
  branch [(0, leaf 8839), (1, leaf 8840)],
  branch [(0, leaf 8833), (1, leaf 8834)],
  branch [(0, leaf 8835), (1, leaf 8836)],
  branch [(0, leaf 8841), (1, leaf 8842)],
  branch [(0, leaf 8833), (1, leaf 8834)],
  branch [(0, leaf 8841), (1, leaf 8842)],
  branch [(0, leaf 8841), (1, leaf 8842)],
  branch [(0, leaf 8843), (1, leaf 8844)],
  branch [(0, leaf 8833), (1, leaf 8834)],
  branch [(0, leaf 8835), (1, leaf 8836)],
  branch [(0, leaf 8841), (1, leaf 8842)],
  branch [(0, leaf 8843), (1, leaf 8844)],
  branch [(0, leaf 8837), (1, leaf 8838)],
  branch [(0, leaf 8845), (1, leaf 8846)],
  branch [(0, leaf 8839), (1, leaf 8840)],
  branch [(0, leaf 8833), (1, leaf 8834)],
  branch [(0, leaf 8841), (1, leaf 8842)],
  branch [(0, leaf 8833), (1, leaf 8834)],
  branch [(0, leaf 8833), (1, leaf 8834)],
  branch [(0, leaf 8841), (1, leaf 8842)],
  branch [(0, leaf 8843), (1, leaf 8844)],
  branch [(0, leaf 8847), (1, leaf 8848)],
  branch [(0, leaf 8833), (1, leaf 8834)],
  branch [(0, leaf 8849), (1, leaf 8850)],
  branch [(0, leaf 8851), (1, leaf 8852)],
  branch [(0, leaf 8853), (1, leaf 8854)],
  branch [(0, leaf 8855), (1, leaf 8856)],
  branch [(0, leaf 8853), (1, leaf 8854)],
  branch [(0, leaf 8857), (1, leaf 8858)],
  branch [(0, leaf 8855), (1, leaf 8859)],
  branch [(0, leaf 8860), (1, leaf 8861)],
  branch [(0, leaf 8851), (1, leaf 8852)],
  branch [(0, leaf 8853), (1, leaf 8854)],
  branch [(0, leaf 8851), (1, leaf 8852)],
  branch [(0, leaf 8853), (1, leaf 8854)],
  branch [(0, leaf 8857), (1, leaf 8858)],
  branch [(0, leaf 8862), (1, leaf 8863)],
  branch [(0, leaf 8851), (1, leaf 8852)],
  branch [(0, leaf 8864), (1, leaf 8865)],
  branch [(0, leaf 8866), (1, leaf 8867)],
  branch [(0, leaf 8868), (1, leaf 8869)],
  branch [(0, leaf 8870), (1, leaf 8871)],
  branch [(0, leaf 8847), (1, leaf 8872)],
  branch [(0, leaf 8873), (1, leaf 8874)],
  branch [(0, leaf 8875), (1, leaf 8876)],
  branch [(0, leaf 8877), (1, leaf 8878)],
  branch [(0, leaf 8873), (1, leaf 8874)],
  branch [(0, leaf 8879), (1, leaf 8880), (2, leaf 8881)],
  branch [(0, leaf 8882), (1, leaf 8883)],
  branch [(0, leaf 8884), (1, leaf 8885)],
  branch [(0, leaf 8886), (1, leaf 8887)],
  branch [(0, leaf 8886), (1, leaf 8887)],
  branch [(0, leaf 8888), (1, leaf 8889)],
  branch [(0, leaf 8882), (1, leaf 8883)],
  branch [(0, leaf 8884), (1, leaf 8885)],
  branch [(0, leaf 8882), (1, leaf 8883)],
  branch [(0, leaf 8886), (1, leaf 8887)],
  branch [(0, leaf 8890), (1, leaf 8891)],
  branch [(0, leaf 8888), (1, leaf 8889)],
  branch [(0, leaf 8882), (1, leaf 8883)],
  branch [(0, leaf 8886), (1, leaf 8887)],
  branch [(0, leaf 8892), (1, leaf 8893)],
  branch [(0, leaf 8888), (1, leaf 8889)],
  branch [(0, leaf 8894), (128, leaf 8895), (129, leaf 8896), (131, leaf 8897)],
  branch [(0, leaf 8898), (1, leaf 8899), (3, leaf 8900)],
  branch [(0, leaf 8901), (1, leaf 8902), (3, leaf 8903)],
  branch [(0, leaf 8904), (1, leaf 8905)],
  branch [(0, leaf 8906), (1, leaf 8907)],
  branch [(0, leaf 8908), (1, leaf 8909)],
  branch [(0, leaf 8910), (1, leaf 8911), (3, leaf 8912)],
  branch [(0, leaf 8904), (1, leaf 8905)],
  branch [(0, leaf 8906), (1, leaf 8907)],
  branch [(0, leaf 8913), (1, leaf 8909)],
  branch [(0, leaf 8914), (1, leaf 8915), (3, leaf 8916)],
  branch [(0, leaf 8917), (1, leaf 8918), (3, leaf 8919)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4864
