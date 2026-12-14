/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3968
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3968.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3968

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 7843), (1, leaf 7844)],
  branch [(0, leaf 7845), (1, leaf 7846), (3, leaf 7847), (7, leaf 7848), (15, leaf 7842)],
  branch [(0, leaf 7849), (1, leaf 7850), (3, leaf 7851), (7, leaf 7852), (15, leaf 7853)],
  branch [(0, leaf 7854), (1, leaf 7855), (3, leaf 7847), (7, leaf 7856), (15, leaf 7857)],
  branch [(0, leaf 7858), (1, leaf 7859)],
  branch [(0, leaf 7836), (1, leaf 7837)],
  branch [(0, leaf 7860), (1, leaf 7861), (2, leaf 7862), (3, leaf 7840), (7, leaf 7863), (15, leaf
    7842)],
  branch [(0, leaf 7843), (1, leaf 7844)],
  branch [(0, leaf 7864), (1, leaf 7865)],
  branch [(0, leaf 7845), (1, leaf 7846), (3, leaf 7847), (7, leaf 7866), (15, leaf 7842)],
  branch [(0, leaf 7843), (1, leaf 7844)],
  branch [(0, leaf 7867), (1, leaf 7868)],
  branch [(0, leaf 7836), (1, leaf 7837)],
  branch [(0, leaf 7860), (1, leaf 7861), (2, leaf 7862), (3, leaf 7840), (7, leaf 7869), (23, leaf 7870),
    (55, leaf 7871), (119, leaf 7872), (247, branch [(0, leaf 2980), (1, leaf 2981)]), (255, leaf 7842)],
  branch [(0, leaf 7873), (128, branch [(0, leaf 2982), (1, leaf 2983)]), (129, leaf 7874), (130, leaf
    7875), (131, leaf 7876), (132, leaf 7877), (136, leaf 7878), (144, leaf 7879), (160, leaf 7880), (192,
    leaf 7881)],
  branch [(0, leaf 7882), (1, leaf 7883)],
  branch [(0, leaf 7884), (1, leaf 7885)],
  branch [(0, leaf 7884), (1, leaf 7885)],
  branch [(0, leaf 7886), (1, leaf 7887)],
  branch [(0, leaf 7888), (1, leaf 7889)],
  branch [(0, leaf 7886), (1, leaf 7887)],
  branch [(0, leaf 7890), (1, leaf 7891)],
  branch [(0, leaf 7888), (1, leaf 7892)],
  branch [(0, leaf 7890), (1, leaf 7891)],
  branch [(0, leaf 7893), (1, leaf 7894)],
  branch [(0, leaf 7882), (1, leaf 7883)],
  branch [(0, leaf 7884), (1, leaf 7885)],
  branch [(0, leaf 7886), (1, leaf 7887)],
  branch [(0, leaf 7888), (1, leaf 7895)],
  branch [(0, leaf 7884), (1, leaf 7885)],
  branch [(0, leaf 7888), (1, leaf 7895)],
  branch [(0, leaf 7886), (1, leaf 7887)],
  branch [(0, leaf 7888), (1, leaf 7895)],
  branch [(0, leaf 7890), (1, leaf 7891)],
  branch [(0, leaf 7896), (1, leaf 7897)],
  branch [(0, leaf 7882), (1, leaf 7883)],
  branch [(0, leaf 7884), (1, leaf 7885)],
  branch [(0, leaf 7888), (1, leaf 7895)],
  branch [(0, leaf 7898), (128, leaf 7899), (129, leaf 7900), (131, leaf 7901), (135, leaf 7902)],
  branch [(0, leaf 7903), (1, leaf 7904)],
  branch [(0, leaf 7905), (1, leaf 7906)],
  branch [(0, leaf 7907), (1, leaf 7908)],
  branch [(0, leaf 7909), (1, leaf 7910)],
  branch [(0, leaf 7903), (1, leaf 7904)],
  branch [(0, leaf 7905), (1, leaf 7906)],
  branch [(0, leaf 7907), (1, leaf 7908)],
  branch [(0, leaf 7911), (1, leaf 7912)],
  branch [(0, leaf 7903), (1, leaf 7904)],
  branch [(0, leaf 7905), (1, leaf 7906)],
  branch [(0, leaf 7907), (1, leaf 7908)],
  branch [(0, leaf 7907), (1, leaf 7908)],
  branch [(0, leaf 7907), (1, leaf 7908)],
  branch [(0, leaf 7911), (1, leaf 7913)],
  branch [(0, leaf 7914), (1, leaf 7915)],
  branch [(0, leaf 7909), (1, leaf 7910)],
  branch [(0, leaf 7903), (1, leaf 7904)],
  branch [(0, leaf 7905), (1, leaf 7906)],
  branch [(0, leaf 7907), (1, leaf 7908)],
  branch [(0, leaf 7911), (1, leaf 7912)],
  branch [(0, leaf 7916), (128, leaf 7917), (129, leaf 7918), (131, leaf 7919)],
  branch [(0, leaf 7836), (1, leaf 7837)],
  branch [(0, leaf 7920), (1, leaf 7921), (3, leaf 7922), (7, leaf 7848), (15, leaf 7842)],
  branch [(0, leaf 7923), (1, leaf 7924)],
  branch [(0, leaf 7836), (1, leaf 7837)],
  branch [(0, leaf 7920), (1, leaf 7921), (3, leaf 7922), (7, leaf 7925), (15, leaf 7842)],
  branch [(0, leaf 7926), (1, leaf 7927)],
  branch [(0, leaf 7928), (1, leaf 7929)],
  branch [(0, leaf 7926), (1, leaf 7927)],
  branch [(0, leaf 7867), (1, leaf 7868)],
  branch [(0, leaf 7836), (1, leaf 7837)],
  branch [(0, leaf 7930), (1, leaf 7931)],
  branch [(0, leaf 7932), (1, leaf 7933)],
  branch [(0, leaf 7934), (1, leaf 7935)],
  branch [(0, leaf 7936), (1, leaf 7937)],
  branch [(0, leaf 7930), (1, leaf 7931)],
  branch [(0, leaf 7932), (1, leaf 7933)],
  branch [(0, leaf 7934), (1, leaf 7935)],
  branch [(0, leaf 7938), (1, leaf 7939)],
  branch [(0, leaf 7940), (1, leaf 7941)],
  branch [(0, leaf 7930), (1, leaf 7931)],
  branch [(0, leaf 7942), (1, leaf 7943)],
  branch [(0, leaf 7944), (1, leaf 7945)],
  branch [(0, leaf 7946), (1, leaf 7947)],
  branch [(0, leaf 7948), (1, leaf 7949)],
  branch [(0, leaf 7950), (1, leaf 7951)],
  branch [(0, leaf 7952), (1, leaf 7953)],
  branch [(0, leaf 7954), (1, leaf 7955)],
  branch [(0, leaf 7956), (1, leaf 7943)],
  branch [(0, leaf 7948), (1, leaf 7949)],
  branch [(0, leaf 7950), (1, leaf 7951)],
  branch [(0, leaf 7952), (1, leaf 7953)],
  branch [(0, leaf 7954), (1, leaf 7955)],
  branch [(0, leaf 7957), (1, leaf 7943)],
  branch [(0, leaf 7950), (1, leaf 7951)],
  branch [(0, leaf 7952), (1, leaf 7953)],
  branch [(0, leaf 7954), (1, leaf 7958)],
  branch [(0, leaf 7959), (1, leaf 7943)],
  branch [(0, leaf 7960), (1, leaf 7961)],
  branch [(0, leaf 7946), (1, leaf 7947)],
  branch [(0, leaf 7948), (1, leaf 7949)],
  branch [(0, leaf 7962), (2, leaf 7963)],
  branch [(0, leaf 7858), (1, leaf 7859)],
  branch [(0, leaf 7964), (1, leaf 7868)],
  branch [(0, leaf 7965), (1, leaf 7966), (2, leaf 7967), (3, leaf 7968), (7, leaf 7969), (15, leaf
    7970)],
  branch [(0, leaf 7843), (1, leaf 7844)],
  branch [(0, leaf 7867), (1, leaf 7868)],
  branch [(0, leaf 7893), (1, leaf 7894)],
  branch [(0, leaf 7971), (1, leaf 7972)],
  branch [(0, leaf 7896), (1, leaf 7897)],
  branch [(0, leaf 7973), (1, leaf 7974)],
  branch [(0, leaf 7975), (1, leaf 7976)],
  branch [(0, leaf 7973), (1, leaf 7974)],
  branch [(0, leaf 7977), (1, leaf 7978)],
  branch [(0, leaf 7914), (1, leaf 7915)],
  branch [(0, leaf 7977), (1, leaf 7978)],
  branch [(0, leaf 7979), (1, leaf 7980)],
  branch [(0, leaf 7867), (1, leaf 7868)],
  branch [(0, leaf 7940), (1, leaf 7941)],
  branch [(0, leaf 7981), (1, leaf 7982)],
  branch [(0, leaf 7960), (1, leaf 7961)],
  branch [(0, leaf 7983), (1, leaf 7984), (2, leaf 7985)],
  branch [(0, leaf 7986), (1, leaf 7987)],
  branch [(0, leaf 7988), (1, leaf 7989)],
  branch [(0, leaf 7990), (1, leaf 7991)],
  branch [(0, leaf 7992), (1, leaf 7993)],
  branch [(0, leaf 7990), (1, leaf 7991)],
  branch [(0, leaf 7994), (1, leaf 7993)],
  branch [(0, leaf 7995), (1, leaf 7996)]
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

theorem covered (i : Nat) (hl : 3968 ≤ i)
    (hh : i < 4096) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3968_4096 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3968
