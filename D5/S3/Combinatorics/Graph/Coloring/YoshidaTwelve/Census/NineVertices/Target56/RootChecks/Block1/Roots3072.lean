/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3072
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3072.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3072

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6744), (1, leaf 6739)],
  branch [(0, leaf 5067), (1, leaf 6765), (3, leaf 6746), (7, leaf 6747)],
  branch [(0, leaf 6742), (1, leaf 6743)],
  branch [(0, leaf 6748), (1, leaf 6739)],
  branch [(0, leaf 6749), (1, leaf 6739)],
  branch [(0, leaf 5003), (1, leaf 6766)],
  branch [(0, leaf 6760), (1, leaf 6761)],
  branch [(0, leaf 6762), (1, leaf 6763)],
  branch [(0, leaf 6740), (1, leaf 6741)],
  branch [(0, leaf 6742), (1, leaf 6743)],
  branch [(0, leaf 6767), (2, leaf 6768)],
  branch [(0, leaf 6769), (128, leaf 6770), (129, leaf 6771), (131, leaf 6772)],
  branch [(0, leaf 6773), (1, leaf 6774), (3, leaf 6775), (7, leaf 6776), (15, leaf 6777), (19, leaf
    6778), (31, leaf 6779), (51, leaf 6780), (63, leaf 6781), (127, leaf 6782), (255, branch [(0, leaf
    2960), (1, leaf 2961)])],
  branch [(0, leaf 6783), (1, leaf 6784), (3, leaf 6785), (7, leaf 6786), (15, leaf 6787), (31, leaf
    6788), (51, leaf 6789), (63, leaf 6790), (115, leaf 6791), (127, leaf 6792), (255, branch [(0, leaf
    2962), (1, leaf 2963)])],
  branch [(0, leaf 6793), (1, leaf 6794), (3, leaf 6795), (7, leaf 6796), (15, leaf 6797)],
  branch [(0, leaf 6798), (1, leaf 6799), (3, leaf 6710), (7, leaf 6800)],
  branch [(0, leaf 6801), (1, leaf 6802), (3, leaf 6803), (7, leaf 6804)],
  branch [(0, leaf 6805), (1, leaf 6806), (3, leaf 6807), (7, leaf 6808)],
  branch [(0, leaf 6809), (1, leaf 6810), (2, leaf 6811), (3, leaf 6812), (7, leaf 6813), (15, leaf
    6814)],
  branch [(0, leaf 6815), (1, leaf 6816), (3, leaf 6817), (7, leaf 6818)],
  branch [(0, leaf 6819), (1, leaf 6820), (3, leaf 6821), (7, leaf 4698), (15, leaf 6822)],
  branch [(0, leaf 6823), (1, leaf 6824), (3, leaf 6825), (7, leaf 6818)],
  branch [(0, leaf 4644), (1, leaf 6794), (3, leaf 6826), (7, leaf 6800)],
  branch [(0, leaf 6827), (1, leaf 6828), (2, leaf 6829), (3, leaf 6830), (7, leaf 6831)],
  branch [(0, leaf 6832), (1, leaf 6833), (2, leaf 6834), (3, leaf 6807), (7, leaf 6808)],
  branch [(0, leaf 6835), (1, leaf 6836)],
  branch [(0, leaf 6837), (1, leaf 6838), (2, leaf 6839), (3, leaf 6840), (7, leaf 6841), (15, leaf
    6842)],
  branch [(0, leaf 6843), (1, leaf 6844), (3, leaf 6845), (7, leaf 6846), (15, leaf 6847)],
  branch [(0, leaf 6848), (1, leaf 6849), (3, leaf 6850), (7, leaf 6851), (15, leaf 6852)],
  branch [(0, leaf 6853), (1, leaf 6854)],
  branch [(0, leaf 6855), (1, leaf 6856)],
  branch [(0, leaf 6853), (1, leaf 6857), (3, leaf 6858), (7, leaf 6859), (15, leaf 6842)],
  branch [(0, leaf 6860), (1, leaf 6861)],
  branch [(0, leaf 6835), (1, leaf 6836)],
  branch [(0, leaf 6862), (1, leaf 6838), (2, leaf 6863), (3, leaf 6864), (7, leaf 6865), (15, leaf
    6866)],
  branch [(0, leaf 6867), (1, leaf 6868)],
  branch [(0, leaf 6869), (1, leaf 6854)],
  branch [(0, leaf 6870), (1, leaf 6871), (3, leaf 6845), (7, leaf 6872), (15, leaf 6866)],
  branch [(0, leaf 6867), (1, leaf 6868)],
  branch [(0, leaf 6873), (1, leaf 6856)],
  branch [(0, leaf 6853), (1, leaf 6854)],
  branch [(0, leaf 6874), (1, leaf 6875)],
  branch [(0, leaf 6835), (1, leaf 6836)],
  branch [(0, leaf 4606), (1, leaf 6876)],
  branch [(0, leaf 6877), (1, leaf 6878)],
  branch [(0, leaf 6879), (1, leaf 6880)],
  branch [(0, leaf 6881), (1, leaf 6882)],
  branch [(0, leaf 6883), (1, leaf 6884)],
  branch [(0, leaf 6885), (1, leaf 6876)],
  branch [(0, leaf 6879), (1, leaf 6880)],
  branch [(0, leaf 6881), (1, leaf 6882)],
  branch [(0, leaf 6883), (1, leaf 6884)],
  branch [(0, leaf 4606), (1, leaf 6876)],
  branch [(0, leaf 6883), (1, leaf 6884)],
  branch [(0, leaf 4923), (1, leaf 6886), (3, leaf 6887), (7, leaf 6888)],
  branch [(0, leaf 6883), (1, leaf 6884)],
  branch [(0, leaf 6889), (1, leaf 6876)],
  branch [(0, leaf 6890), (1, leaf 6891)],
  branch [(0, leaf 6877), (1, leaf 6878)],
  branch [(0, leaf 6879), (1, leaf 6880)],
  branch [(0, leaf 6881), (1, leaf 6882)],
  branch [(0, leaf 6883), (1, leaf 6884)],
  branch [(0, leaf 6892), (2, leaf 6893)],
  branch [(0, leaf 6894), (128, leaf 4930), (129, leaf 6895), (131, leaf 6896)],
  branch [(0, leaf 6897), (1, leaf 6898)],
  branch [(0, leaf 6899), (1, leaf 6900)],
  branch [(0, leaf 6901), (1, leaf 6902), (3, leaf 6903), (7, leaf 6904), (15, leaf 6905)],
  branch [(0, leaf 6692), (1, leaf 6906)],
  branch [(0, leaf 6907), (1, leaf 6908)],
  branch [(0, leaf 4953), (1, leaf 6909), (3, leaf 6903), (7, leaf 6910), (15, leaf 6905)],
  branch [(0, leaf 6692), (1, leaf 6911)],
  branch [(0, leaf 6907), (1, leaf 6908)],
  branch [(0, leaf 6907), (1, leaf 6908)],
  branch [(0, leaf 4573), (1, leaf 6912)],
  branch [(0, leaf 6897), (1, leaf 6898)],
  branch [(0, leaf 6899), (1, leaf 6900)],
  branch [(0, leaf 6913), (1, leaf 6914)],
  branch [(0, leaf 6915), (1, leaf 6916)],
  branch [(0, leaf 6917), (1, leaf 6918)],
  branch [(0, leaf 6919), (1, leaf 6920)],
  branch [(0, leaf 6919), (1, leaf 6920)],
  branch [(0, leaf 5003), (1, leaf 6921)],
  branch [(0, leaf 6913), (1, leaf 6914)],
  branch [(0, leaf 6915), (1, leaf 6916)],
  branch [(0, leaf 6801), (1, leaf 6802), (3, leaf 6922), (7, leaf 6923)],
  branch [(0, leaf 6860), (1, leaf 6861)],
  branch [(0, leaf 6924), (1, leaf 6925)],
  branch [(0, leaf 6926), (1, leaf 6927)],
  branch [(0, leaf 6924), (1, leaf 6925)],
  branch [(0, leaf 6928), (64, leaf 6929), (65, leaf 6930), (67, leaf 6931)],
  branch [(0, leaf 6932), (1, leaf 6933)],
  branch [(0, leaf 6890), (1, leaf 6891)],
  branch [(0, leaf 6932), (1, leaf 6933)],
  branch [(0, leaf 6934), (2, leaf 6935)],
  branch [(0, leaf 6936), (1, leaf 6937)],
  branch [(0, leaf 6938), (1, leaf 6939)],
  branch [(0, leaf 6940), (1, leaf 6941)],
  branch [(0, leaf 6942), (1, leaf 6943), (3, leaf 6944)],
  branch [(0, leaf 6945), (1, leaf 6939)],
  branch [(0, leaf 6946), (1, leaf 6947), (3, leaf 6948)],
  branch [(0, leaf 6942), (1, leaf 6949), (3, leaf 6950)],
  branch [(0, leaf 6951), (1, leaf 6941)],
  branch [(0, leaf 6946), (1, leaf 6939)],
  branch [(0, leaf 6952), (1, leaf 6941)],
  branch [(0, leaf 6942), (1, leaf 6943), (3, leaf 6944)],
  branch [(0, leaf 6946), (1, leaf 6941)],
  branch [(0, leaf 6949), (2, leaf 6950)],
  branch [(0, leaf 6953), (128, leaf 6954), (129, leaf 6941)],
  branch [(0, leaf 6955), (1, leaf 6956)],
  branch [(0, leaf 6957), (1, leaf 6958)],
  branch [(0, leaf 6959), (1, leaf 6960)],
  branch [(0, leaf 6945), (1, leaf 6961)],
  branch [(0, leaf 6957), (1, leaf 6958)],
  branch [(0, leaf 6959), (1, leaf 6960)],
  branch [(0, leaf 6962), (1, leaf 6963)],
  branch [(0, leaf 6964), (1, leaf 6961)],
  branch [(0, leaf 6959), (1, leaf 6960)],
  branch [(0, leaf 6962), (1, leaf 6963)],
  branch [(0, leaf 6957), (1, leaf 6961)],
  branch [(0, leaf 6962), (1, leaf 6963)],
  branch [(0, leaf 6959), (1, leaf 6961)],
  branch [(0, leaf 6965), (1, leaf 6966)],
  branch [(0, leaf 6967), (1, leaf 6961)],
  branch [(0, leaf 6952), (1, leaf 6968)],
  branch [(0, leaf 6955), (1, leaf 6956)],
  branch [(0, leaf 6957), (1, leaf 6958)],
  branch [(0, leaf 6959), (1, leaf 6960)],
  branch [(0, leaf 6962), (1, leaf 6963)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3072) (leaf 0))

private theorem checked3072_3076 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3076) :
    checkRoot i = true :=
  checkBlock_sound (start := 3072) (count := 4) rfl i hl hh
private theorem checked3076_3080 (i : Nat) (hl : 3076 ≤ i) (hh : i < 3080) :
    checkRoot i = true :=
  checkBlock_sound (start := 3076) (count := 4) rfl i hl hh
private theorem checked3072_3080 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3080) :
    checkRoot i = true :=
  replay_split checked3072_3076 checked3076_3080 i hl hh
private theorem checked3080_3084 (i : Nat) (hl : 3080 ≤ i) (hh : i < 3084) :
    checkRoot i = true :=
  checkBlock_sound (start := 3080) (count := 4) rfl i hl hh
private theorem checked3084_3088 (i : Nat) (hl : 3084 ≤ i) (hh : i < 3088) :
    checkRoot i = true :=
  checkBlock_sound (start := 3084) (count := 4) rfl i hl hh
private theorem checked3080_3088 (i : Nat) (hl : 3080 ≤ i) (hh : i < 3088) :
    checkRoot i = true :=
  replay_split checked3080_3084 checked3084_3088 i hl hh
private theorem checked3072_3088 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3088) :
    checkRoot i = true :=
  replay_split checked3072_3080 checked3080_3088 i hl hh
private theorem checked3088_3092 (i : Nat) (hl : 3088 ≤ i) (hh : i < 3092) :
    checkRoot i = true :=
  checkBlock_sound (start := 3088) (count := 4) rfl i hl hh
private theorem checked3092_3096 (i : Nat) (hl : 3092 ≤ i) (hh : i < 3096) :
    checkRoot i = true :=
  checkBlock_sound (start := 3092) (count := 4) rfl i hl hh
private theorem checked3088_3096 (i : Nat) (hl : 3088 ≤ i) (hh : i < 3096) :
    checkRoot i = true :=
  replay_split checked3088_3092 checked3092_3096 i hl hh
private theorem checked3096_3100 (i : Nat) (hl : 3096 ≤ i) (hh : i < 3100) :
    checkRoot i = true :=
  checkBlock_sound (start := 3096) (count := 4) rfl i hl hh
private theorem checked3100_3104 (i : Nat) (hl : 3100 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  checkBlock_sound (start := 3100) (count := 4) rfl i hl hh
private theorem checked3096_3104 (i : Nat) (hl : 3096 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  replay_split checked3096_3100 checked3100_3104 i hl hh
private theorem checked3088_3104 (i : Nat) (hl : 3088 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  replay_split checked3088_3096 checked3096_3104 i hl hh
private theorem checked3072_3104 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  replay_split checked3072_3088 checked3088_3104 i hl hh
private theorem checked3104_3108 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3108) :
    checkRoot i = true :=
  checkBlock_sound (start := 3104) (count := 4) rfl i hl hh
private theorem checked3108_3112 (i : Nat) (hl : 3108 ≤ i) (hh : i < 3112) :
    checkRoot i = true :=
  checkBlock_sound (start := 3108) (count := 4) rfl i hl hh
private theorem checked3104_3112 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3112) :
    checkRoot i = true :=
  replay_split checked3104_3108 checked3108_3112 i hl hh
private theorem checked3112_3116 (i : Nat) (hl : 3112 ≤ i) (hh : i < 3116) :
    checkRoot i = true :=
  checkBlock_sound (start := 3112) (count := 4) rfl i hl hh
private theorem checked3116_3120 (i : Nat) (hl : 3116 ≤ i) (hh : i < 3120) :
    checkRoot i = true :=
  checkBlock_sound (start := 3116) (count := 4) rfl i hl hh
private theorem checked3112_3120 (i : Nat) (hl : 3112 ≤ i) (hh : i < 3120) :
    checkRoot i = true :=
  replay_split checked3112_3116 checked3116_3120 i hl hh
private theorem checked3104_3120 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3120) :
    checkRoot i = true :=
  replay_split checked3104_3112 checked3112_3120 i hl hh
private theorem checked3120_3124 (i : Nat) (hl : 3120 ≤ i) (hh : i < 3124) :
    checkRoot i = true :=
  checkBlock_sound (start := 3120) (count := 4) rfl i hl hh
private theorem checked3124_3128 (i : Nat) (hl : 3124 ≤ i) (hh : i < 3128) :
    checkRoot i = true :=
  checkBlock_sound (start := 3124) (count := 4) rfl i hl hh
private theorem checked3120_3128 (i : Nat) (hl : 3120 ≤ i) (hh : i < 3128) :
    checkRoot i = true :=
  replay_split checked3120_3124 checked3124_3128 i hl hh
private theorem checked3128_3132 (i : Nat) (hl : 3128 ≤ i) (hh : i < 3132) :
    checkRoot i = true :=
  checkBlock_sound (start := 3128) (count := 4) rfl i hl hh
private theorem checked3132_3136 (i : Nat) (hl : 3132 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  checkBlock_sound (start := 3132) (count := 4) rfl i hl hh
private theorem checked3128_3136 (i : Nat) (hl : 3128 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3128_3132 checked3132_3136 i hl hh
private theorem checked3120_3136 (i : Nat) (hl : 3120 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3120_3128 checked3128_3136 i hl hh
private theorem checked3104_3136 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3104_3120 checked3120_3136 i hl hh
private theorem checked3072_3136 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3072_3104 checked3104_3136 i hl hh
private theorem checked3136_3140 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3140) :
    checkRoot i = true :=
  checkBlock_sound (start := 3136) (count := 4) rfl i hl hh
private theorem checked3140_3144 (i : Nat) (hl : 3140 ≤ i) (hh : i < 3144) :
    checkRoot i = true :=
  checkBlock_sound (start := 3140) (count := 4) rfl i hl hh
private theorem checked3136_3144 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3144) :
    checkRoot i = true :=
  replay_split checked3136_3140 checked3140_3144 i hl hh
private theorem checked3144_3148 (i : Nat) (hl : 3144 ≤ i) (hh : i < 3148) :
    checkRoot i = true :=
  checkBlock_sound (start := 3144) (count := 4) rfl i hl hh
private theorem checked3148_3152 (i : Nat) (hl : 3148 ≤ i) (hh : i < 3152) :
    checkRoot i = true :=
  checkBlock_sound (start := 3148) (count := 4) rfl i hl hh
private theorem checked3144_3152 (i : Nat) (hl : 3144 ≤ i) (hh : i < 3152) :
    checkRoot i = true :=
  replay_split checked3144_3148 checked3148_3152 i hl hh
private theorem checked3136_3152 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3152) :
    checkRoot i = true :=
  replay_split checked3136_3144 checked3144_3152 i hl hh
private theorem checked3152_3156 (i : Nat) (hl : 3152 ≤ i) (hh : i < 3156) :
    checkRoot i = true :=
  checkBlock_sound (start := 3152) (count := 4) rfl i hl hh
private theorem checked3156_3160 (i : Nat) (hl : 3156 ≤ i) (hh : i < 3160) :
    checkRoot i = true :=
  checkBlock_sound (start := 3156) (count := 4) rfl i hl hh
private theorem checked3152_3160 (i : Nat) (hl : 3152 ≤ i) (hh : i < 3160) :
    checkRoot i = true :=
  replay_split checked3152_3156 checked3156_3160 i hl hh
private theorem checked3160_3164 (i : Nat) (hl : 3160 ≤ i) (hh : i < 3164) :
    checkRoot i = true :=
  checkBlock_sound (start := 3160) (count := 4) rfl i hl hh
private theorem checked3164_3168 (i : Nat) (hl : 3164 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  checkBlock_sound (start := 3164) (count := 4) rfl i hl hh
private theorem checked3160_3168 (i : Nat) (hl : 3160 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  replay_split checked3160_3164 checked3164_3168 i hl hh
private theorem checked3152_3168 (i : Nat) (hl : 3152 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  replay_split checked3152_3160 checked3160_3168 i hl hh
private theorem checked3136_3168 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  replay_split checked3136_3152 checked3152_3168 i hl hh
private theorem checked3168_3172 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3172) :
    checkRoot i = true :=
  checkBlock_sound (start := 3168) (count := 4) rfl i hl hh
private theorem checked3172_3176 (i : Nat) (hl : 3172 ≤ i) (hh : i < 3176) :
    checkRoot i = true :=
  checkBlock_sound (start := 3172) (count := 4) rfl i hl hh
private theorem checked3168_3176 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3176) :
    checkRoot i = true :=
  replay_split checked3168_3172 checked3172_3176 i hl hh
private theorem checked3176_3180 (i : Nat) (hl : 3176 ≤ i) (hh : i < 3180) :
    checkRoot i = true :=
  checkBlock_sound (start := 3176) (count := 4) rfl i hl hh
private theorem checked3180_3184 (i : Nat) (hl : 3180 ≤ i) (hh : i < 3184) :
    checkRoot i = true :=
  checkBlock_sound (start := 3180) (count := 4) rfl i hl hh
private theorem checked3176_3184 (i : Nat) (hl : 3176 ≤ i) (hh : i < 3184) :
    checkRoot i = true :=
  replay_split checked3176_3180 checked3180_3184 i hl hh
private theorem checked3168_3184 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3184) :
    checkRoot i = true :=
  replay_split checked3168_3176 checked3176_3184 i hl hh
private theorem checked3184_3188 (i : Nat) (hl : 3184 ≤ i) (hh : i < 3188) :
    checkRoot i = true :=
  checkBlock_sound (start := 3184) (count := 4) rfl i hl hh
private theorem checked3188_3192 (i : Nat) (hl : 3188 ≤ i) (hh : i < 3192) :
    checkRoot i = true :=
  checkBlock_sound (start := 3188) (count := 4) rfl i hl hh
private theorem checked3184_3192 (i : Nat) (hl : 3184 ≤ i) (hh : i < 3192) :
    checkRoot i = true :=
  replay_split checked3184_3188 checked3188_3192 i hl hh
private theorem checked3192_3196 (i : Nat) (hl : 3192 ≤ i) (hh : i < 3196) :
    checkRoot i = true :=
  checkBlock_sound (start := 3192) (count := 4) rfl i hl hh
private theorem checked3196_3200 (i : Nat) (hl : 3196 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  checkBlock_sound (start := 3196) (count := 4) rfl i hl hh
private theorem checked3192_3200 (i : Nat) (hl : 3192 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3192_3196 checked3196_3200 i hl hh
private theorem checked3184_3200 (i : Nat) (hl : 3184 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3184_3192 checked3192_3200 i hl hh
private theorem checked3168_3200 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3168_3184 checked3184_3200 i hl hh
private theorem checked3136_3200 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3136_3168 checked3168_3200 i hl hh
private theorem checked3072_3200 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3072_3136 checked3136_3200 i hl hh

theorem covered (i : Nat) (hl : 3072 ≤ i)
    (hh : i < 3200) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3072_3200 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3072
