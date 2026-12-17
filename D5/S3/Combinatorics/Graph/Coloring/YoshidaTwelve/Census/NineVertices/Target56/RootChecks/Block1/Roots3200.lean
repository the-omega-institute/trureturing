/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3200
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3200.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3200

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6969), (2, leaf 6970)],
  branch [(0, leaf 6971), (128, leaf 6972), (129, leaf 6973), (131, leaf 6974)],
  branch [(0, leaf 6975), (1, leaf 6976)],
  branch [(0, leaf 6977), (1, leaf 6978)],
  branch [(0, leaf 6979), (1, leaf 6980)],
  branch [(0, leaf 6975), (1, leaf 6976)],
  branch [(0, leaf 6979), (1, leaf 6981)],
  branch [(0, leaf 6982), (1, leaf 6983)],
  branch [(0, leaf 6984), (1, leaf 6985)],
  branch [(0, leaf 6979), (1, leaf 6980)],
  branch [(0, leaf 6975), (1, leaf 6976)],
  branch [(0, leaf 6986), (128, leaf 6987), (129, leaf 6988), (131, leaf 6989)],
  branch [(0, leaf 6952), (1, leaf 6968)],
  branch [(0, leaf 6990), (1, leaf 6991)],
  branch [(0, leaf 6992), (1, leaf 6993)],
  branch [(0, leaf 6945), (1, leaf 6994)],
  branch [(0, leaf 6952), (1, leaf 6968)],
  branch [(0, leaf 6995), (64, leaf 6646), (65, leaf 6647), (67, leaf 6996)],
  branch [(0, leaf 6997), (2, leaf 6998)],
  branch [(0, leaf 6999), (128, leaf 6650), (129, leaf 6647), (131, leaf 6996)],
  branch [(0, leaf 7000), (1, leaf 6941)],
  branch [(0, leaf 7001), (1, leaf 7002)],
  branch [(0, leaf 7003), (1, leaf 6653)],
  branch [(0, leaf 7004), (1, leaf 7005)],
  branch [(0, leaf 7006), (1, leaf 7007), (3, leaf 7008), (7, leaf 7009), (15, leaf 7010)],
  branch [(0, leaf 7011), (1, leaf 7007), (3, leaf 7008), (4, leaf 7012), (7, leaf 7013), (15, leaf
    7010)],
  branch [(0, leaf 7014), (1, leaf 7015)],
  branch [(0, leaf 7016), (1, leaf 7017)],
  branch [(0, leaf 7018), (1, leaf 7019)],
  branch [(0, leaf 7016), (1, leaf 7020)],
  branch [(0, leaf 7021), (1, leaf 7022)],
  branch [(0, leaf 7023), (1, leaf 7024)],
  branch [(0, leaf 7025), (1, leaf 7026)],
  branch [(0, leaf 7027), (1, leaf 7028)],
  branch [(0, leaf 7029), (1, leaf 7030)],
  branch [(0, leaf 7025), (1, leaf 7026)],
  branch [(0, leaf 7029), (1, leaf 7030)],
  branch [(0, leaf 7031), (1, leaf 7032)],
  branch [(0, leaf 7033), (1, leaf 7034)],
  branch [(0, leaf 7023), (1, leaf 7024)],
  branch [(0, leaf 7033), (1, leaf 7035)],
  branch [(0, leaf 7036), (1, leaf 7037)],
  branch [(0, leaf 7038), (1, leaf 7039)],
  branch [(0, leaf 7033), (1, leaf 7035)],
  branch [(0, leaf 7040), (64, leaf 7041), (65, leaf 7042), (67, leaf 7043)],
  branch [(0, leaf 7044), (32, leaf 7045), (33, leaf 7046), (35, leaf 7047)],
  branch [(0, leaf 7044), (32, leaf 7045), (33, leaf 7046), (35, leaf 7047)],
  branch [(0, leaf 7048), (1, leaf 7049)],
  branch [(0, leaf 7050), (1, leaf 7051)],
  branch [(0, leaf 7052), (1, leaf 7053)],
  branch [(0, leaf 7054), (1, leaf 7055)],
  branch [(0, leaf 7056), (1, leaf 7057), (3, leaf 7058), (7, leaf 7059)],
  branch [(0, leaf 7056), (1, leaf 7057), (3, leaf 7060), (7, leaf 7059)],
  branch [(0, leaf 7054), (1, leaf 7055)],
  branch [(0, leaf 7050), (1, leaf 7051)],
  branch [(0, leaf 7061), (1, leaf 7062), (3, leaf 7063), (7, leaf 7064)],
  branch [(0, leaf 7065), (1, leaf 7066)],
  branch [(0, leaf 7052), (1, leaf 7053)],
  branch [(0, leaf 7054), (1, leaf 7055)],
  branch [(0, leaf 7056), (1, leaf 7057), (3, leaf 7067), (7, leaf 7059)],
  branch [(0, leaf 7052), (1, leaf 7053)],
  branch [(0, leaf 7054), (1, leaf 7055)],
  branch [(0, leaf 7056), (1, leaf 7057), (3, leaf 7058), (7, leaf 7059)],
  branch [(0, leaf 7054), (1, leaf 7055)],
  branch [(0, leaf 7068), (1, leaf 7069)],
  branch [(0, leaf 7052), (1, leaf 7053)],
  branch [(0, leaf 7065), (1, leaf 7066)],
  branch [(0, leaf 7052), (1, leaf 7053)],
  branch [(0, leaf 7054), (1, leaf 7055)],
  branch [(0, leaf 7056), (1, leaf 7057), (3, leaf 7067), (7, leaf 7059)],
  branch [(0, leaf 7070), (1, leaf 7071)],
  branch [(0, leaf 7068), (1, leaf 7069)],
  branch [(0, leaf 7052), (1, leaf 7053)],
  branch [(0, leaf 7072), (128, leaf 7073), (129, leaf 7074), (131, leaf 7075)],
  branch [(0, leaf 7076), (1, leaf 7077)],
  branch [(0, leaf 7078), (1, leaf 7079), (3, leaf 7080), (7, leaf 7081)],
  branch [(0, leaf 7082), (1, leaf 7083)],
  branch [(0, leaf 7084), (1, leaf 7085)],
  branch [(0, leaf 7086), (1, leaf 7087)],
  branch [(0, leaf 7088), (1, leaf 7089)],
  branch [(0, leaf 7076), (1, leaf 7077)],
  branch [(0, leaf 7086), (1, leaf 7087)],
  branch [(0, leaf 7088), (1, leaf 7089)],
  branch [(0, leaf 7090), (1, leaf 7091), (2, leaf 7092), (3, leaf 7093), (7, leaf 7081)],
  branch [(0, leaf 7088), (1, leaf 7089)],
  branch [(0, leaf 7082), (1, leaf 7083)],
  branch [(0, leaf 7094), (1, leaf 7095)],
  branch [(0, leaf 7084), (1, leaf 7085)],
  branch [(0, leaf 7086), (1, leaf 7087)],
  branch [(0, leaf 7088), (1, leaf 7089)],
  branch [(0, leaf 7096), (128, leaf 7097), (129, leaf 7098), (131, leaf 7099)],
  branch [(0, leaf 7100), (1, leaf 7101)],
  branch [(0, leaf 7102), (1, leaf 7103)],
  branch [(0, leaf 7100), (1, leaf 7101)],
  branch [(0, leaf 7104), (1, leaf 7105), (3, leaf 7106), (7, leaf 7107), (15, leaf 7108)],
  branch [(0, leaf 7109), (1, leaf 7110)],
  branch [(0, leaf 7111), (1, leaf 7112)],
  branch [(0, leaf 7113), (1, leaf 7114), (2, leaf 7115), (3, leaf 7116), (7, leaf 7117), (15, leaf
    7108)],
  branch [(0, leaf 7109), (1, leaf 7110)],
  branch [(0, leaf 7118), (1, leaf 7114), (2, leaf 7119), (3, leaf 7120), (7, leaf 7121), (15, leaf
    7122)],
  branch [(0, leaf 7111), (1, leaf 7112)],
  branch [(0, leaf 7123), (1, leaf 7124)],
  branch [(0, leaf 7100), (1, leaf 7101)],
  branch [(0, leaf 7111), (1, leaf 7112)],
  branch [(0, leaf 7125), (1, leaf 7126)],
  branch [(0, leaf 7127), (1, leaf 7128)],
  branch [(0, leaf 7129), (1, leaf 7130)],
  branch [(0, leaf 7131), (1, leaf 7132)],
  branch [(0, leaf 7131), (1, leaf 7132)],
  branch [(0, leaf 7133), (1, leaf 7134)],
  branch [(0, leaf 7135), (1, leaf 7126)],
  branch [(0, leaf 7131), (1, leaf 7132)],
  branch [(0, leaf 7125), (1, leaf 7126)],
  branch [(0, leaf 7136), (1, leaf 7137), (2, leaf 7138), (3, leaf 7139), (7, leaf 7140)],
  branch [(0, leaf 7141), (1, leaf 7142)],
  branch [(0, leaf 7127), (1, leaf 7128)],
  branch [(0, leaf 7129), (1, leaf 7130)],
  branch [(0, leaf 7131), (1, leaf 7132)],
  branch [(0, leaf 7143), (128, leaf 7144), (129, leaf 7145), (131, leaf 7146)],
  branch [(0, leaf 7147), (1, leaf 7148), (2, leaf 7149), (3, leaf 7150), (7, leaf 7151), (15, leaf 7152),
    (16, leaf 7153), (17, leaf 7154), (18, leaf 7155), (19, leaf 7156), (31, leaf 7157), (49, leaf 7158),
    (50, leaf 7159), (51, leaf 7160), (63, leaf 7161), (127, leaf 7162), (255, branch [(0, leaf 2964), (1,
    leaf 2965)])],
  branch [(0, leaf 7163), (1, leaf 7164), (3, leaf 7165), (7, leaf 7166)],
  branch [(0, leaf 7167), (1, leaf 7168), (2, leaf 7169), (3, leaf 7170), (7, leaf 7171), (15, leaf
    7172)],
  branch [(0, leaf 7173), (1, leaf 7174), (2, leaf 7175), (3, leaf 7176), (7, leaf 7177)],
  branch [(0, leaf 7178), (1, leaf 7179)],
  branch [(0, leaf 7180), (1, leaf 7181)],
  branch [(0, leaf 7182), (1, leaf 7183)],
  branch [(0, leaf 7184), (1, leaf 7185)],
  branch [(0, leaf 7178), (1, leaf 7179)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3200) (leaf 0))

private theorem checked3200_3204 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3204) :
    checkRoot i = true :=
  checkBlock_sound (start := 3200) (count := 4) rfl i hl hh
private theorem checked3204_3208 (i : Nat) (hl : 3204 ≤ i) (hh : i < 3208) :
    checkRoot i = true :=
  checkBlock_sound (start := 3204) (count := 4) rfl i hl hh
private theorem checked3200_3208 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3208) :
    checkRoot i = true :=
  replay_split checked3200_3204 checked3204_3208 i hl hh
private theorem checked3208_3212 (i : Nat) (hl : 3208 ≤ i) (hh : i < 3212) :
    checkRoot i = true :=
  checkBlock_sound (start := 3208) (count := 4) rfl i hl hh
private theorem checked3212_3216 (i : Nat) (hl : 3212 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  checkBlock_sound (start := 3212) (count := 4) rfl i hl hh
private theorem checked3208_3216 (i : Nat) (hl : 3208 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  replay_split checked3208_3212 checked3212_3216 i hl hh
private theorem checked3200_3216 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  replay_split checked3200_3208 checked3208_3216 i hl hh
private theorem checked3216_3220 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3220) :
    checkRoot i = true :=
  checkBlock_sound (start := 3216) (count := 4) rfl i hl hh
private theorem checked3220_3224 (i : Nat) (hl : 3220 ≤ i) (hh : i < 3224) :
    checkRoot i = true :=
  checkBlock_sound (start := 3220) (count := 4) rfl i hl hh
private theorem checked3216_3224 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3224) :
    checkRoot i = true :=
  replay_split checked3216_3220 checked3220_3224 i hl hh
private theorem checked3224_3228 (i : Nat) (hl : 3224 ≤ i) (hh : i < 3228) :
    checkRoot i = true :=
  checkBlock_sound (start := 3224) (count := 4) rfl i hl hh
private theorem checked3228_3232 (i : Nat) (hl : 3228 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  checkBlock_sound (start := 3228) (count := 4) rfl i hl hh
private theorem checked3224_3232 (i : Nat) (hl : 3224 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3224_3228 checked3228_3232 i hl hh
private theorem checked3216_3232 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3216_3224 checked3224_3232 i hl hh
private theorem checked3200_3232 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3200_3216 checked3216_3232 i hl hh
private theorem checked3232_3236 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3236) :
    checkRoot i = true :=
  checkBlock_sound (start := 3232) (count := 4) rfl i hl hh
private theorem checked3236_3240 (i : Nat) (hl : 3236 ≤ i) (hh : i < 3240) :
    checkRoot i = true :=
  checkBlock_sound (start := 3236) (count := 4) rfl i hl hh
private theorem checked3232_3240 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3240) :
    checkRoot i = true :=
  replay_split checked3232_3236 checked3236_3240 i hl hh
private theorem checked3240_3244 (i : Nat) (hl : 3240 ≤ i) (hh : i < 3244) :
    checkRoot i = true :=
  checkBlock_sound (start := 3240) (count := 4) rfl i hl hh
private theorem checked3244_3248 (i : Nat) (hl : 3244 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  checkBlock_sound (start := 3244) (count := 4) rfl i hl hh
private theorem checked3240_3248 (i : Nat) (hl : 3240 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  replay_split checked3240_3244 checked3244_3248 i hl hh
private theorem checked3232_3248 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  replay_split checked3232_3240 checked3240_3248 i hl hh
private theorem checked3248_3252 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3252) :
    checkRoot i = true :=
  checkBlock_sound (start := 3248) (count := 4) rfl i hl hh
private theorem checked3252_3256 (i : Nat) (hl : 3252 ≤ i) (hh : i < 3256) :
    checkRoot i = true :=
  checkBlock_sound (start := 3252) (count := 4) rfl i hl hh
private theorem checked3248_3256 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3256) :
    checkRoot i = true :=
  replay_split checked3248_3252 checked3252_3256 i hl hh
private theorem checked3256_3260 (i : Nat) (hl : 3256 ≤ i) (hh : i < 3260) :
    checkRoot i = true :=
  checkBlock_sound (start := 3256) (count := 4) rfl i hl hh
private theorem checked3260_3264 (i : Nat) (hl : 3260 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  checkBlock_sound (start := 3260) (count := 4) rfl i hl hh
private theorem checked3256_3264 (i : Nat) (hl : 3256 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3256_3260 checked3260_3264 i hl hh
private theorem checked3248_3264 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3248_3256 checked3256_3264 i hl hh
private theorem checked3232_3264 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3232_3248 checked3248_3264 i hl hh
private theorem checked3200_3264 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3200_3232 checked3232_3264 i hl hh
private theorem checked3264_3268 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3268) :
    checkRoot i = true :=
  checkBlock_sound (start := 3264) (count := 4) rfl i hl hh
private theorem checked3268_3272 (i : Nat) (hl : 3268 ≤ i) (hh : i < 3272) :
    checkRoot i = true :=
  checkBlock_sound (start := 3268) (count := 4) rfl i hl hh
private theorem checked3264_3272 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3272) :
    checkRoot i = true :=
  replay_split checked3264_3268 checked3268_3272 i hl hh
private theorem checked3272_3276 (i : Nat) (hl : 3272 ≤ i) (hh : i < 3276) :
    checkRoot i = true :=
  checkBlock_sound (start := 3272) (count := 4) rfl i hl hh
private theorem checked3276_3280 (i : Nat) (hl : 3276 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  checkBlock_sound (start := 3276) (count := 4) rfl i hl hh
private theorem checked3272_3280 (i : Nat) (hl : 3272 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  replay_split checked3272_3276 checked3276_3280 i hl hh
private theorem checked3264_3280 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  replay_split checked3264_3272 checked3272_3280 i hl hh
private theorem checked3280_3284 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3284) :
    checkRoot i = true :=
  checkBlock_sound (start := 3280) (count := 4) rfl i hl hh
private theorem checked3284_3288 (i : Nat) (hl : 3284 ≤ i) (hh : i < 3288) :
    checkRoot i = true :=
  checkBlock_sound (start := 3284) (count := 4) rfl i hl hh
private theorem checked3280_3288 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3288) :
    checkRoot i = true :=
  replay_split checked3280_3284 checked3284_3288 i hl hh
private theorem checked3288_3292 (i : Nat) (hl : 3288 ≤ i) (hh : i < 3292) :
    checkRoot i = true :=
  checkBlock_sound (start := 3288) (count := 4) rfl i hl hh
private theorem checked3292_3296 (i : Nat) (hl : 3292 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  checkBlock_sound (start := 3292) (count := 4) rfl i hl hh
private theorem checked3288_3296 (i : Nat) (hl : 3288 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3288_3292 checked3292_3296 i hl hh
private theorem checked3280_3296 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3280_3288 checked3288_3296 i hl hh
private theorem checked3264_3296 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3264_3280 checked3280_3296 i hl hh
private theorem checked3296_3300 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3300) :
    checkRoot i = true :=
  checkBlock_sound (start := 3296) (count := 4) rfl i hl hh
private theorem checked3300_3304 (i : Nat) (hl : 3300 ≤ i) (hh : i < 3304) :
    checkRoot i = true :=
  checkBlock_sound (start := 3300) (count := 4) rfl i hl hh
private theorem checked3296_3304 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3304) :
    checkRoot i = true :=
  replay_split checked3296_3300 checked3300_3304 i hl hh
private theorem checked3304_3308 (i : Nat) (hl : 3304 ≤ i) (hh : i < 3308) :
    checkRoot i = true :=
  checkBlock_sound (start := 3304) (count := 4) rfl i hl hh
private theorem checked3308_3312 (i : Nat) (hl : 3308 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  checkBlock_sound (start := 3308) (count := 4) rfl i hl hh
private theorem checked3304_3312 (i : Nat) (hl : 3304 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  replay_split checked3304_3308 checked3308_3312 i hl hh
private theorem checked3296_3312 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  replay_split checked3296_3304 checked3304_3312 i hl hh
private theorem checked3312_3316 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3316) :
    checkRoot i = true :=
  checkBlock_sound (start := 3312) (count := 4) rfl i hl hh
private theorem checked3316_3320 (i : Nat) (hl : 3316 ≤ i) (hh : i < 3320) :
    checkRoot i = true :=
  checkBlock_sound (start := 3316) (count := 4) rfl i hl hh
private theorem checked3312_3320 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3320) :
    checkRoot i = true :=
  replay_split checked3312_3316 checked3316_3320 i hl hh
private theorem checked3320_3324 (i : Nat) (hl : 3320 ≤ i) (hh : i < 3324) :
    checkRoot i = true :=
  checkBlock_sound (start := 3320) (count := 4) rfl i hl hh
private theorem checked3324_3328 (i : Nat) (hl : 3324 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  checkBlock_sound (start := 3324) (count := 4) rfl i hl hh
private theorem checked3320_3328 (i : Nat) (hl : 3320 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3320_3324 checked3324_3328 i hl hh
private theorem checked3312_3328 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3312_3320 checked3320_3328 i hl hh
private theorem checked3296_3328 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3296_3312 checked3312_3328 i hl hh
private theorem checked3264_3328 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3264_3296 checked3296_3328 i hl hh
private theorem checked3200_3328 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3200_3264 checked3264_3328 i hl hh

theorem covered (i : Nat) (hl : 3200 ≤ i)
    (hh : i < 3328) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3200_3328 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3200
