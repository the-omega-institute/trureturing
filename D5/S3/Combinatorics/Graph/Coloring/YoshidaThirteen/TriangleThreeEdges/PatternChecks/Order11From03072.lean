/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order11From03072
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-11 chain patterns at indices 3072 through 4095. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order11From03072

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part03072

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked3072_3080 : ∀ i, 3072 ≤ i → i < 3080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3072) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3080_3088 : ∀ i, 3080 ≤ i → i < 3088 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3080) (count := 8) (by decide +kernel)

private theorem checked3072_3088 : ∀ i, 3072 ≤ i → i < 3088 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3072_3080 checked3080_3088

set_option maxHeartbeats 2000000 in
private theorem checked3088_3096 : ∀ i, 3088 ≤ i → i < 3096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3088) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3096_3104 : ∀ i, 3096 ≤ i → i < 3104 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3096) (count := 8) (by decide +kernel)

private theorem checked3088_3104 : ∀ i, 3088 ≤ i → i < 3104 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3088_3096 checked3096_3104

private theorem checked3072_3104 : ∀ i, 3072 ≤ i → i < 3104 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3072_3088 checked3088_3104

set_option maxHeartbeats 2000000 in
private theorem checked3104_3112 : ∀ i, 3104 ≤ i → i < 3112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3104) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3112_3120 : ∀ i, 3112 ≤ i → i < 3120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3112) (count := 8) (by decide +kernel)

private theorem checked3104_3120 : ∀ i, 3104 ≤ i → i < 3120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3104_3112 checked3112_3120

set_option maxHeartbeats 2000000 in
private theorem checked3120_3128 : ∀ i, 3120 ≤ i → i < 3128 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3120) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3128_3136 : ∀ i, 3128 ≤ i → i < 3136 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3128) (count := 8) (by decide +kernel)

private theorem checked3120_3136 : ∀ i, 3120 ≤ i → i < 3136 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3120_3128 checked3128_3136

private theorem checked3104_3136 : ∀ i, 3104 ≤ i → i < 3136 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3104_3120 checked3120_3136

private theorem checked3072_3136 : ∀ i, 3072 ≤ i → i < 3136 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3072_3104 checked3104_3136

set_option maxHeartbeats 2000000 in
private theorem checked3136_3144 : ∀ i, 3136 ≤ i → i < 3144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3136) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3144_3152 : ∀ i, 3144 ≤ i → i < 3152 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3144) (count := 8) (by decide +kernel)

private theorem checked3136_3152 : ∀ i, 3136 ≤ i → i < 3152 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3136_3144 checked3144_3152

set_option maxHeartbeats 2000000 in
private theorem checked3152_3160 : ∀ i, 3152 ≤ i → i < 3160 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3152) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3160_3168 : ∀ i, 3160 ≤ i → i < 3168 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3160) (count := 8) (by decide +kernel)

private theorem checked3152_3168 : ∀ i, 3152 ≤ i → i < 3168 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3152_3160 checked3160_3168

private theorem checked3136_3168 : ∀ i, 3136 ≤ i → i < 3168 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3136_3152 checked3152_3168

set_option maxHeartbeats 2000000 in
private theorem checked3168_3176 : ∀ i, 3168 ≤ i → i < 3176 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3168) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3176_3184 : ∀ i, 3176 ≤ i → i < 3184 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3176) (count := 8) (by decide +kernel)

private theorem checked3168_3184 : ∀ i, 3168 ≤ i → i < 3184 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3168_3176 checked3176_3184

set_option maxHeartbeats 2000000 in
private theorem checked3184_3192 : ∀ i, 3184 ≤ i → i < 3192 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3184) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3192_3200 : ∀ i, 3192 ≤ i → i < 3200 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3192) (count := 8) (by decide +kernel)

private theorem checked3184_3200 : ∀ i, 3184 ≤ i → i < 3200 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3184_3192 checked3192_3200

private theorem checked3168_3200 : ∀ i, 3168 ≤ i → i < 3200 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3168_3184 checked3184_3200

private theorem checked3136_3200 : ∀ i, 3136 ≤ i → i < 3200 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3136_3168 checked3168_3200

private theorem checked3072_3200 : ∀ i, 3072 ≤ i → i < 3200 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3072_3136 checked3136_3200

set_option maxHeartbeats 2000000 in
private theorem checked3200_3208 : ∀ i, 3200 ≤ i → i < 3208 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3200) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3208_3216 : ∀ i, 3208 ≤ i → i < 3216 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3208) (count := 8) (by decide +kernel)

private theorem checked3200_3216 : ∀ i, 3200 ≤ i → i < 3216 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3200_3208 checked3208_3216

set_option maxHeartbeats 2000000 in
private theorem checked3216_3224 : ∀ i, 3216 ≤ i → i < 3224 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3224_3232 : ∀ i, 3224 ≤ i → i < 3232 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3224) (count := 8) (by decide +kernel)

private theorem checked3216_3232 : ∀ i, 3216 ≤ i → i < 3232 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3216_3224 checked3224_3232

private theorem checked3200_3232 : ∀ i, 3200 ≤ i → i < 3232 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3200_3216 checked3216_3232

set_option maxHeartbeats 2000000 in
private theorem checked3232_3240 : ∀ i, 3232 ≤ i → i < 3240 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3240_3248 : ∀ i, 3240 ≤ i → i < 3248 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3240) (count := 8) (by decide +kernel)

private theorem checked3232_3248 : ∀ i, 3232 ≤ i → i < 3248 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3232_3240 checked3240_3248

set_option maxHeartbeats 2000000 in
private theorem checked3248_3256 : ∀ i, 3248 ≤ i → i < 3256 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3256_3264 : ∀ i, 3256 ≤ i → i < 3264 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3256) (count := 8) (by decide +kernel)

private theorem checked3248_3264 : ∀ i, 3248 ≤ i → i < 3264 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3248_3256 checked3256_3264

private theorem checked3232_3264 : ∀ i, 3232 ≤ i → i < 3264 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3232_3248 checked3248_3264

private theorem checked3200_3264 : ∀ i, 3200 ≤ i → i < 3264 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3200_3232 checked3232_3264

set_option maxHeartbeats 2000000 in
private theorem checked3264_3272 : ∀ i, 3264 ≤ i → i < 3272 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3272_3280 : ∀ i, 3272 ≤ i → i < 3280 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3272) (count := 8) (by decide +kernel)

private theorem checked3264_3280 : ∀ i, 3264 ≤ i → i < 3280 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3264_3272 checked3272_3280

set_option maxHeartbeats 2000000 in
private theorem checked3280_3288 : ∀ i, 3280 ≤ i → i < 3288 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3288_3296 : ∀ i, 3288 ≤ i → i < 3296 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3288) (count := 8) (by decide +kernel)

private theorem checked3280_3296 : ∀ i, 3280 ≤ i → i < 3296 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3280_3288 checked3288_3296

private theorem checked3264_3296 : ∀ i, 3264 ≤ i → i < 3296 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3264_3280 checked3280_3296

set_option maxHeartbeats 2000000 in
private theorem checked3296_3304 : ∀ i, 3296 ≤ i → i < 3304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3304_3312 : ∀ i, 3304 ≤ i → i < 3312 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3304) (count := 8) (by decide +kernel)

private theorem checked3296_3312 : ∀ i, 3296 ≤ i → i < 3312 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3296_3304 checked3304_3312

set_option maxHeartbeats 2000000 in
private theorem checked3312_3320 : ∀ i, 3312 ≤ i → i < 3320 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3320_3328 : ∀ i, 3320 ≤ i → i < 3328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3320) (count := 8) (by decide +kernel)

private theorem checked3312_3328 : ∀ i, 3312 ≤ i → i < 3328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3312_3320 checked3320_3328

private theorem checked3296_3328 : ∀ i, 3296 ≤ i → i < 3328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3296_3312 checked3312_3328

private theorem checked3264_3328 : ∀ i, 3264 ≤ i → i < 3328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3264_3296 checked3296_3328

private theorem checked3200_3328 : ∀ i, 3200 ≤ i → i < 3328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3200_3264 checked3264_3328

private theorem checked3072_3328 : ∀ i, 3072 ≤ i → i < 3328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3072_3200 checked3200_3328

end Part03072

namespace Part03328

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked3328_3336 : ∀ i, 3328 ≤ i → i < 3336 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3336_3344 : ∀ i, 3336 ≤ i → i < 3344 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3336) (count := 8) (by decide +kernel)

private theorem checked3328_3344 : ∀ i, 3328 ≤ i → i < 3344 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3328_3336 checked3336_3344

set_option maxHeartbeats 2000000 in
private theorem checked3344_3352 : ∀ i, 3344 ≤ i → i < 3352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3352_3360 : ∀ i, 3352 ≤ i → i < 3360 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3352) (count := 8) (by decide +kernel)

private theorem checked3344_3360 : ∀ i, 3344 ≤ i → i < 3360 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3344_3352 checked3352_3360

private theorem checked3328_3360 : ∀ i, 3328 ≤ i → i < 3360 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3328_3344 checked3344_3360

set_option maxHeartbeats 2000000 in
private theorem checked3360_3368 : ∀ i, 3360 ≤ i → i < 3368 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3368_3376 : ∀ i, 3368 ≤ i → i < 3376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3368) (count := 8) (by decide +kernel)

private theorem checked3360_3376 : ∀ i, 3360 ≤ i → i < 3376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3360_3368 checked3368_3376

set_option maxHeartbeats 2000000 in
private theorem checked3376_3384 : ∀ i, 3376 ≤ i → i < 3384 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3384_3392 : ∀ i, 3384 ≤ i → i < 3392 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3384) (count := 8) (by decide +kernel)

private theorem checked3376_3392 : ∀ i, 3376 ≤ i → i < 3392 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3376_3384 checked3384_3392

private theorem checked3360_3392 : ∀ i, 3360 ≤ i → i < 3392 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3360_3376 checked3376_3392

private theorem checked3328_3392 : ∀ i, 3328 ≤ i → i < 3392 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3328_3360 checked3360_3392

set_option maxHeartbeats 2000000 in
private theorem checked3392_3400 : ∀ i, 3392 ≤ i → i < 3400 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3400_3408 : ∀ i, 3400 ≤ i → i < 3408 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3400) (count := 8) (by decide +kernel)

private theorem checked3392_3408 : ∀ i, 3392 ≤ i → i < 3408 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3392_3400 checked3400_3408

set_option maxHeartbeats 2000000 in
private theorem checked3408_3416 : ∀ i, 3408 ≤ i → i < 3416 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3416_3424 : ∀ i, 3416 ≤ i → i < 3424 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3416) (count := 8) (by decide +kernel)

private theorem checked3408_3424 : ∀ i, 3408 ≤ i → i < 3424 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3408_3416 checked3416_3424

private theorem checked3392_3424 : ∀ i, 3392 ≤ i → i < 3424 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3392_3408 checked3408_3424

set_option maxHeartbeats 2000000 in
private theorem checked3424_3432 : ∀ i, 3424 ≤ i → i < 3432 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3432_3440 : ∀ i, 3432 ≤ i → i < 3440 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3432) (count := 8) (by decide +kernel)

private theorem checked3424_3440 : ∀ i, 3424 ≤ i → i < 3440 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3424_3432 checked3432_3440

set_option maxHeartbeats 2000000 in
private theorem checked3440_3448 : ∀ i, 3440 ≤ i → i < 3448 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3448_3456 : ∀ i, 3448 ≤ i → i < 3456 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3448) (count := 8) (by decide +kernel)

private theorem checked3440_3456 : ∀ i, 3440 ≤ i → i < 3456 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3440_3448 checked3448_3456

private theorem checked3424_3456 : ∀ i, 3424 ≤ i → i < 3456 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3424_3440 checked3440_3456

private theorem checked3392_3456 : ∀ i, 3392 ≤ i → i < 3456 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3392_3424 checked3424_3456

private theorem checked3328_3456 : ∀ i, 3328 ≤ i → i < 3456 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3328_3392 checked3392_3456

set_option maxHeartbeats 2000000 in
private theorem checked3456_3464 : ∀ i, 3456 ≤ i → i < 3464 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3464_3472 : ∀ i, 3464 ≤ i → i < 3472 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3464) (count := 8) (by decide +kernel)

private theorem checked3456_3472 : ∀ i, 3456 ≤ i → i < 3472 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3456_3464 checked3464_3472

set_option maxHeartbeats 2000000 in
private theorem checked3472_3480 : ∀ i, 3472 ≤ i → i < 3480 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3480_3488 : ∀ i, 3480 ≤ i → i < 3488 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3480) (count := 8) (by decide +kernel)

private theorem checked3472_3488 : ∀ i, 3472 ≤ i → i < 3488 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3472_3480 checked3480_3488

private theorem checked3456_3488 : ∀ i, 3456 ≤ i → i < 3488 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3456_3472 checked3472_3488

set_option maxHeartbeats 2000000 in
private theorem checked3488_3496 : ∀ i, 3488 ≤ i → i < 3496 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3496_3504 : ∀ i, 3496 ≤ i → i < 3504 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3496) (count := 8) (by decide +kernel)

private theorem checked3488_3504 : ∀ i, 3488 ≤ i → i < 3504 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3488_3496 checked3496_3504

set_option maxHeartbeats 2000000 in
private theorem checked3504_3512 : ∀ i, 3504 ≤ i → i < 3512 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3512_3520 : ∀ i, 3512 ≤ i → i < 3520 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3512) (count := 8) (by decide +kernel)

private theorem checked3504_3520 : ∀ i, 3504 ≤ i → i < 3520 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3504_3512 checked3512_3520

private theorem checked3488_3520 : ∀ i, 3488 ≤ i → i < 3520 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3488_3504 checked3504_3520

private theorem checked3456_3520 : ∀ i, 3456 ≤ i → i < 3520 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3456_3488 checked3488_3520

set_option maxHeartbeats 2000000 in
private theorem checked3520_3528 : ∀ i, 3520 ≤ i → i < 3528 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3528_3536 : ∀ i, 3528 ≤ i → i < 3536 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3528) (count := 8) (by decide +kernel)

private theorem checked3520_3536 : ∀ i, 3520 ≤ i → i < 3536 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3520_3528 checked3528_3536

set_option maxHeartbeats 2000000 in
private theorem checked3536_3544 : ∀ i, 3536 ≤ i → i < 3544 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3544_3552 : ∀ i, 3544 ≤ i → i < 3552 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3544) (count := 8) (by decide +kernel)

private theorem checked3536_3552 : ∀ i, 3536 ≤ i → i < 3552 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3536_3544 checked3544_3552

private theorem checked3520_3552 : ∀ i, 3520 ≤ i → i < 3552 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3520_3536 checked3536_3552

set_option maxHeartbeats 2000000 in
private theorem checked3552_3560 : ∀ i, 3552 ≤ i → i < 3560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3560_3568 : ∀ i, 3560 ≤ i → i < 3568 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3560) (count := 8) (by decide +kernel)

private theorem checked3552_3568 : ∀ i, 3552 ≤ i → i < 3568 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3552_3560 checked3560_3568

set_option maxHeartbeats 2000000 in
private theorem checked3568_3576 : ∀ i, 3568 ≤ i → i < 3576 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3576_3584 : ∀ i, 3576 ≤ i → i < 3584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3576) (count := 8) (by decide +kernel)

private theorem checked3568_3584 : ∀ i, 3568 ≤ i → i < 3584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3568_3576 checked3576_3584

private theorem checked3552_3584 : ∀ i, 3552 ≤ i → i < 3584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3552_3568 checked3568_3584

private theorem checked3520_3584 : ∀ i, 3520 ≤ i → i < 3584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3520_3552 checked3552_3584

private theorem checked3456_3584 : ∀ i, 3456 ≤ i → i < 3584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3456_3520 checked3520_3584

private theorem checked3328_3584 : ∀ i, 3328 ≤ i → i < 3584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3328_3456 checked3456_3584

end Part03328

namespace Part03584

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked3584_3592 : ∀ i, 3584 ≤ i → i < 3592 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3592_3600 : ∀ i, 3592 ≤ i → i < 3600 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3592) (count := 8) (by decide +kernel)

private theorem checked3584_3600 : ∀ i, 3584 ≤ i → i < 3600 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3584_3592 checked3592_3600

set_option maxHeartbeats 2000000 in
private theorem checked3600_3608 : ∀ i, 3600 ≤ i → i < 3608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3608_3616 : ∀ i, 3608 ≤ i → i < 3616 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3608) (count := 8) (by decide +kernel)

private theorem checked3600_3616 : ∀ i, 3600 ≤ i → i < 3616 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3600_3608 checked3608_3616

private theorem checked3584_3616 : ∀ i, 3584 ≤ i → i < 3616 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3584_3600 checked3600_3616

set_option maxHeartbeats 2000000 in
private theorem checked3616_3624 : ∀ i, 3616 ≤ i → i < 3624 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3624_3632 : ∀ i, 3624 ≤ i → i < 3632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3624) (count := 8) (by decide +kernel)

private theorem checked3616_3632 : ∀ i, 3616 ≤ i → i < 3632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3616_3624 checked3624_3632

set_option maxHeartbeats 2000000 in
private theorem checked3632_3640 : ∀ i, 3632 ≤ i → i < 3640 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3640_3648 : ∀ i, 3640 ≤ i → i < 3648 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3640) (count := 8) (by decide +kernel)

private theorem checked3632_3648 : ∀ i, 3632 ≤ i → i < 3648 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3632_3640 checked3640_3648

private theorem checked3616_3648 : ∀ i, 3616 ≤ i → i < 3648 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3616_3632 checked3632_3648

private theorem checked3584_3648 : ∀ i, 3584 ≤ i → i < 3648 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3584_3616 checked3616_3648

set_option maxHeartbeats 2000000 in
private theorem checked3648_3656 : ∀ i, 3648 ≤ i → i < 3656 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3656_3664 : ∀ i, 3656 ≤ i → i < 3664 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3656) (count := 8) (by decide +kernel)

private theorem checked3648_3664 : ∀ i, 3648 ≤ i → i < 3664 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3648_3656 checked3656_3664

set_option maxHeartbeats 2000000 in
private theorem checked3664_3672 : ∀ i, 3664 ≤ i → i < 3672 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3672_3680 : ∀ i, 3672 ≤ i → i < 3680 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3672) (count := 8) (by decide +kernel)

private theorem checked3664_3680 : ∀ i, 3664 ≤ i → i < 3680 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3664_3672 checked3672_3680

private theorem checked3648_3680 : ∀ i, 3648 ≤ i → i < 3680 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3648_3664 checked3664_3680

set_option maxHeartbeats 2000000 in
private theorem checked3680_3688 : ∀ i, 3680 ≤ i → i < 3688 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3688_3696 : ∀ i, 3688 ≤ i → i < 3696 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3688) (count := 8) (by decide +kernel)

private theorem checked3680_3696 : ∀ i, 3680 ≤ i → i < 3696 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3680_3688 checked3688_3696

set_option maxHeartbeats 2000000 in
private theorem checked3696_3704 : ∀ i, 3696 ≤ i → i < 3704 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3704_3712 : ∀ i, 3704 ≤ i → i < 3712 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3704) (count := 8) (by decide +kernel)

private theorem checked3696_3712 : ∀ i, 3696 ≤ i → i < 3712 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3696_3704 checked3704_3712

private theorem checked3680_3712 : ∀ i, 3680 ≤ i → i < 3712 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3680_3696 checked3696_3712

private theorem checked3648_3712 : ∀ i, 3648 ≤ i → i < 3712 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3648_3680 checked3680_3712

private theorem checked3584_3712 : ∀ i, 3584 ≤ i → i < 3712 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3584_3648 checked3648_3712

set_option maxHeartbeats 2000000 in
private theorem checked3712_3720 : ∀ i, 3712 ≤ i → i < 3720 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3720_3728 : ∀ i, 3720 ≤ i → i < 3728 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3720) (count := 8) (by decide +kernel)

private theorem checked3712_3728 : ∀ i, 3712 ≤ i → i < 3728 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3712_3720 checked3720_3728

set_option maxHeartbeats 2000000 in
private theorem checked3728_3736 : ∀ i, 3728 ≤ i → i < 3736 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3736_3744 : ∀ i, 3736 ≤ i → i < 3744 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3736) (count := 8) (by decide +kernel)

private theorem checked3728_3744 : ∀ i, 3728 ≤ i → i < 3744 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3728_3736 checked3736_3744

private theorem checked3712_3744 : ∀ i, 3712 ≤ i → i < 3744 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3712_3728 checked3728_3744

set_option maxHeartbeats 2000000 in
private theorem checked3744_3752 : ∀ i, 3744 ≤ i → i < 3752 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3752_3760 : ∀ i, 3752 ≤ i → i < 3760 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3752) (count := 8) (by decide +kernel)

private theorem checked3744_3760 : ∀ i, 3744 ≤ i → i < 3760 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3744_3752 checked3752_3760

set_option maxHeartbeats 2000000 in
private theorem checked3760_3768 : ∀ i, 3760 ≤ i → i < 3768 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3768_3776 : ∀ i, 3768 ≤ i → i < 3776 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3768) (count := 8) (by decide +kernel)

private theorem checked3760_3776 : ∀ i, 3760 ≤ i → i < 3776 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3760_3768 checked3768_3776

private theorem checked3744_3776 : ∀ i, 3744 ≤ i → i < 3776 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3744_3760 checked3760_3776

private theorem checked3712_3776 : ∀ i, 3712 ≤ i → i < 3776 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3712_3744 checked3744_3776

set_option maxHeartbeats 2000000 in
private theorem checked3776_3784 : ∀ i, 3776 ≤ i → i < 3784 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3784_3792 : ∀ i, 3784 ≤ i → i < 3792 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3784) (count := 8) (by decide +kernel)

private theorem checked3776_3792 : ∀ i, 3776 ≤ i → i < 3792 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3776_3784 checked3784_3792

set_option maxHeartbeats 2000000 in
private theorem checked3792_3800 : ∀ i, 3792 ≤ i → i < 3800 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3800_3808 : ∀ i, 3800 ≤ i → i < 3808 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3800) (count := 8) (by decide +kernel)

private theorem checked3792_3808 : ∀ i, 3792 ≤ i → i < 3808 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3792_3800 checked3800_3808

private theorem checked3776_3808 : ∀ i, 3776 ≤ i → i < 3808 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3776_3792 checked3792_3808

set_option maxHeartbeats 2000000 in
private theorem checked3808_3816 : ∀ i, 3808 ≤ i → i < 3816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3816_3824 : ∀ i, 3816 ≤ i → i < 3824 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3816) (count := 8) (by decide +kernel)

private theorem checked3808_3824 : ∀ i, 3808 ≤ i → i < 3824 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3808_3816 checked3816_3824

set_option maxHeartbeats 2000000 in
private theorem checked3824_3832 : ∀ i, 3824 ≤ i → i < 3832 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3832_3840 : ∀ i, 3832 ≤ i → i < 3840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3832) (count := 8) (by decide +kernel)

private theorem checked3824_3840 : ∀ i, 3824 ≤ i → i < 3840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3824_3832 checked3832_3840

private theorem checked3808_3840 : ∀ i, 3808 ≤ i → i < 3840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3808_3824 checked3824_3840

private theorem checked3776_3840 : ∀ i, 3776 ≤ i → i < 3840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3776_3808 checked3808_3840

private theorem checked3712_3840 : ∀ i, 3712 ≤ i → i < 3840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3712_3776 checked3776_3840

private theorem checked3584_3840 : ∀ i, 3584 ≤ i → i < 3840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3584_3712 checked3712_3840

end Part03584

namespace Part03840

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked3840_3848 : ∀ i, 3840 ≤ i → i < 3848 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3848_3856 : ∀ i, 3848 ≤ i → i < 3856 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3848) (count := 8) (by decide +kernel)

private theorem checked3840_3856 : ∀ i, 3840 ≤ i → i < 3856 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3840_3848 checked3848_3856

set_option maxHeartbeats 2000000 in
private theorem checked3856_3864 : ∀ i, 3856 ≤ i → i < 3864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3864_3872 : ∀ i, 3864 ≤ i → i < 3872 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3864) (count := 8) (by decide +kernel)

private theorem checked3856_3872 : ∀ i, 3856 ≤ i → i < 3872 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3856_3864 checked3864_3872

private theorem checked3840_3872 : ∀ i, 3840 ≤ i → i < 3872 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3840_3856 checked3856_3872

set_option maxHeartbeats 2000000 in
private theorem checked3872_3880 : ∀ i, 3872 ≤ i → i < 3880 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3880_3888 : ∀ i, 3880 ≤ i → i < 3888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3880) (count := 8) (by decide +kernel)

private theorem checked3872_3888 : ∀ i, 3872 ≤ i → i < 3888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3872_3880 checked3880_3888

set_option maxHeartbeats 2000000 in
private theorem checked3888_3896 : ∀ i, 3888 ≤ i → i < 3896 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3896_3904 : ∀ i, 3896 ≤ i → i < 3904 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3896) (count := 8) (by decide +kernel)

private theorem checked3888_3904 : ∀ i, 3888 ≤ i → i < 3904 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3888_3896 checked3896_3904

private theorem checked3872_3904 : ∀ i, 3872 ≤ i → i < 3904 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3872_3888 checked3888_3904

private theorem checked3840_3904 : ∀ i, 3840 ≤ i → i < 3904 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3840_3872 checked3872_3904

set_option maxHeartbeats 2000000 in
private theorem checked3904_3912 : ∀ i, 3904 ≤ i → i < 3912 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3912_3920 : ∀ i, 3912 ≤ i → i < 3920 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3912) (count := 8) (by decide +kernel)

private theorem checked3904_3920 : ∀ i, 3904 ≤ i → i < 3920 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3904_3912 checked3912_3920

set_option maxHeartbeats 2000000 in
private theorem checked3920_3928 : ∀ i, 3920 ≤ i → i < 3928 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3928_3936 : ∀ i, 3928 ≤ i → i < 3936 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3928) (count := 8) (by decide +kernel)

private theorem checked3920_3936 : ∀ i, 3920 ≤ i → i < 3936 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3920_3928 checked3928_3936

private theorem checked3904_3936 : ∀ i, 3904 ≤ i → i < 3936 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3904_3920 checked3920_3936

set_option maxHeartbeats 2000000 in
private theorem checked3936_3944 : ∀ i, 3936 ≤ i → i < 3944 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3944_3952 : ∀ i, 3944 ≤ i → i < 3952 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3944) (count := 8) (by decide +kernel)

private theorem checked3936_3952 : ∀ i, 3936 ≤ i → i < 3952 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3936_3944 checked3944_3952

set_option maxHeartbeats 2000000 in
private theorem checked3952_3960 : ∀ i, 3952 ≤ i → i < 3960 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3960_3968 : ∀ i, 3960 ≤ i → i < 3968 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3960) (count := 8) (by decide +kernel)

private theorem checked3952_3968 : ∀ i, 3952 ≤ i → i < 3968 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3952_3960 checked3960_3968

private theorem checked3936_3968 : ∀ i, 3936 ≤ i → i < 3968 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3936_3952 checked3952_3968

private theorem checked3904_3968 : ∀ i, 3904 ≤ i → i < 3968 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3904_3936 checked3936_3968

private theorem checked3840_3968 : ∀ i, 3840 ≤ i → i < 3968 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3840_3904 checked3904_3968

set_option maxHeartbeats 2000000 in
private theorem checked3968_3976 : ∀ i, 3968 ≤ i → i < 3976 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3976_3984 : ∀ i, 3976 ≤ i → i < 3984 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3976) (count := 8) (by decide +kernel)

private theorem checked3968_3984 : ∀ i, 3968 ≤ i → i < 3984 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3968_3976 checked3976_3984

set_option maxHeartbeats 2000000 in
private theorem checked3984_3992 : ∀ i, 3984 ≤ i → i < 3992 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3992_4000 : ∀ i, 3992 ≤ i → i < 4000 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3992) (count := 8) (by decide +kernel)

private theorem checked3984_4000 : ∀ i, 3984 ≤ i → i < 4000 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3984_3992 checked3992_4000

private theorem checked3968_4000 : ∀ i, 3968 ≤ i → i < 4000 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3968_3984 checked3984_4000

set_option maxHeartbeats 2000000 in
private theorem checked4000_4008 : ∀ i, 4000 ≤ i → i < 4008 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4008_4016 : ∀ i, 4008 ≤ i → i < 4016 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4008) (count := 8) (by decide +kernel)

private theorem checked4000_4016 : ∀ i, 4000 ≤ i → i < 4016 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4000_4008 checked4008_4016

set_option maxHeartbeats 2000000 in
private theorem checked4016_4024 : ∀ i, 4016 ≤ i → i < 4024 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4024_4032 : ∀ i, 4024 ≤ i → i < 4032 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4024) (count := 8) (by decide +kernel)

private theorem checked4016_4032 : ∀ i, 4016 ≤ i → i < 4032 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4016_4024 checked4024_4032

private theorem checked4000_4032 : ∀ i, 4000 ≤ i → i < 4032 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4000_4016 checked4016_4032

private theorem checked3968_4032 : ∀ i, 3968 ≤ i → i < 4032 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3968_4000 checked4000_4032

set_option maxHeartbeats 2000000 in
private theorem checked4032_4040 : ∀ i, 4032 ≤ i → i < 4040 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4040_4048 : ∀ i, 4040 ≤ i → i < 4048 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4040) (count := 8) (by decide +kernel)

private theorem checked4032_4048 : ∀ i, 4032 ≤ i → i < 4048 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4032_4040 checked4040_4048

set_option maxHeartbeats 2000000 in
private theorem checked4048_4056 : ∀ i, 4048 ≤ i → i < 4056 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4056_4064 : ∀ i, 4056 ≤ i → i < 4064 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4056) (count := 8) (by decide +kernel)

private theorem checked4048_4064 : ∀ i, 4048 ≤ i → i < 4064 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4048_4056 checked4056_4064

private theorem checked4032_4064 : ∀ i, 4032 ≤ i → i < 4064 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4032_4048 checked4048_4064

set_option maxHeartbeats 2000000 in
private theorem checked4064_4072 : ∀ i, 4064 ≤ i → i < 4072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4072_4080 : ∀ i, 4072 ≤ i → i < 4080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4072) (count := 8) (by decide +kernel)

private theorem checked4064_4080 : ∀ i, 4064 ≤ i → i < 4080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4064_4072 checked4072_4080

set_option maxHeartbeats 2000000 in
private theorem checked4080_4088 : ∀ i, 4080 ≤ i → i < 4088 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked4088_4096 : ∀ i, 4088 ≤ i → i < 4096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 4088) (count := 8) (by decide +kernel)

private theorem checked4080_4096 : ∀ i, 4080 ≤ i → i < 4096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4080_4088 checked4088_4096

private theorem checked4064_4096 : ∀ i, 4064 ≤ i → i < 4096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4064_4080 checked4080_4096

private theorem checked4032_4096 : ∀ i, 4032 ≤ i → i < 4096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked4032_4064 checked4064_4096

private theorem checked3968_4096 : ∀ i, 3968 ≤ i → i < 4096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3968_4032 checked4032_4096

private theorem checked3840_4096 : ∀ i, 3840 ≤ i → i < 4096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3840_3968 checked3968_4096

end Part03840

theorem checked (i : Nat) (lo : 3072 ≤ i) (hi : i < 4096) :
    checkPatternAt edges 11 (table.read 11 i) = true :=
  (replay_split (replay_split Part03072.checked3072_3328
  Part03328.checked3328_3584)
  (replay_split Part03584.checked3584_3840
  Part03840.checked3840_4096)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order11From03072
