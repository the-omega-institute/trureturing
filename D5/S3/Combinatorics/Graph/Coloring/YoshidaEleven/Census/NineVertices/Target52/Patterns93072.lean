/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Patterns93072
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??E@GW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns93072

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked3072_3080 : ∀ i, 3072 ≤ i → i < 3080 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3072) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3080_3088 : ∀ i, 3080 ≤ i → i < 3088 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3080) (count := 8) rfl

private theorem checked3072_3088 : ∀ i, 3072 ≤ i → i < 3088 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3072_3080 checked3080_3088

set_option maxHeartbeats 1000000 in
private theorem checked3088_3096 : ∀ i, 3088 ≤ i → i < 3096 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3088) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3096_3104 : ∀ i, 3096 ≤ i → i < 3104 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3096) (count := 8) rfl

private theorem checked3088_3104 : ∀ i, 3088 ≤ i → i < 3104 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3088_3096 checked3096_3104

private theorem checked3072_3104 : ∀ i, 3072 ≤ i → i < 3104 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3072_3088 checked3088_3104

set_option maxHeartbeats 1000000 in
private theorem checked3104_3112 : ∀ i, 3104 ≤ i → i < 3112 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3104) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3112_3120 : ∀ i, 3112 ≤ i → i < 3120 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3112) (count := 8) rfl

private theorem checked3104_3120 : ∀ i, 3104 ≤ i → i < 3120 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3104_3112 checked3112_3120

set_option maxHeartbeats 1000000 in
private theorem checked3120_3128 : ∀ i, 3120 ≤ i → i < 3128 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3120) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3128_3136 : ∀ i, 3128 ≤ i → i < 3136 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3128) (count := 8) rfl

private theorem checked3120_3136 : ∀ i, 3120 ≤ i → i < 3136 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3120_3128 checked3128_3136

private theorem checked3104_3136 : ∀ i, 3104 ≤ i → i < 3136 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3104_3120 checked3120_3136

private theorem checked3072_3136 : ∀ i, 3072 ≤ i → i < 3136 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3072_3104 checked3104_3136

set_option maxHeartbeats 1000000 in
private theorem checked3136_3144 : ∀ i, 3136 ≤ i → i < 3144 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3136) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3144_3152 : ∀ i, 3144 ≤ i → i < 3152 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3144) (count := 8) rfl

private theorem checked3136_3152 : ∀ i, 3136 ≤ i → i < 3152 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3136_3144 checked3144_3152

set_option maxHeartbeats 1000000 in
private theorem checked3152_3160 : ∀ i, 3152 ≤ i → i < 3160 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3152) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3160_3168 : ∀ i, 3160 ≤ i → i < 3168 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3160) (count := 8) rfl

private theorem checked3152_3168 : ∀ i, 3152 ≤ i → i < 3168 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3152_3160 checked3160_3168

private theorem checked3136_3168 : ∀ i, 3136 ≤ i → i < 3168 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3136_3152 checked3152_3168

set_option maxHeartbeats 1000000 in
private theorem checked3168_3176 : ∀ i, 3168 ≤ i → i < 3176 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3168) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3176_3184 : ∀ i, 3176 ≤ i → i < 3184 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3176) (count := 8) rfl

private theorem checked3168_3184 : ∀ i, 3168 ≤ i → i < 3184 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3168_3176 checked3176_3184

set_option maxHeartbeats 1000000 in
private theorem checked3184_3192 : ∀ i, 3184 ≤ i → i < 3192 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3184) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3192_3200 : ∀ i, 3192 ≤ i → i < 3200 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3192) (count := 8) rfl

private theorem checked3184_3200 : ∀ i, 3184 ≤ i → i < 3200 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3184_3192 checked3192_3200

private theorem checked3168_3200 : ∀ i, 3168 ≤ i → i < 3200 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3168_3184 checked3184_3200

private theorem checked3136_3200 : ∀ i, 3136 ≤ i → i < 3200 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3136_3168 checked3168_3200

private theorem checked3072_3200 : ∀ i, 3072 ≤ i → i < 3200 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3072_3136 checked3136_3200

set_option maxHeartbeats 1000000 in
private theorem checked3200_3208 : ∀ i, 3200 ≤ i → i < 3208 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3200) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3208_3216 : ∀ i, 3208 ≤ i → i < 3216 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3208) (count := 8) rfl

private theorem checked3200_3216 : ∀ i, 3200 ≤ i → i < 3216 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3200_3208 checked3208_3216

set_option maxHeartbeats 1000000 in
private theorem checked3216_3224 : ∀ i, 3216 ≤ i → i < 3224 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3216) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3224_3232 : ∀ i, 3224 ≤ i → i < 3232 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3224) (count := 8) rfl

private theorem checked3216_3232 : ∀ i, 3216 ≤ i → i < 3232 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3216_3224 checked3224_3232

private theorem checked3200_3232 : ∀ i, 3200 ≤ i → i < 3232 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3200_3216 checked3216_3232

set_option maxHeartbeats 1000000 in
private theorem checked3232_3240 : ∀ i, 3232 ≤ i → i < 3240 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3232) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3240_3248 : ∀ i, 3240 ≤ i → i < 3248 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3240) (count := 8) rfl

private theorem checked3232_3248 : ∀ i, 3232 ≤ i → i < 3248 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3232_3240 checked3240_3248

set_option maxHeartbeats 1000000 in
private theorem checked3248_3256 : ∀ i, 3248 ≤ i → i < 3256 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3248) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3256_3264 : ∀ i, 3256 ≤ i → i < 3264 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3256) (count := 8) rfl

private theorem checked3248_3264 : ∀ i, 3248 ≤ i → i < 3264 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3248_3256 checked3256_3264

private theorem checked3232_3264 : ∀ i, 3232 ≤ i → i < 3264 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3232_3248 checked3248_3264

private theorem checked3200_3264 : ∀ i, 3200 ≤ i → i < 3264 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3200_3232 checked3232_3264

set_option maxHeartbeats 1000000 in
private theorem checked3264_3272 : ∀ i, 3264 ≤ i → i < 3272 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3264) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3272_3280 : ∀ i, 3272 ≤ i → i < 3280 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3272) (count := 8) rfl

private theorem checked3264_3280 : ∀ i, 3264 ≤ i → i < 3280 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3264_3272 checked3272_3280

set_option maxHeartbeats 1000000 in
private theorem checked3280_3288 : ∀ i, 3280 ≤ i → i < 3288 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3280) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3288_3296 : ∀ i, 3288 ≤ i → i < 3296 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3288) (count := 8) rfl

private theorem checked3280_3296 : ∀ i, 3280 ≤ i → i < 3296 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3280_3288 checked3288_3296

private theorem checked3264_3296 : ∀ i, 3264 ≤ i → i < 3296 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3264_3280 checked3280_3296

set_option maxHeartbeats 1000000 in
private theorem checked3296_3304 : ∀ i, 3296 ≤ i → i < 3304 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3296) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3304_3312 : ∀ i, 3304 ≤ i → i < 3312 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3304) (count := 8) rfl

private theorem checked3296_3312 : ∀ i, 3296 ≤ i → i < 3312 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3296_3304 checked3304_3312

set_option maxHeartbeats 1000000 in
private theorem checked3312_3320 : ∀ i, 3312 ≤ i → i < 3320 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3312) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3320_3328 : ∀ i, 3320 ≤ i → i < 3328 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3320) (count := 8) rfl

private theorem checked3312_3328 : ∀ i, 3312 ≤ i → i < 3328 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3312_3320 checked3320_3328

private theorem checked3296_3328 : ∀ i, 3296 ≤ i → i < 3328 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3296_3312 checked3312_3328

private theorem checked3264_3328 : ∀ i, 3264 ≤ i → i < 3328 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3264_3296 checked3296_3328

private theorem checked3200_3328 : ∀ i, 3200 ≤ i → i < 3328 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3200_3264 checked3264_3328

theorem checked3072_3328 : ∀ i, 3072 ≤ i → i < 3328 → (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  replay_split checked3072_3200 checked3200_3328

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns93072
