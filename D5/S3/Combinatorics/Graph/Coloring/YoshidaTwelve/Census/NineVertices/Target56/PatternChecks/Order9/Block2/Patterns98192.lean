/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns98192
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns98192.checked8192_8448
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns98192

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked8192_8200 : ∀ i, 8192 ≤ i → i < 8200 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8200_8208 : ∀ i, 8200 ≤ i → i < 8208 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8200) (count := 8) rfl

private theorem checked8192_8208 : ∀ i, 8192 ≤ i → i < 8208 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8192_8200 checked8200_8208

set_option maxHeartbeats 2000000 in
private theorem checked8208_8216 : ∀ i, 8208 ≤ i → i < 8216 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8216_8224 : ∀ i, 8216 ≤ i → i < 8224 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8216) (count := 8) rfl

private theorem checked8208_8224 : ∀ i, 8208 ≤ i → i < 8224 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8208_8216 checked8216_8224

private theorem checked8192_8224 : ∀ i, 8192 ≤ i → i < 8224 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8192_8208 checked8208_8224

set_option maxHeartbeats 2000000 in
private theorem checked8224_8232 : ∀ i, 8224 ≤ i → i < 8232 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8232_8240 : ∀ i, 8232 ≤ i → i < 8240 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8232) (count := 8) rfl

private theorem checked8224_8240 : ∀ i, 8224 ≤ i → i < 8240 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8224_8232 checked8232_8240

set_option maxHeartbeats 2000000 in
private theorem checked8240_8248 : ∀ i, 8240 ≤ i → i < 8248 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8248_8256 : ∀ i, 8248 ≤ i → i < 8256 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8248) (count := 8) rfl

private theorem checked8240_8256 : ∀ i, 8240 ≤ i → i < 8256 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8240_8248 checked8248_8256

private theorem checked8224_8256 : ∀ i, 8224 ≤ i → i < 8256 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8224_8240 checked8240_8256

private theorem checked8192_8256 : ∀ i, 8192 ≤ i → i < 8256 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8192_8224 checked8224_8256

set_option maxHeartbeats 2000000 in
private theorem checked8256_8264 : ∀ i, 8256 ≤ i → i < 8264 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8264_8272 : ∀ i, 8264 ≤ i → i < 8272 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8264) (count := 8) rfl

private theorem checked8256_8272 : ∀ i, 8256 ≤ i → i < 8272 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8256_8264 checked8264_8272

set_option maxHeartbeats 2000000 in
private theorem checked8272_8280 : ∀ i, 8272 ≤ i → i < 8280 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8280_8288 : ∀ i, 8280 ≤ i → i < 8288 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8280) (count := 8) rfl

private theorem checked8272_8288 : ∀ i, 8272 ≤ i → i < 8288 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8272_8280 checked8280_8288

private theorem checked8256_8288 : ∀ i, 8256 ≤ i → i < 8288 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8256_8272 checked8272_8288

set_option maxHeartbeats 2000000 in
private theorem checked8288_8296 : ∀ i, 8288 ≤ i → i < 8296 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8296_8304 : ∀ i, 8296 ≤ i → i < 8304 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8296) (count := 8) rfl

private theorem checked8288_8304 : ∀ i, 8288 ≤ i → i < 8304 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8288_8296 checked8296_8304

set_option maxHeartbeats 2000000 in
private theorem checked8304_8312 : ∀ i, 8304 ≤ i → i < 8312 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8312_8320 : ∀ i, 8312 ≤ i → i < 8320 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8312) (count := 8) rfl

private theorem checked8304_8320 : ∀ i, 8304 ≤ i → i < 8320 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8304_8312 checked8312_8320

private theorem checked8288_8320 : ∀ i, 8288 ≤ i → i < 8320 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8288_8304 checked8304_8320

private theorem checked8256_8320 : ∀ i, 8256 ≤ i → i < 8320 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8256_8288 checked8288_8320

private theorem checked8192_8320 : ∀ i, 8192 ≤ i → i < 8320 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8192_8256 checked8256_8320

set_option maxHeartbeats 2000000 in
private theorem checked8320_8328 : ∀ i, 8320 ≤ i → i < 8328 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8328_8336 : ∀ i, 8328 ≤ i → i < 8336 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8328) (count := 8) rfl

private theorem checked8320_8336 : ∀ i, 8320 ≤ i → i < 8336 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8320_8328 checked8328_8336

set_option maxHeartbeats 2000000 in
private theorem checked8336_8344 : ∀ i, 8336 ≤ i → i < 8344 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8344_8352 : ∀ i, 8344 ≤ i → i < 8352 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8344) (count := 8) rfl

private theorem checked8336_8352 : ∀ i, 8336 ≤ i → i < 8352 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8336_8344 checked8344_8352

private theorem checked8320_8352 : ∀ i, 8320 ≤ i → i < 8352 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8320_8336 checked8336_8352

set_option maxHeartbeats 2000000 in
private theorem checked8352_8360 : ∀ i, 8352 ≤ i → i < 8360 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8360_8368 : ∀ i, 8360 ≤ i → i < 8368 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8360) (count := 8) rfl

private theorem checked8352_8368 : ∀ i, 8352 ≤ i → i < 8368 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8352_8360 checked8360_8368

set_option maxHeartbeats 2000000 in
private theorem checked8368_8376 : ∀ i, 8368 ≤ i → i < 8376 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8376_8384 : ∀ i, 8376 ≤ i → i < 8384 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8376) (count := 8) rfl

private theorem checked8368_8384 : ∀ i, 8368 ≤ i → i < 8384 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8368_8376 checked8376_8384

private theorem checked8352_8384 : ∀ i, 8352 ≤ i → i < 8384 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8352_8368 checked8368_8384

private theorem checked8320_8384 : ∀ i, 8320 ≤ i → i < 8384 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8320_8352 checked8352_8384

set_option maxHeartbeats 2000000 in
private theorem checked8384_8392 : ∀ i, 8384 ≤ i → i < 8392 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8392_8400 : ∀ i, 8392 ≤ i → i < 8400 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8392) (count := 8) rfl

private theorem checked8384_8400 : ∀ i, 8384 ≤ i → i < 8400 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8384_8392 checked8392_8400

set_option maxHeartbeats 2000000 in
private theorem checked8400_8408 : ∀ i, 8400 ≤ i → i < 8408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8408_8416 : ∀ i, 8408 ≤ i → i < 8416 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8408) (count := 8) rfl

private theorem checked8400_8416 : ∀ i, 8400 ≤ i → i < 8416 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8400_8408 checked8408_8416

private theorem checked8384_8416 : ∀ i, 8384 ≤ i → i < 8416 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8384_8400 checked8400_8416

set_option maxHeartbeats 2000000 in
private theorem checked8416_8424 : ∀ i, 8416 ≤ i → i < 8424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8424_8432 : ∀ i, 8424 ≤ i → i < 8432 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8424) (count := 8) rfl

private theorem checked8416_8432 : ∀ i, 8416 ≤ i → i < 8432 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8416_8424 checked8424_8432

set_option maxHeartbeats 2000000 in
private theorem checked8432_8440 : ∀ i, 8432 ≤ i → i < 8440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8440_8448 : ∀ i, 8440 ≤ i → i < 8448 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8440) (count := 8) rfl

private theorem checked8432_8448 : ∀ i, 8432 ≤ i → i < 8448 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8432_8440 checked8440_8448

private theorem checked8416_8448 : ∀ i, 8416 ≤ i → i < 8448 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8416_8432 checked8432_8448

private theorem checked8384_8448 : ∀ i, 8384 ≤ i → i < 8448 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8384_8416 checked8416_8448

private theorem checked8320_8448 : ∀ i, 8320 ≤ i → i < 8448 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8320_8384 checked8384_8448

theorem checked8192_8448 : ∀ i, 8192 ≤ i → i < 8448 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8192_8320 checked8320_8448

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns98192
