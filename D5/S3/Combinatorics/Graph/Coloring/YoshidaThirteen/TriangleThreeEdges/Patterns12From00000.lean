/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns12From00000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-12 chain patterns at indices 0 through 1154. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns12From00000

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part00000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

private theorem checked0_16 : ∀ i, 0 ≤ i → i < 16 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked0_8 checked8_16

set_option maxHeartbeats 2000000 in
private theorem checked16_24 : ∀ i, 16 ≤ i → i < 24 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 16) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked24_32 : ∀ i, 24 ≤ i → i < 32 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 24) (count := 8) rfl

private theorem checked16_32 : ∀ i, 16 ≤ i → i < 32 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked16_24 checked24_32

private theorem checked0_32 : ∀ i, 0 ≤ i → i < 32 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked0_16 checked16_32

set_option maxHeartbeats 2000000 in
private theorem checked32_40 : ∀ i, 32 ≤ i → i < 40 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 32) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked40_48 : ∀ i, 40 ≤ i → i < 48 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 40) (count := 8) rfl

private theorem checked32_48 : ∀ i, 32 ≤ i → i < 48 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked32_40 checked40_48

set_option maxHeartbeats 2000000 in
private theorem checked48_56 : ∀ i, 48 ≤ i → i < 56 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 48) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked56_64 : ∀ i, 56 ≤ i → i < 64 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 56) (count := 8) rfl

private theorem checked48_64 : ∀ i, 48 ≤ i → i < 64 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked48_56 checked56_64

private theorem checked32_64 : ∀ i, 32 ≤ i → i < 64 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked32_48 checked48_64

private theorem checked0_64 : ∀ i, 0 ≤ i → i < 64 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked0_32 checked32_64

set_option maxHeartbeats 2000000 in
private theorem checked64_72 : ∀ i, 64 ≤ i → i < 72 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 64) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked72_80 : ∀ i, 72 ≤ i → i < 80 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 72) (count := 8) rfl

private theorem checked64_80 : ∀ i, 64 ≤ i → i < 80 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked64_72 checked72_80

set_option maxHeartbeats 2000000 in
private theorem checked80_88 : ∀ i, 80 ≤ i → i < 88 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 80) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked88_96 : ∀ i, 88 ≤ i → i < 96 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 88) (count := 8) rfl

private theorem checked80_96 : ∀ i, 80 ≤ i → i < 96 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked80_88 checked88_96

private theorem checked64_96 : ∀ i, 64 ≤ i → i < 96 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked64_80 checked80_96

set_option maxHeartbeats 2000000 in
private theorem checked96_104 : ∀ i, 96 ≤ i → i < 104 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 96) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked104_112 : ∀ i, 104 ≤ i → i < 112 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 104) (count := 8) rfl

private theorem checked96_112 : ∀ i, 96 ≤ i → i < 112 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked96_104 checked104_112

set_option maxHeartbeats 2000000 in
private theorem checked112_120 : ∀ i, 112 ≤ i → i < 120 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked120_128 : ∀ i, 120 ≤ i → i < 128 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 120) (count := 8) rfl

private theorem checked112_128 : ∀ i, 112 ≤ i → i < 128 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked112_120 checked120_128

private theorem checked96_128 : ∀ i, 96 ≤ i → i < 128 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked96_112 checked112_128

private theorem checked64_128 : ∀ i, 64 ≤ i → i < 128 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked64_96 checked96_128

private theorem checked0_128 : ∀ i, 0 ≤ i → i < 128 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked0_64 checked64_128

set_option maxHeartbeats 2000000 in
private theorem checked128_136 : ∀ i, 128 ≤ i → i < 136 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked136_144 : ∀ i, 136 ≤ i → i < 144 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 136) (count := 8) rfl

private theorem checked128_144 : ∀ i, 128 ≤ i → i < 144 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked128_136 checked136_144

set_option maxHeartbeats 2000000 in
private theorem checked144_152 : ∀ i, 144 ≤ i → i < 152 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked152_160 : ∀ i, 152 ≤ i → i < 160 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 152) (count := 8) rfl

private theorem checked144_160 : ∀ i, 144 ≤ i → i < 160 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked144_152 checked152_160

private theorem checked128_160 : ∀ i, 128 ≤ i → i < 160 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked128_144 checked144_160

set_option maxHeartbeats 2000000 in
private theorem checked160_168 : ∀ i, 160 ≤ i → i < 168 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked168_176 : ∀ i, 168 ≤ i → i < 176 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 168) (count := 8) rfl

private theorem checked160_176 : ∀ i, 160 ≤ i → i < 176 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked160_168 checked168_176

set_option maxHeartbeats 2000000 in
private theorem checked176_184 : ∀ i, 176 ≤ i → i < 184 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked184_192 : ∀ i, 184 ≤ i → i < 192 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 184) (count := 8) rfl

private theorem checked176_192 : ∀ i, 176 ≤ i → i < 192 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked176_184 checked184_192

private theorem checked160_192 : ∀ i, 160 ≤ i → i < 192 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked160_176 checked176_192

private theorem checked128_192 : ∀ i, 128 ≤ i → i < 192 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked128_160 checked160_192

set_option maxHeartbeats 2000000 in
private theorem checked192_200 : ∀ i, 192 ≤ i → i < 200 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked200_208 : ∀ i, 200 ≤ i → i < 208 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 200) (count := 8) rfl

private theorem checked192_208 : ∀ i, 192 ≤ i → i < 208 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked192_200 checked200_208

set_option maxHeartbeats 2000000 in
private theorem checked208_216 : ∀ i, 208 ≤ i → i < 216 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked216_224 : ∀ i, 216 ≤ i → i < 224 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 216) (count := 8) rfl

private theorem checked208_224 : ∀ i, 208 ≤ i → i < 224 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked208_216 checked216_224

private theorem checked192_224 : ∀ i, 192 ≤ i → i < 224 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked192_208 checked208_224

set_option maxHeartbeats 2000000 in
private theorem checked224_232 : ∀ i, 224 ≤ i → i < 232 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked232_240 : ∀ i, 232 ≤ i → i < 240 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 232) (count := 8) rfl

private theorem checked224_240 : ∀ i, 224 ≤ i → i < 240 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked224_232 checked232_240

set_option maxHeartbeats 2000000 in
private theorem checked240_248 : ∀ i, 240 ≤ i → i < 248 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked248_256 : ∀ i, 248 ≤ i → i < 256 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 248) (count := 8) rfl

private theorem checked240_256 : ∀ i, 240 ≤ i → i < 256 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked240_248 checked248_256

private theorem checked224_256 : ∀ i, 224 ≤ i → i < 256 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked224_240 checked240_256

private theorem checked192_256 : ∀ i, 192 ≤ i → i < 256 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked192_224 checked224_256

private theorem checked128_256 : ∀ i, 128 ≤ i → i < 256 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked128_192 checked192_256

private theorem checked0_256 : ∀ i, 0 ≤ i → i < 256 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked0_128 checked128_256

end Part00000

namespace Part00256

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked256_264 : ∀ i, 256 ≤ i → i < 264 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked264_272 : ∀ i, 264 ≤ i → i < 272 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 264) (count := 8) rfl

private theorem checked256_272 : ∀ i, 256 ≤ i → i < 272 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked256_264 checked264_272

set_option maxHeartbeats 2000000 in
private theorem checked272_280 : ∀ i, 272 ≤ i → i < 280 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked280_288 : ∀ i, 280 ≤ i → i < 288 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 280) (count := 8) rfl

private theorem checked272_288 : ∀ i, 272 ≤ i → i < 288 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked272_280 checked280_288

private theorem checked256_288 : ∀ i, 256 ≤ i → i < 288 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked256_272 checked272_288

set_option maxHeartbeats 2000000 in
private theorem checked288_296 : ∀ i, 288 ≤ i → i < 296 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked296_304 : ∀ i, 296 ≤ i → i < 304 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 296) (count := 8) rfl

private theorem checked288_304 : ∀ i, 288 ≤ i → i < 304 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked288_296 checked296_304

set_option maxHeartbeats 2000000 in
private theorem checked304_312 : ∀ i, 304 ≤ i → i < 312 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked312_320 : ∀ i, 312 ≤ i → i < 320 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 312) (count := 8) rfl

private theorem checked304_320 : ∀ i, 304 ≤ i → i < 320 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked304_312 checked312_320

private theorem checked288_320 : ∀ i, 288 ≤ i → i < 320 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked288_304 checked304_320

private theorem checked256_320 : ∀ i, 256 ≤ i → i < 320 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked256_288 checked288_320

set_option maxHeartbeats 2000000 in
private theorem checked320_328 : ∀ i, 320 ≤ i → i < 328 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked328_336 : ∀ i, 328 ≤ i → i < 336 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 328) (count := 8) rfl

private theorem checked320_336 : ∀ i, 320 ≤ i → i < 336 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked320_328 checked328_336

set_option maxHeartbeats 2000000 in
private theorem checked336_344 : ∀ i, 336 ≤ i → i < 344 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked344_352 : ∀ i, 344 ≤ i → i < 352 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 344) (count := 8) rfl

private theorem checked336_352 : ∀ i, 336 ≤ i → i < 352 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked336_344 checked344_352

private theorem checked320_352 : ∀ i, 320 ≤ i → i < 352 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked320_336 checked336_352

set_option maxHeartbeats 2000000 in
private theorem checked352_360 : ∀ i, 352 ≤ i → i < 360 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked360_368 : ∀ i, 360 ≤ i → i < 368 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 360) (count := 8) rfl

private theorem checked352_368 : ∀ i, 352 ≤ i → i < 368 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked352_360 checked360_368

set_option maxHeartbeats 2000000 in
private theorem checked368_376 : ∀ i, 368 ≤ i → i < 376 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked376_384 : ∀ i, 376 ≤ i → i < 384 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 376) (count := 8) rfl

private theorem checked368_384 : ∀ i, 368 ≤ i → i < 384 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked368_376 checked376_384

private theorem checked352_384 : ∀ i, 352 ≤ i → i < 384 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked352_368 checked368_384

private theorem checked320_384 : ∀ i, 320 ≤ i → i < 384 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked320_352 checked352_384

private theorem checked256_384 : ∀ i, 256 ≤ i → i < 384 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked256_320 checked320_384

set_option maxHeartbeats 2000000 in
private theorem checked384_392 : ∀ i, 384 ≤ i → i < 392 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked392_400 : ∀ i, 392 ≤ i → i < 400 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 392) (count := 8) rfl

private theorem checked384_400 : ∀ i, 384 ≤ i → i < 400 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked384_392 checked392_400

set_option maxHeartbeats 2000000 in
private theorem checked400_408 : ∀ i, 400 ≤ i → i < 408 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked408_416 : ∀ i, 408 ≤ i → i < 416 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 408) (count := 8) rfl

private theorem checked400_416 : ∀ i, 400 ≤ i → i < 416 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked400_408 checked408_416

private theorem checked384_416 : ∀ i, 384 ≤ i → i < 416 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked384_400 checked400_416

set_option maxHeartbeats 2000000 in
private theorem checked416_424 : ∀ i, 416 ≤ i → i < 424 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked424_432 : ∀ i, 424 ≤ i → i < 432 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 424) (count := 8) rfl

private theorem checked416_432 : ∀ i, 416 ≤ i → i < 432 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked416_424 checked424_432

set_option maxHeartbeats 2000000 in
private theorem checked432_440 : ∀ i, 432 ≤ i → i < 440 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked440_448 : ∀ i, 440 ≤ i → i < 448 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 440) (count := 8) rfl

private theorem checked432_448 : ∀ i, 432 ≤ i → i < 448 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked432_440 checked440_448

private theorem checked416_448 : ∀ i, 416 ≤ i → i < 448 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked416_432 checked432_448

private theorem checked384_448 : ∀ i, 384 ≤ i → i < 448 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked384_416 checked416_448

set_option maxHeartbeats 2000000 in
private theorem checked448_456 : ∀ i, 448 ≤ i → i < 456 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked456_464 : ∀ i, 456 ≤ i → i < 464 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 456) (count := 8) rfl

private theorem checked448_464 : ∀ i, 448 ≤ i → i < 464 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked448_456 checked456_464

set_option maxHeartbeats 2000000 in
private theorem checked464_472 : ∀ i, 464 ≤ i → i < 472 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked472_480 : ∀ i, 472 ≤ i → i < 480 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 472) (count := 8) rfl

private theorem checked464_480 : ∀ i, 464 ≤ i → i < 480 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked464_472 checked472_480

private theorem checked448_480 : ∀ i, 448 ≤ i → i < 480 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked448_464 checked464_480

set_option maxHeartbeats 2000000 in
private theorem checked480_488 : ∀ i, 480 ≤ i → i < 488 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked488_496 : ∀ i, 488 ≤ i → i < 496 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 488) (count := 8) rfl

private theorem checked480_496 : ∀ i, 480 ≤ i → i < 496 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked480_488 checked488_496

set_option maxHeartbeats 2000000 in
private theorem checked496_504 : ∀ i, 496 ≤ i → i < 504 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked504_512 : ∀ i, 504 ≤ i → i < 512 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 504) (count := 8) rfl

private theorem checked496_512 : ∀ i, 496 ≤ i → i < 512 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked496_504 checked504_512

private theorem checked480_512 : ∀ i, 480 ≤ i → i < 512 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked480_496 checked496_512

private theorem checked448_512 : ∀ i, 448 ≤ i → i < 512 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked448_480 checked480_512

private theorem checked384_512 : ∀ i, 384 ≤ i → i < 512 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked384_448 checked448_512

private theorem checked256_512 : ∀ i, 256 ≤ i → i < 512 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked256_384 checked384_512

end Part00256

namespace Part00512

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked512_520 : ∀ i, 512 ≤ i → i < 520 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked520_528 : ∀ i, 520 ≤ i → i < 528 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 520) (count := 8) rfl

private theorem checked512_528 : ∀ i, 512 ≤ i → i < 528 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked512_520 checked520_528

set_option maxHeartbeats 2000000 in
private theorem checked528_536 : ∀ i, 528 ≤ i → i < 536 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked536_544 : ∀ i, 536 ≤ i → i < 544 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 536) (count := 8) rfl

private theorem checked528_544 : ∀ i, 528 ≤ i → i < 544 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked528_536 checked536_544

private theorem checked512_544 : ∀ i, 512 ≤ i → i < 544 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked512_528 checked528_544

set_option maxHeartbeats 2000000 in
private theorem checked544_552 : ∀ i, 544 ≤ i → i < 552 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked552_560 : ∀ i, 552 ≤ i → i < 560 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 552) (count := 8) rfl

private theorem checked544_560 : ∀ i, 544 ≤ i → i < 560 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked544_552 checked552_560

set_option maxHeartbeats 2000000 in
private theorem checked560_568 : ∀ i, 560 ≤ i → i < 568 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked568_576 : ∀ i, 568 ≤ i → i < 576 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 568) (count := 8) rfl

private theorem checked560_576 : ∀ i, 560 ≤ i → i < 576 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked560_568 checked568_576

private theorem checked544_576 : ∀ i, 544 ≤ i → i < 576 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked544_560 checked560_576

private theorem checked512_576 : ∀ i, 512 ≤ i → i < 576 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked512_544 checked544_576

set_option maxHeartbeats 2000000 in
private theorem checked576_584 : ∀ i, 576 ≤ i → i < 584 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked584_592 : ∀ i, 584 ≤ i → i < 592 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 584) (count := 8) rfl

private theorem checked576_592 : ∀ i, 576 ≤ i → i < 592 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked576_584 checked584_592

set_option maxHeartbeats 2000000 in
private theorem checked592_600 : ∀ i, 592 ≤ i → i < 600 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked600_608 : ∀ i, 600 ≤ i → i < 608 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 600) (count := 8) rfl

private theorem checked592_608 : ∀ i, 592 ≤ i → i < 608 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked592_600 checked600_608

private theorem checked576_608 : ∀ i, 576 ≤ i → i < 608 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked576_592 checked592_608

set_option maxHeartbeats 2000000 in
private theorem checked608_616 : ∀ i, 608 ≤ i → i < 616 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked616_624 : ∀ i, 616 ≤ i → i < 624 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 616) (count := 8) rfl

private theorem checked608_624 : ∀ i, 608 ≤ i → i < 624 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked608_616 checked616_624

set_option maxHeartbeats 2000000 in
private theorem checked624_632 : ∀ i, 624 ≤ i → i < 632 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked632_640 : ∀ i, 632 ≤ i → i < 640 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 632) (count := 8) rfl

private theorem checked624_640 : ∀ i, 624 ≤ i → i < 640 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked624_632 checked632_640

private theorem checked608_640 : ∀ i, 608 ≤ i → i < 640 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked608_624 checked624_640

private theorem checked576_640 : ∀ i, 576 ≤ i → i < 640 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked576_608 checked608_640

private theorem checked512_640 : ∀ i, 512 ≤ i → i < 640 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked512_576 checked576_640

set_option maxHeartbeats 2000000 in
private theorem checked640_648 : ∀ i, 640 ≤ i → i < 648 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked648_656 : ∀ i, 648 ≤ i → i < 656 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 648) (count := 8) rfl

private theorem checked640_656 : ∀ i, 640 ≤ i → i < 656 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked640_648 checked648_656

set_option maxHeartbeats 2000000 in
private theorem checked656_664 : ∀ i, 656 ≤ i → i < 664 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked664_672 : ∀ i, 664 ≤ i → i < 672 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 664) (count := 8) rfl

private theorem checked656_672 : ∀ i, 656 ≤ i → i < 672 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked656_664 checked664_672

private theorem checked640_672 : ∀ i, 640 ≤ i → i < 672 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked640_656 checked656_672

set_option maxHeartbeats 2000000 in
private theorem checked672_680 : ∀ i, 672 ≤ i → i < 680 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked680_688 : ∀ i, 680 ≤ i → i < 688 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 680) (count := 8) rfl

private theorem checked672_688 : ∀ i, 672 ≤ i → i < 688 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked672_680 checked680_688

set_option maxHeartbeats 2000000 in
private theorem checked688_696 : ∀ i, 688 ≤ i → i < 696 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked696_704 : ∀ i, 696 ≤ i → i < 704 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 696) (count := 8) rfl

private theorem checked688_704 : ∀ i, 688 ≤ i → i < 704 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked688_696 checked696_704

private theorem checked672_704 : ∀ i, 672 ≤ i → i < 704 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked672_688 checked688_704

private theorem checked640_704 : ∀ i, 640 ≤ i → i < 704 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked640_672 checked672_704

set_option maxHeartbeats 2000000 in
private theorem checked704_712 : ∀ i, 704 ≤ i → i < 712 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked712_720 : ∀ i, 712 ≤ i → i < 720 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 712) (count := 8) rfl

private theorem checked704_720 : ∀ i, 704 ≤ i → i < 720 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked704_712 checked712_720

set_option maxHeartbeats 2000000 in
private theorem checked720_728 : ∀ i, 720 ≤ i → i < 728 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked728_736 : ∀ i, 728 ≤ i → i < 736 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 728) (count := 8) rfl

private theorem checked720_736 : ∀ i, 720 ≤ i → i < 736 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked720_728 checked728_736

private theorem checked704_736 : ∀ i, 704 ≤ i → i < 736 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked704_720 checked720_736

set_option maxHeartbeats 2000000 in
private theorem checked736_744 : ∀ i, 736 ≤ i → i < 744 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked744_752 : ∀ i, 744 ≤ i → i < 752 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 744) (count := 8) rfl

private theorem checked736_752 : ∀ i, 736 ≤ i → i < 752 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked736_744 checked744_752

set_option maxHeartbeats 2000000 in
private theorem checked752_760 : ∀ i, 752 ≤ i → i < 760 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked760_768 : ∀ i, 760 ≤ i → i < 768 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 760) (count := 8) rfl

private theorem checked752_768 : ∀ i, 752 ≤ i → i < 768 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked752_760 checked760_768

private theorem checked736_768 : ∀ i, 736 ≤ i → i < 768 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked736_752 checked752_768

private theorem checked704_768 : ∀ i, 704 ≤ i → i < 768 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked704_736 checked736_768

private theorem checked640_768 : ∀ i, 640 ≤ i → i < 768 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked640_704 checked704_768

private theorem checked512_768 : ∀ i, 512 ≤ i → i < 768 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked512_640 checked640_768

end Part00512

namespace Part00768

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked768_776 : ∀ i, 768 ≤ i → i < 776 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked776_784 : ∀ i, 776 ≤ i → i < 784 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 776) (count := 8) rfl

private theorem checked768_784 : ∀ i, 768 ≤ i → i < 784 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked768_776 checked776_784

set_option maxHeartbeats 2000000 in
private theorem checked784_792 : ∀ i, 784 ≤ i → i < 792 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked792_800 : ∀ i, 792 ≤ i → i < 800 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 792) (count := 8) rfl

private theorem checked784_800 : ∀ i, 784 ≤ i → i < 800 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked784_792 checked792_800

private theorem checked768_800 : ∀ i, 768 ≤ i → i < 800 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked768_784 checked784_800

set_option maxHeartbeats 2000000 in
private theorem checked800_808 : ∀ i, 800 ≤ i → i < 808 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked808_816 : ∀ i, 808 ≤ i → i < 816 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 808) (count := 8) rfl

private theorem checked800_816 : ∀ i, 800 ≤ i → i < 816 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked800_808 checked808_816

set_option maxHeartbeats 2000000 in
private theorem checked816_824 : ∀ i, 816 ≤ i → i < 824 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked824_832 : ∀ i, 824 ≤ i → i < 832 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 824) (count := 8) rfl

private theorem checked816_832 : ∀ i, 816 ≤ i → i < 832 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked816_824 checked824_832

private theorem checked800_832 : ∀ i, 800 ≤ i → i < 832 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked800_816 checked816_832

private theorem checked768_832 : ∀ i, 768 ≤ i → i < 832 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked768_800 checked800_832

set_option maxHeartbeats 2000000 in
private theorem checked832_840 : ∀ i, 832 ≤ i → i < 840 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked840_848 : ∀ i, 840 ≤ i → i < 848 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 840) (count := 8) rfl

private theorem checked832_848 : ∀ i, 832 ≤ i → i < 848 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked832_840 checked840_848

set_option maxHeartbeats 2000000 in
private theorem checked848_856 : ∀ i, 848 ≤ i → i < 856 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked856_864 : ∀ i, 856 ≤ i → i < 864 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 856) (count := 8) rfl

private theorem checked848_864 : ∀ i, 848 ≤ i → i < 864 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked848_856 checked856_864

private theorem checked832_864 : ∀ i, 832 ≤ i → i < 864 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked832_848 checked848_864

set_option maxHeartbeats 2000000 in
private theorem checked864_872 : ∀ i, 864 ≤ i → i < 872 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked872_880 : ∀ i, 872 ≤ i → i < 880 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 872) (count := 8) rfl

private theorem checked864_880 : ∀ i, 864 ≤ i → i < 880 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked864_872 checked872_880

set_option maxHeartbeats 2000000 in
private theorem checked880_888 : ∀ i, 880 ≤ i → i < 888 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked888_896 : ∀ i, 888 ≤ i → i < 896 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 888) (count := 8) rfl

private theorem checked880_896 : ∀ i, 880 ≤ i → i < 896 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked880_888 checked888_896

private theorem checked864_896 : ∀ i, 864 ≤ i → i < 896 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked864_880 checked880_896

private theorem checked832_896 : ∀ i, 832 ≤ i → i < 896 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked832_864 checked864_896

private theorem checked768_896 : ∀ i, 768 ≤ i → i < 896 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked768_832 checked832_896

set_option maxHeartbeats 2000000 in
private theorem checked896_904 : ∀ i, 896 ≤ i → i < 904 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked904_912 : ∀ i, 904 ≤ i → i < 912 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 904) (count := 8) rfl

private theorem checked896_912 : ∀ i, 896 ≤ i → i < 912 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked896_904 checked904_912

set_option maxHeartbeats 2000000 in
private theorem checked912_920 : ∀ i, 912 ≤ i → i < 920 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked920_928 : ∀ i, 920 ≤ i → i < 928 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 920) (count := 8) rfl

private theorem checked912_928 : ∀ i, 912 ≤ i → i < 928 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked912_920 checked920_928

private theorem checked896_928 : ∀ i, 896 ≤ i → i < 928 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked896_912 checked912_928

set_option maxHeartbeats 2000000 in
private theorem checked928_936 : ∀ i, 928 ≤ i → i < 936 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked936_944 : ∀ i, 936 ≤ i → i < 944 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 936) (count := 8) rfl

private theorem checked928_944 : ∀ i, 928 ≤ i → i < 944 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked928_936 checked936_944

set_option maxHeartbeats 2000000 in
private theorem checked944_952 : ∀ i, 944 ≤ i → i < 952 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked952_960 : ∀ i, 952 ≤ i → i < 960 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 952) (count := 8) rfl

private theorem checked944_960 : ∀ i, 944 ≤ i → i < 960 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked944_952 checked952_960

private theorem checked928_960 : ∀ i, 928 ≤ i → i < 960 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked928_944 checked944_960

private theorem checked896_960 : ∀ i, 896 ≤ i → i < 960 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked896_928 checked928_960

set_option maxHeartbeats 2000000 in
private theorem checked960_968 : ∀ i, 960 ≤ i → i < 968 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked968_976 : ∀ i, 968 ≤ i → i < 976 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 968) (count := 8) rfl

private theorem checked960_976 : ∀ i, 960 ≤ i → i < 976 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked960_968 checked968_976

set_option maxHeartbeats 2000000 in
private theorem checked976_984 : ∀ i, 976 ≤ i → i < 984 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked984_992 : ∀ i, 984 ≤ i → i < 992 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 984) (count := 8) rfl

private theorem checked976_992 : ∀ i, 976 ≤ i → i < 992 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked976_984 checked984_992

private theorem checked960_992 : ∀ i, 960 ≤ i → i < 992 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked960_976 checked976_992

set_option maxHeartbeats 2000000 in
private theorem checked992_1000 : ∀ i, 992 ≤ i → i < 1000 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1000_1008 : ∀ i, 1000 ≤ i → i < 1008 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1000) (count := 8) rfl

private theorem checked992_1008 : ∀ i, 992 ≤ i → i < 1008 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked992_1000 checked1000_1008

set_option maxHeartbeats 2000000 in
private theorem checked1008_1016 : ∀ i, 1008 ≤ i → i < 1016 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1016_1024 : ∀ i, 1016 ≤ i → i < 1024 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1016) (count := 8) rfl

private theorem checked1008_1024 : ∀ i, 1008 ≤ i → i < 1024 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1008_1016 checked1016_1024

private theorem checked992_1024 : ∀ i, 992 ≤ i → i < 1024 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked992_1008 checked1008_1024

private theorem checked960_1024 : ∀ i, 960 ≤ i → i < 1024 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked960_992 checked992_1024

private theorem checked896_1024 : ∀ i, 896 ≤ i → i < 1024 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked896_960 checked960_1024

private theorem checked768_1024 : ∀ i, 768 ≤ i → i < 1024 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked768_896 checked896_1024

end Part00768

namespace Part01024

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1032_1040 : ∀ i, 1032 ≤ i → i < 1040 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1032) (count := 8) rfl

private theorem checked1024_1040 : ∀ i, 1024 ≤ i → i < 1040 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1024_1032 checked1032_1040

set_option maxHeartbeats 2000000 in
private theorem checked1040_1048 : ∀ i, 1040 ≤ i → i < 1048 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1048_1056 : ∀ i, 1048 ≤ i → i < 1056 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1048) (count := 8) rfl

private theorem checked1040_1056 : ∀ i, 1040 ≤ i → i < 1056 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1040_1048 checked1048_1056

private theorem checked1024_1056 : ∀ i, 1024 ≤ i → i < 1056 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1024_1040 checked1040_1056

set_option maxHeartbeats 2000000 in
private theorem checked1056_1064 : ∀ i, 1056 ≤ i → i < 1064 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1064_1072 : ∀ i, 1064 ≤ i → i < 1072 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1064) (count := 8) rfl

private theorem checked1056_1072 : ∀ i, 1056 ≤ i → i < 1072 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1056_1064 checked1064_1072

set_option maxHeartbeats 2000000 in
private theorem checked1072_1080 : ∀ i, 1072 ≤ i → i < 1080 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1080_1088 : ∀ i, 1080 ≤ i → i < 1088 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1080) (count := 8) rfl

private theorem checked1072_1088 : ∀ i, 1072 ≤ i → i < 1088 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1072_1080 checked1080_1088

private theorem checked1056_1088 : ∀ i, 1056 ≤ i → i < 1088 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1056_1072 checked1072_1088

private theorem checked1024_1088 : ∀ i, 1024 ≤ i → i < 1088 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1024_1056 checked1056_1088

set_option maxHeartbeats 2000000 in
private theorem checked1088_1096 : ∀ i, 1088 ≤ i → i < 1096 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1096_1104 : ∀ i, 1096 ≤ i → i < 1104 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1096) (count := 8) rfl

private theorem checked1088_1104 : ∀ i, 1088 ≤ i → i < 1104 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1088_1096 checked1096_1104

set_option maxHeartbeats 2000000 in
private theorem checked1104_1112 : ∀ i, 1104 ≤ i → i < 1112 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1112_1120 : ∀ i, 1112 ≤ i → i < 1120 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1112) (count := 8) rfl

private theorem checked1104_1120 : ∀ i, 1104 ≤ i → i < 1120 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1104_1112 checked1112_1120

private theorem checked1088_1120 : ∀ i, 1088 ≤ i → i < 1120 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1088_1104 checked1104_1120

set_option maxHeartbeats 2000000 in
private theorem checked1120_1128 : ∀ i, 1120 ≤ i → i < 1128 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1128_1136 : ∀ i, 1128 ≤ i → i < 1136 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1128) (count := 8) rfl

private theorem checked1120_1136 : ∀ i, 1120 ≤ i → i < 1136 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1120_1128 checked1128_1136

set_option maxHeartbeats 2000000 in
private theorem checked1136_1144 : ∀ i, 1136 ≤ i → i < 1144 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1144_1152 : ∀ i, 1144 ≤ i → i < 1152 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1152_1155 : ∀ i, 1152 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 1152) (count := 3) rfl

private theorem checked1144_1155 : ∀ i, 1144 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1144_1152 checked1152_1155

private theorem checked1136_1155 : ∀ i, 1136 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1136_1144 checked1144_1155

private theorem checked1120_1155 : ∀ i, 1120 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1120_1136 checked1136_1155

private theorem checked1088_1155 : ∀ i, 1088 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1088_1120 checked1120_1155

private theorem checked1024_1155 : ∀ i, 1024 ≤ i → i < 1155 → checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked1024_1088 checked1088_1155

end Part01024

theorem checked (i : Nat) (lo : 0 ≤ i) (hi : i < 1155) :
    checkPatternAt edges 12 (table.read 12 i) = true :=
  (replay_split (replay_split Part00000.checked0_256
  Part00256.checked256_512)
  (replay_split Part00512.checked512_768
  (replay_split Part00768.checked768_1024
  Part01024.checked1024_1155))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns12From00000
