/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order10From01024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 1024 through 2047. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From01024

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part01024

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1024) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1032_1040 : ∀ i, 1032 ≤ i → i < 1040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1032) (count := 8) (by decide +kernel)

private theorem checked1024_1040 : ∀ i, 1024 ≤ i → i < 1040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1032 checked1032_1040

set_option maxHeartbeats 2000000 in
private theorem checked1040_1048 : ∀ i, 1040 ≤ i → i < 1048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1040) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1048_1056 : ∀ i, 1048 ≤ i → i < 1056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1048) (count := 8) (by decide +kernel)

private theorem checked1040_1056 : ∀ i, 1040 ≤ i → i < 1056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1040_1048 checked1048_1056

private theorem checked1024_1056 : ∀ i, 1024 ≤ i → i < 1056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1040 checked1040_1056

set_option maxHeartbeats 2000000 in
private theorem checked1056_1064 : ∀ i, 1056 ≤ i → i < 1064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1056) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1064_1072 : ∀ i, 1064 ≤ i → i < 1072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1064) (count := 8) (by decide +kernel)

private theorem checked1056_1072 : ∀ i, 1056 ≤ i → i < 1072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1056_1064 checked1064_1072

set_option maxHeartbeats 2000000 in
private theorem checked1072_1080 : ∀ i, 1072 ≤ i → i < 1080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1072) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1080_1088 : ∀ i, 1080 ≤ i → i < 1088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1080) (count := 8) (by decide +kernel)

private theorem checked1072_1088 : ∀ i, 1072 ≤ i → i < 1088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1072_1080 checked1080_1088

private theorem checked1056_1088 : ∀ i, 1056 ≤ i → i < 1088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1056_1072 checked1072_1088

private theorem checked1024_1088 : ∀ i, 1024 ≤ i → i < 1088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1056 checked1056_1088

set_option maxHeartbeats 2000000 in
private theorem checked1088_1096 : ∀ i, 1088 ≤ i → i < 1096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1088) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1096_1104 : ∀ i, 1096 ≤ i → i < 1104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1096) (count := 8) (by decide +kernel)

private theorem checked1088_1104 : ∀ i, 1088 ≤ i → i < 1104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1088_1096 checked1096_1104

set_option maxHeartbeats 2000000 in
private theorem checked1104_1112 : ∀ i, 1104 ≤ i → i < 1112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1104) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1112_1120 : ∀ i, 1112 ≤ i → i < 1120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1112) (count := 8) (by decide +kernel)

private theorem checked1104_1120 : ∀ i, 1104 ≤ i → i < 1120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1104_1112 checked1112_1120

private theorem checked1088_1120 : ∀ i, 1088 ≤ i → i < 1120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1088_1104 checked1104_1120

set_option maxHeartbeats 2000000 in
private theorem checked1120_1128 : ∀ i, 1120 ≤ i → i < 1128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1120) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1128_1136 : ∀ i, 1128 ≤ i → i < 1136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1128) (count := 8) (by decide +kernel)

private theorem checked1120_1136 : ∀ i, 1120 ≤ i → i < 1136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1120_1128 checked1128_1136

set_option maxHeartbeats 2000000 in
private theorem checked1136_1144 : ∀ i, 1136 ≤ i → i < 1144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1136) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1144_1152 : ∀ i, 1144 ≤ i → i < 1152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1144) (count := 8) (by decide +kernel)

private theorem checked1136_1152 : ∀ i, 1136 ≤ i → i < 1152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1136_1144 checked1144_1152

private theorem checked1120_1152 : ∀ i, 1120 ≤ i → i < 1152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1120_1136 checked1136_1152

private theorem checked1088_1152 : ∀ i, 1088 ≤ i → i < 1152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1088_1120 checked1120_1152

private theorem checked1024_1152 : ∀ i, 1024 ≤ i → i < 1152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1088 checked1088_1152

set_option maxHeartbeats 2000000 in
private theorem checked1152_1160 : ∀ i, 1152 ≤ i → i < 1160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1152) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1160_1168 : ∀ i, 1160 ≤ i → i < 1168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1160) (count := 8) (by decide +kernel)

private theorem checked1152_1168 : ∀ i, 1152 ≤ i → i < 1168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1152_1160 checked1160_1168

set_option maxHeartbeats 2000000 in
private theorem checked1168_1176 : ∀ i, 1168 ≤ i → i < 1176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1168) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1176_1184 : ∀ i, 1176 ≤ i → i < 1184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1176) (count := 8) (by decide +kernel)

private theorem checked1168_1184 : ∀ i, 1168 ≤ i → i < 1184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1168_1176 checked1176_1184

private theorem checked1152_1184 : ∀ i, 1152 ≤ i → i < 1184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1152_1168 checked1168_1184

set_option maxHeartbeats 2000000 in
private theorem checked1184_1192 : ∀ i, 1184 ≤ i → i < 1192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1184) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1192_1200 : ∀ i, 1192 ≤ i → i < 1200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1192) (count := 8) (by decide +kernel)

private theorem checked1184_1200 : ∀ i, 1184 ≤ i → i < 1200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1184_1192 checked1192_1200

set_option maxHeartbeats 2000000 in
private theorem checked1200_1208 : ∀ i, 1200 ≤ i → i < 1208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1200) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1208_1216 : ∀ i, 1208 ≤ i → i < 1216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1208) (count := 8) (by decide +kernel)

private theorem checked1200_1216 : ∀ i, 1200 ≤ i → i < 1216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1200_1208 checked1208_1216

private theorem checked1184_1216 : ∀ i, 1184 ≤ i → i < 1216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1184_1200 checked1200_1216

private theorem checked1152_1216 : ∀ i, 1152 ≤ i → i < 1216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1152_1184 checked1184_1216

set_option maxHeartbeats 2000000 in
private theorem checked1216_1224 : ∀ i, 1216 ≤ i → i < 1224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1224_1232 : ∀ i, 1224 ≤ i → i < 1232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1224) (count := 8) (by decide +kernel)

private theorem checked1216_1232 : ∀ i, 1216 ≤ i → i < 1232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1216_1224 checked1224_1232

set_option maxHeartbeats 2000000 in
private theorem checked1232_1240 : ∀ i, 1232 ≤ i → i < 1240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1240_1248 : ∀ i, 1240 ≤ i → i < 1248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1240) (count := 8) (by decide +kernel)

private theorem checked1232_1248 : ∀ i, 1232 ≤ i → i < 1248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1232_1240 checked1240_1248

private theorem checked1216_1248 : ∀ i, 1216 ≤ i → i < 1248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1216_1232 checked1232_1248

set_option maxHeartbeats 2000000 in
private theorem checked1248_1256 : ∀ i, 1248 ≤ i → i < 1256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1256_1264 : ∀ i, 1256 ≤ i → i < 1264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1256) (count := 8) (by decide +kernel)

private theorem checked1248_1264 : ∀ i, 1248 ≤ i → i < 1264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1248_1256 checked1256_1264

set_option maxHeartbeats 2000000 in
private theorem checked1264_1272 : ∀ i, 1264 ≤ i → i < 1272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1272_1280 : ∀ i, 1272 ≤ i → i < 1280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1272) (count := 8) (by decide +kernel)

private theorem checked1264_1280 : ∀ i, 1264 ≤ i → i < 1280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1264_1272 checked1272_1280

private theorem checked1248_1280 : ∀ i, 1248 ≤ i → i < 1280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1248_1264 checked1264_1280

private theorem checked1216_1280 : ∀ i, 1216 ≤ i → i < 1280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1216_1248 checked1248_1280

private theorem checked1152_1280 : ∀ i, 1152 ≤ i → i < 1280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1152_1216 checked1216_1280

private theorem checked1024_1280 : ∀ i, 1024 ≤ i → i < 1280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1152 checked1152_1280

end Part01024

namespace Part01280

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked1280_1288 : ∀ i, 1280 ≤ i → i < 1288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1288_1296 : ∀ i, 1288 ≤ i → i < 1296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1288) (count := 8) (by decide +kernel)

private theorem checked1280_1296 : ∀ i, 1280 ≤ i → i < 1296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1280_1288 checked1288_1296

set_option maxHeartbeats 2000000 in
private theorem checked1296_1304 : ∀ i, 1296 ≤ i → i < 1304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1304_1312 : ∀ i, 1304 ≤ i → i < 1312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1304) (count := 8) (by decide +kernel)

private theorem checked1296_1312 : ∀ i, 1296 ≤ i → i < 1312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1296_1304 checked1304_1312

private theorem checked1280_1312 : ∀ i, 1280 ≤ i → i < 1312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1280_1296 checked1296_1312

set_option maxHeartbeats 2000000 in
private theorem checked1312_1320 : ∀ i, 1312 ≤ i → i < 1320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1320_1328 : ∀ i, 1320 ≤ i → i < 1328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1320) (count := 8) (by decide +kernel)

private theorem checked1312_1328 : ∀ i, 1312 ≤ i → i < 1328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1312_1320 checked1320_1328

set_option maxHeartbeats 2000000 in
private theorem checked1328_1336 : ∀ i, 1328 ≤ i → i < 1336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1336_1344 : ∀ i, 1336 ≤ i → i < 1344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1336) (count := 8) (by decide +kernel)

private theorem checked1328_1344 : ∀ i, 1328 ≤ i → i < 1344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1328_1336 checked1336_1344

private theorem checked1312_1344 : ∀ i, 1312 ≤ i → i < 1344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1312_1328 checked1328_1344

private theorem checked1280_1344 : ∀ i, 1280 ≤ i → i < 1344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1280_1312 checked1312_1344

set_option maxHeartbeats 2000000 in
private theorem checked1344_1352 : ∀ i, 1344 ≤ i → i < 1352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1352_1360 : ∀ i, 1352 ≤ i → i < 1360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1352) (count := 8) (by decide +kernel)

private theorem checked1344_1360 : ∀ i, 1344 ≤ i → i < 1360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1344_1352 checked1352_1360

set_option maxHeartbeats 2000000 in
private theorem checked1360_1368 : ∀ i, 1360 ≤ i → i < 1368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1368_1376 : ∀ i, 1368 ≤ i → i < 1376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1368) (count := 8) (by decide +kernel)

private theorem checked1360_1376 : ∀ i, 1360 ≤ i → i < 1376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1360_1368 checked1368_1376

private theorem checked1344_1376 : ∀ i, 1344 ≤ i → i < 1376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1344_1360 checked1360_1376

set_option maxHeartbeats 2000000 in
private theorem checked1376_1384 : ∀ i, 1376 ≤ i → i < 1384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1384_1392 : ∀ i, 1384 ≤ i → i < 1392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1384) (count := 8) (by decide +kernel)

private theorem checked1376_1392 : ∀ i, 1376 ≤ i → i < 1392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1376_1384 checked1384_1392

set_option maxHeartbeats 2000000 in
private theorem checked1392_1400 : ∀ i, 1392 ≤ i → i < 1400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1400_1408 : ∀ i, 1400 ≤ i → i < 1408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1400) (count := 8) (by decide +kernel)

private theorem checked1392_1408 : ∀ i, 1392 ≤ i → i < 1408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1392_1400 checked1400_1408

private theorem checked1376_1408 : ∀ i, 1376 ≤ i → i < 1408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1376_1392 checked1392_1408

private theorem checked1344_1408 : ∀ i, 1344 ≤ i → i < 1408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1344_1376 checked1376_1408

private theorem checked1280_1408 : ∀ i, 1280 ≤ i → i < 1408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1280_1344 checked1344_1408

set_option maxHeartbeats 2000000 in
private theorem checked1408_1416 : ∀ i, 1408 ≤ i → i < 1416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1416_1424 : ∀ i, 1416 ≤ i → i < 1424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1416) (count := 8) (by decide +kernel)

private theorem checked1408_1424 : ∀ i, 1408 ≤ i → i < 1424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1408_1416 checked1416_1424

set_option maxHeartbeats 2000000 in
private theorem checked1424_1432 : ∀ i, 1424 ≤ i → i < 1432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1432_1440 : ∀ i, 1432 ≤ i → i < 1440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1432) (count := 8) (by decide +kernel)

private theorem checked1424_1440 : ∀ i, 1424 ≤ i → i < 1440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1424_1432 checked1432_1440

private theorem checked1408_1440 : ∀ i, 1408 ≤ i → i < 1440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1408_1424 checked1424_1440

set_option maxHeartbeats 2000000 in
private theorem checked1440_1448 : ∀ i, 1440 ≤ i → i < 1448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1448_1456 : ∀ i, 1448 ≤ i → i < 1456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1448) (count := 8) (by decide +kernel)

private theorem checked1440_1456 : ∀ i, 1440 ≤ i → i < 1456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1440_1448 checked1448_1456

set_option maxHeartbeats 2000000 in
private theorem checked1456_1464 : ∀ i, 1456 ≤ i → i < 1464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1464_1472 : ∀ i, 1464 ≤ i → i < 1472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1464) (count := 8) (by decide +kernel)

private theorem checked1456_1472 : ∀ i, 1456 ≤ i → i < 1472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1456_1464 checked1464_1472

private theorem checked1440_1472 : ∀ i, 1440 ≤ i → i < 1472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1440_1456 checked1456_1472

private theorem checked1408_1472 : ∀ i, 1408 ≤ i → i < 1472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1408_1440 checked1440_1472

set_option maxHeartbeats 2000000 in
private theorem checked1472_1480 : ∀ i, 1472 ≤ i → i < 1480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1480_1488 : ∀ i, 1480 ≤ i → i < 1488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1480) (count := 8) (by decide +kernel)

private theorem checked1472_1488 : ∀ i, 1472 ≤ i → i < 1488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1472_1480 checked1480_1488

set_option maxHeartbeats 2000000 in
private theorem checked1488_1496 : ∀ i, 1488 ≤ i → i < 1496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1496_1504 : ∀ i, 1496 ≤ i → i < 1504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1496) (count := 8) (by decide +kernel)

private theorem checked1488_1504 : ∀ i, 1488 ≤ i → i < 1504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1488_1496 checked1496_1504

private theorem checked1472_1504 : ∀ i, 1472 ≤ i → i < 1504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1472_1488 checked1488_1504

set_option maxHeartbeats 2000000 in
private theorem checked1504_1512 : ∀ i, 1504 ≤ i → i < 1512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1512_1520 : ∀ i, 1512 ≤ i → i < 1520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1512) (count := 8) (by decide +kernel)

private theorem checked1504_1520 : ∀ i, 1504 ≤ i → i < 1520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1504_1512 checked1512_1520

set_option maxHeartbeats 2000000 in
private theorem checked1520_1528 : ∀ i, 1520 ≤ i → i < 1528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1528_1536 : ∀ i, 1528 ≤ i → i < 1536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1528) (count := 8) (by decide +kernel)

private theorem checked1520_1536 : ∀ i, 1520 ≤ i → i < 1536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1520_1528 checked1528_1536

private theorem checked1504_1536 : ∀ i, 1504 ≤ i → i < 1536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1504_1520 checked1520_1536

private theorem checked1472_1536 : ∀ i, 1472 ≤ i → i < 1536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1472_1504 checked1504_1536

private theorem checked1408_1536 : ∀ i, 1408 ≤ i → i < 1536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1408_1472 checked1472_1536

private theorem checked1280_1536 : ∀ i, 1280 ≤ i → i < 1536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1280_1408 checked1408_1536

end Part01280

namespace Part01536

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked1536_1544 : ∀ i, 1536 ≤ i → i < 1544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1544_1552 : ∀ i, 1544 ≤ i → i < 1552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1544) (count := 8) (by decide +kernel)

private theorem checked1536_1552 : ∀ i, 1536 ≤ i → i < 1552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1536_1544 checked1544_1552

set_option maxHeartbeats 2000000 in
private theorem checked1552_1560 : ∀ i, 1552 ≤ i → i < 1560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1560_1568 : ∀ i, 1560 ≤ i → i < 1568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1560) (count := 8) (by decide +kernel)

private theorem checked1552_1568 : ∀ i, 1552 ≤ i → i < 1568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1552_1560 checked1560_1568

private theorem checked1536_1568 : ∀ i, 1536 ≤ i → i < 1568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1536_1552 checked1552_1568

set_option maxHeartbeats 2000000 in
private theorem checked1568_1576 : ∀ i, 1568 ≤ i → i < 1576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1576_1584 : ∀ i, 1576 ≤ i → i < 1584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1576) (count := 8) (by decide +kernel)

private theorem checked1568_1584 : ∀ i, 1568 ≤ i → i < 1584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1568_1576 checked1576_1584

set_option maxHeartbeats 2000000 in
private theorem checked1584_1592 : ∀ i, 1584 ≤ i → i < 1592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1592_1600 : ∀ i, 1592 ≤ i → i < 1600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1592) (count := 8) (by decide +kernel)

private theorem checked1584_1600 : ∀ i, 1584 ≤ i → i < 1600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1584_1592 checked1592_1600

private theorem checked1568_1600 : ∀ i, 1568 ≤ i → i < 1600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1568_1584 checked1584_1600

private theorem checked1536_1600 : ∀ i, 1536 ≤ i → i < 1600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1536_1568 checked1568_1600

set_option maxHeartbeats 2000000 in
private theorem checked1600_1608 : ∀ i, 1600 ≤ i → i < 1608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1608_1616 : ∀ i, 1608 ≤ i → i < 1616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1608) (count := 8) (by decide +kernel)

private theorem checked1600_1616 : ∀ i, 1600 ≤ i → i < 1616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1600_1608 checked1608_1616

set_option maxHeartbeats 2000000 in
private theorem checked1616_1624 : ∀ i, 1616 ≤ i → i < 1624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1624_1632 : ∀ i, 1624 ≤ i → i < 1632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1624) (count := 8) (by decide +kernel)

private theorem checked1616_1632 : ∀ i, 1616 ≤ i → i < 1632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1616_1624 checked1624_1632

private theorem checked1600_1632 : ∀ i, 1600 ≤ i → i < 1632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1600_1616 checked1616_1632

set_option maxHeartbeats 2000000 in
private theorem checked1632_1640 : ∀ i, 1632 ≤ i → i < 1640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1640_1648 : ∀ i, 1640 ≤ i → i < 1648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1640) (count := 8) (by decide +kernel)

private theorem checked1632_1648 : ∀ i, 1632 ≤ i → i < 1648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1632_1640 checked1640_1648

set_option maxHeartbeats 2000000 in
private theorem checked1648_1656 : ∀ i, 1648 ≤ i → i < 1656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1656_1664 : ∀ i, 1656 ≤ i → i < 1664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1656) (count := 8) (by decide +kernel)

private theorem checked1648_1664 : ∀ i, 1648 ≤ i → i < 1664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1648_1656 checked1656_1664

private theorem checked1632_1664 : ∀ i, 1632 ≤ i → i < 1664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1632_1648 checked1648_1664

private theorem checked1600_1664 : ∀ i, 1600 ≤ i → i < 1664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1600_1632 checked1632_1664

private theorem checked1536_1664 : ∀ i, 1536 ≤ i → i < 1664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1536_1600 checked1600_1664

set_option maxHeartbeats 2000000 in
private theorem checked1664_1672 : ∀ i, 1664 ≤ i → i < 1672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1672_1680 : ∀ i, 1672 ≤ i → i < 1680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1672) (count := 8) (by decide +kernel)

private theorem checked1664_1680 : ∀ i, 1664 ≤ i → i < 1680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1664_1672 checked1672_1680

set_option maxHeartbeats 2000000 in
private theorem checked1680_1688 : ∀ i, 1680 ≤ i → i < 1688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1688_1696 : ∀ i, 1688 ≤ i → i < 1696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1688) (count := 8) (by decide +kernel)

private theorem checked1680_1696 : ∀ i, 1680 ≤ i → i < 1696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1680_1688 checked1688_1696

private theorem checked1664_1696 : ∀ i, 1664 ≤ i → i < 1696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1664_1680 checked1680_1696

set_option maxHeartbeats 2000000 in
private theorem checked1696_1704 : ∀ i, 1696 ≤ i → i < 1704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1704_1712 : ∀ i, 1704 ≤ i → i < 1712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1704) (count := 8) (by decide +kernel)

private theorem checked1696_1712 : ∀ i, 1696 ≤ i → i < 1712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1696_1704 checked1704_1712

set_option maxHeartbeats 2000000 in
private theorem checked1712_1720 : ∀ i, 1712 ≤ i → i < 1720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1720_1728 : ∀ i, 1720 ≤ i → i < 1728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1720) (count := 8) (by decide +kernel)

private theorem checked1712_1728 : ∀ i, 1712 ≤ i → i < 1728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1712_1720 checked1720_1728

private theorem checked1696_1728 : ∀ i, 1696 ≤ i → i < 1728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1696_1712 checked1712_1728

private theorem checked1664_1728 : ∀ i, 1664 ≤ i → i < 1728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1664_1696 checked1696_1728

set_option maxHeartbeats 2000000 in
private theorem checked1728_1736 : ∀ i, 1728 ≤ i → i < 1736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1736_1744 : ∀ i, 1736 ≤ i → i < 1744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1736) (count := 8) (by decide +kernel)

private theorem checked1728_1744 : ∀ i, 1728 ≤ i → i < 1744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1728_1736 checked1736_1744

set_option maxHeartbeats 2000000 in
private theorem checked1744_1752 : ∀ i, 1744 ≤ i → i < 1752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1752_1760 : ∀ i, 1752 ≤ i → i < 1760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1752) (count := 8) (by decide +kernel)

private theorem checked1744_1760 : ∀ i, 1744 ≤ i → i < 1760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1744_1752 checked1752_1760

private theorem checked1728_1760 : ∀ i, 1728 ≤ i → i < 1760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1728_1744 checked1744_1760

set_option maxHeartbeats 2000000 in
private theorem checked1760_1768 : ∀ i, 1760 ≤ i → i < 1768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1768_1776 : ∀ i, 1768 ≤ i → i < 1776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1768) (count := 8) (by decide +kernel)

private theorem checked1760_1776 : ∀ i, 1760 ≤ i → i < 1776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1760_1768 checked1768_1776

set_option maxHeartbeats 2000000 in
private theorem checked1776_1784 : ∀ i, 1776 ≤ i → i < 1784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1784_1792 : ∀ i, 1784 ≤ i → i < 1792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1784) (count := 8) (by decide +kernel)

private theorem checked1776_1792 : ∀ i, 1776 ≤ i → i < 1792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1776_1784 checked1784_1792

private theorem checked1760_1792 : ∀ i, 1760 ≤ i → i < 1792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1760_1776 checked1776_1792

private theorem checked1728_1792 : ∀ i, 1728 ≤ i → i < 1792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1728_1760 checked1760_1792

private theorem checked1664_1792 : ∀ i, 1664 ≤ i → i < 1792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1664_1728 checked1728_1792

private theorem checked1536_1792 : ∀ i, 1536 ≤ i → i < 1792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1536_1664 checked1664_1792

end Part01536

namespace Part01792

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked1792_1800 : ∀ i, 1792 ≤ i → i < 1800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1800_1808 : ∀ i, 1800 ≤ i → i < 1808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1800) (count := 8) (by decide +kernel)

private theorem checked1792_1808 : ∀ i, 1792 ≤ i → i < 1808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1792_1800 checked1800_1808

set_option maxHeartbeats 2000000 in
private theorem checked1808_1816 : ∀ i, 1808 ≤ i → i < 1816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1816_1824 : ∀ i, 1816 ≤ i → i < 1824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1816) (count := 8) (by decide +kernel)

private theorem checked1808_1824 : ∀ i, 1808 ≤ i → i < 1824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1808_1816 checked1816_1824

private theorem checked1792_1824 : ∀ i, 1792 ≤ i → i < 1824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1792_1808 checked1808_1824

set_option maxHeartbeats 2000000 in
private theorem checked1824_1832 : ∀ i, 1824 ≤ i → i < 1832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1832_1840 : ∀ i, 1832 ≤ i → i < 1840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1832) (count := 8) (by decide +kernel)

private theorem checked1824_1840 : ∀ i, 1824 ≤ i → i < 1840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1824_1832 checked1832_1840

set_option maxHeartbeats 2000000 in
private theorem checked1840_1848 : ∀ i, 1840 ≤ i → i < 1848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1848_1856 : ∀ i, 1848 ≤ i → i < 1856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1848) (count := 8) (by decide +kernel)

private theorem checked1840_1856 : ∀ i, 1840 ≤ i → i < 1856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1840_1848 checked1848_1856

private theorem checked1824_1856 : ∀ i, 1824 ≤ i → i < 1856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1824_1840 checked1840_1856

private theorem checked1792_1856 : ∀ i, 1792 ≤ i → i < 1856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1792_1824 checked1824_1856

set_option maxHeartbeats 2000000 in
private theorem checked1856_1864 : ∀ i, 1856 ≤ i → i < 1864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1864_1872 : ∀ i, 1864 ≤ i → i < 1872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1864) (count := 8) (by decide +kernel)

private theorem checked1856_1872 : ∀ i, 1856 ≤ i → i < 1872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1856_1864 checked1864_1872

set_option maxHeartbeats 2000000 in
private theorem checked1872_1880 : ∀ i, 1872 ≤ i → i < 1880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1880_1888 : ∀ i, 1880 ≤ i → i < 1888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1880) (count := 8) (by decide +kernel)

private theorem checked1872_1888 : ∀ i, 1872 ≤ i → i < 1888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1872_1880 checked1880_1888

private theorem checked1856_1888 : ∀ i, 1856 ≤ i → i < 1888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1856_1872 checked1872_1888

set_option maxHeartbeats 2000000 in
private theorem checked1888_1896 : ∀ i, 1888 ≤ i → i < 1896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1896_1904 : ∀ i, 1896 ≤ i → i < 1904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1896) (count := 8) (by decide +kernel)

private theorem checked1888_1904 : ∀ i, 1888 ≤ i → i < 1904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1888_1896 checked1896_1904

set_option maxHeartbeats 2000000 in
private theorem checked1904_1912 : ∀ i, 1904 ≤ i → i < 1912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1912_1920 : ∀ i, 1912 ≤ i → i < 1920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1912) (count := 8) (by decide +kernel)

private theorem checked1904_1920 : ∀ i, 1904 ≤ i → i < 1920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1904_1912 checked1912_1920

private theorem checked1888_1920 : ∀ i, 1888 ≤ i → i < 1920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1888_1904 checked1904_1920

private theorem checked1856_1920 : ∀ i, 1856 ≤ i → i < 1920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1856_1888 checked1888_1920

private theorem checked1792_1920 : ∀ i, 1792 ≤ i → i < 1920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1792_1856 checked1856_1920

set_option maxHeartbeats 2000000 in
private theorem checked1920_1928 : ∀ i, 1920 ≤ i → i < 1928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1928_1936 : ∀ i, 1928 ≤ i → i < 1936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1928) (count := 8) (by decide +kernel)

private theorem checked1920_1936 : ∀ i, 1920 ≤ i → i < 1936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1920_1928 checked1928_1936

set_option maxHeartbeats 2000000 in
private theorem checked1936_1944 : ∀ i, 1936 ≤ i → i < 1944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1944_1952 : ∀ i, 1944 ≤ i → i < 1952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1944) (count := 8) (by decide +kernel)

private theorem checked1936_1952 : ∀ i, 1936 ≤ i → i < 1952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1936_1944 checked1944_1952

private theorem checked1920_1952 : ∀ i, 1920 ≤ i → i < 1952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1920_1936 checked1936_1952

set_option maxHeartbeats 2000000 in
private theorem checked1952_1960 : ∀ i, 1952 ≤ i → i < 1960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1960_1968 : ∀ i, 1960 ≤ i → i < 1968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1960) (count := 8) (by decide +kernel)

private theorem checked1952_1968 : ∀ i, 1952 ≤ i → i < 1968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1952_1960 checked1960_1968

set_option maxHeartbeats 2000000 in
private theorem checked1968_1976 : ∀ i, 1968 ≤ i → i < 1976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1976_1984 : ∀ i, 1976 ≤ i → i < 1984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1976) (count := 8) (by decide +kernel)

private theorem checked1968_1984 : ∀ i, 1968 ≤ i → i < 1984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1968_1976 checked1976_1984

private theorem checked1952_1984 : ∀ i, 1952 ≤ i → i < 1984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1952_1968 checked1968_1984

private theorem checked1920_1984 : ∀ i, 1920 ≤ i → i < 1984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1920_1952 checked1952_1984

set_option maxHeartbeats 2000000 in
private theorem checked1984_1992 : ∀ i, 1984 ≤ i → i < 1992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked1992_2000 : ∀ i, 1992 ≤ i → i < 2000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1992) (count := 8) (by decide +kernel)

private theorem checked1984_2000 : ∀ i, 1984 ≤ i → i < 2000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1984_1992 checked1992_2000

set_option maxHeartbeats 2000000 in
private theorem checked2000_2008 : ∀ i, 2000 ≤ i → i < 2008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2008_2016 : ∀ i, 2008 ≤ i → i < 2016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2008) (count := 8) (by decide +kernel)

private theorem checked2000_2016 : ∀ i, 2000 ≤ i → i < 2016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2000_2008 checked2008_2016

private theorem checked1984_2016 : ∀ i, 1984 ≤ i → i < 2016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1984_2000 checked2000_2016

set_option maxHeartbeats 2000000 in
private theorem checked2016_2024 : ∀ i, 2016 ≤ i → i < 2024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2024_2032 : ∀ i, 2024 ≤ i → i < 2032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2024) (count := 8) (by decide +kernel)

private theorem checked2016_2032 : ∀ i, 2016 ≤ i → i < 2032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2016_2024 checked2024_2032

set_option maxHeartbeats 2000000 in
private theorem checked2032_2040 : ∀ i, 2032 ≤ i → i < 2040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2040_2048 : ∀ i, 2040 ≤ i → i < 2048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2040) (count := 8) (by decide +kernel)

private theorem checked2032_2048 : ∀ i, 2032 ≤ i → i < 2048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2032_2040 checked2040_2048

private theorem checked2016_2048 : ∀ i, 2016 ≤ i → i < 2048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2016_2032 checked2032_2048

private theorem checked1984_2048 : ∀ i, 1984 ≤ i → i < 2048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1984_2016 checked2016_2048

private theorem checked1920_2048 : ∀ i, 1920 ≤ i → i < 2048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1920_1984 checked1984_2048

private theorem checked1792_2048 : ∀ i, 1792 ≤ i → i < 2048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1792_1920 checked1920_2048

end Part01792

theorem checked (i : Nat) (lo : 1024 ≤ i) (hi : i < 2048) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split Part01024.checked1024_1280
  Part01280.checked1280_1536)
  (replay_split Part01536.checked1536_1792
  Part01792.checked1792_2048)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From01024
