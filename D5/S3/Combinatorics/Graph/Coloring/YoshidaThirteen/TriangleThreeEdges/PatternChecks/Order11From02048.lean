/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order11From02048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-11 chain patterns at indices 2048 through 3071. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order11From02048

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part02048

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked2048_2056 : ∀ i, 2048 ≤ i → i < 2056 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2056_2064 : ∀ i, 2056 ≤ i → i < 2064 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2056) (count := 8) (by decide +kernel)

private theorem checked2048_2064 : ∀ i, 2048 ≤ i → i < 2064 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2048_2056 checked2056_2064

set_option maxHeartbeats 2000000 in
private theorem checked2064_2072 : ∀ i, 2064 ≤ i → i < 2072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2072_2080 : ∀ i, 2072 ≤ i → i < 2080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2072) (count := 8) (by decide +kernel)

private theorem checked2064_2080 : ∀ i, 2064 ≤ i → i < 2080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2064_2072 checked2072_2080

private theorem checked2048_2080 : ∀ i, 2048 ≤ i → i < 2080 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2048_2064 checked2064_2080

set_option maxHeartbeats 2000000 in
private theorem checked2080_2088 : ∀ i, 2080 ≤ i → i < 2088 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2088_2096 : ∀ i, 2088 ≤ i → i < 2096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2088) (count := 8) (by decide +kernel)

private theorem checked2080_2096 : ∀ i, 2080 ≤ i → i < 2096 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2080_2088 checked2088_2096

set_option maxHeartbeats 2000000 in
private theorem checked2096_2104 : ∀ i, 2096 ≤ i → i < 2104 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2104_2112 : ∀ i, 2104 ≤ i → i < 2112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2104) (count := 8) (by decide +kernel)

private theorem checked2096_2112 : ∀ i, 2096 ≤ i → i < 2112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2096_2104 checked2104_2112

private theorem checked2080_2112 : ∀ i, 2080 ≤ i → i < 2112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2080_2096 checked2096_2112

private theorem checked2048_2112 : ∀ i, 2048 ≤ i → i < 2112 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2048_2080 checked2080_2112

set_option maxHeartbeats 2000000 in
private theorem checked2112_2120 : ∀ i, 2112 ≤ i → i < 2120 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2120_2128 : ∀ i, 2120 ≤ i → i < 2128 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2120) (count := 8) (by decide +kernel)

private theorem checked2112_2128 : ∀ i, 2112 ≤ i → i < 2128 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2112_2120 checked2120_2128

set_option maxHeartbeats 2000000 in
private theorem checked2128_2136 : ∀ i, 2128 ≤ i → i < 2136 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2136_2144 : ∀ i, 2136 ≤ i → i < 2144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2136) (count := 8) (by decide +kernel)

private theorem checked2128_2144 : ∀ i, 2128 ≤ i → i < 2144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2128_2136 checked2136_2144

private theorem checked2112_2144 : ∀ i, 2112 ≤ i → i < 2144 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2112_2128 checked2128_2144

set_option maxHeartbeats 2000000 in
private theorem checked2144_2152 : ∀ i, 2144 ≤ i → i < 2152 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2152_2160 : ∀ i, 2152 ≤ i → i < 2160 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2152) (count := 8) (by decide +kernel)

private theorem checked2144_2160 : ∀ i, 2144 ≤ i → i < 2160 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2144_2152 checked2152_2160

set_option maxHeartbeats 2000000 in
private theorem checked2160_2168 : ∀ i, 2160 ≤ i → i < 2168 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2168_2176 : ∀ i, 2168 ≤ i → i < 2176 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2168) (count := 8) (by decide +kernel)

private theorem checked2160_2176 : ∀ i, 2160 ≤ i → i < 2176 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2160_2168 checked2168_2176

private theorem checked2144_2176 : ∀ i, 2144 ≤ i → i < 2176 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2144_2160 checked2160_2176

private theorem checked2112_2176 : ∀ i, 2112 ≤ i → i < 2176 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2112_2144 checked2144_2176

private theorem checked2048_2176 : ∀ i, 2048 ≤ i → i < 2176 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2048_2112 checked2112_2176

set_option maxHeartbeats 2000000 in
private theorem checked2176_2184 : ∀ i, 2176 ≤ i → i < 2184 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2184_2192 : ∀ i, 2184 ≤ i → i < 2192 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2184) (count := 8) (by decide +kernel)

private theorem checked2176_2192 : ∀ i, 2176 ≤ i → i < 2192 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2176_2184 checked2184_2192

set_option maxHeartbeats 2000000 in
private theorem checked2192_2200 : ∀ i, 2192 ≤ i → i < 2200 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2192) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2200_2208 : ∀ i, 2200 ≤ i → i < 2208 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2200) (count := 8) (by decide +kernel)

private theorem checked2192_2208 : ∀ i, 2192 ≤ i → i < 2208 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2192_2200 checked2200_2208

private theorem checked2176_2208 : ∀ i, 2176 ≤ i → i < 2208 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2176_2192 checked2192_2208

set_option maxHeartbeats 2000000 in
private theorem checked2208_2216 : ∀ i, 2208 ≤ i → i < 2216 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2208) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2216_2224 : ∀ i, 2216 ≤ i → i < 2224 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2216) (count := 8) (by decide +kernel)

private theorem checked2208_2224 : ∀ i, 2208 ≤ i → i < 2224 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2208_2216 checked2216_2224

set_option maxHeartbeats 2000000 in
private theorem checked2224_2232 : ∀ i, 2224 ≤ i → i < 2232 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2224) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2232_2240 : ∀ i, 2232 ≤ i → i < 2240 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2232) (count := 8) (by decide +kernel)

private theorem checked2224_2240 : ∀ i, 2224 ≤ i → i < 2240 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2224_2232 checked2232_2240

private theorem checked2208_2240 : ∀ i, 2208 ≤ i → i < 2240 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2208_2224 checked2224_2240

private theorem checked2176_2240 : ∀ i, 2176 ≤ i → i < 2240 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2176_2208 checked2208_2240

set_option maxHeartbeats 2000000 in
private theorem checked2240_2248 : ∀ i, 2240 ≤ i → i < 2248 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2240) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2248_2256 : ∀ i, 2248 ≤ i → i < 2256 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2248) (count := 8) (by decide +kernel)

private theorem checked2240_2256 : ∀ i, 2240 ≤ i → i < 2256 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2240_2248 checked2248_2256

set_option maxHeartbeats 2000000 in
private theorem checked2256_2264 : ∀ i, 2256 ≤ i → i < 2264 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2256) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2264_2272 : ∀ i, 2264 ≤ i → i < 2272 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2264) (count := 8) (by decide +kernel)

private theorem checked2256_2272 : ∀ i, 2256 ≤ i → i < 2272 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2256_2264 checked2264_2272

private theorem checked2240_2272 : ∀ i, 2240 ≤ i → i < 2272 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2240_2256 checked2256_2272

set_option maxHeartbeats 2000000 in
private theorem checked2272_2280 : ∀ i, 2272 ≤ i → i < 2280 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2272) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2280_2288 : ∀ i, 2280 ≤ i → i < 2288 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2280) (count := 8) (by decide +kernel)

private theorem checked2272_2288 : ∀ i, 2272 ≤ i → i < 2288 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2272_2280 checked2280_2288

set_option maxHeartbeats 2000000 in
private theorem checked2288_2296 : ∀ i, 2288 ≤ i → i < 2296 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2288) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2296_2304 : ∀ i, 2296 ≤ i → i < 2304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2296) (count := 8) (by decide +kernel)

private theorem checked2288_2304 : ∀ i, 2288 ≤ i → i < 2304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2288_2296 checked2296_2304

private theorem checked2272_2304 : ∀ i, 2272 ≤ i → i < 2304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2272_2288 checked2288_2304

private theorem checked2240_2304 : ∀ i, 2240 ≤ i → i < 2304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2240_2272 checked2272_2304

private theorem checked2176_2304 : ∀ i, 2176 ≤ i → i < 2304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2176_2240 checked2240_2304

private theorem checked2048_2304 : ∀ i, 2048 ≤ i → i < 2304 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2048_2176 checked2176_2304

end Part02048

namespace Part02304

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked2304_2312 : ∀ i, 2304 ≤ i → i < 2312 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2304) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2312_2320 : ∀ i, 2312 ≤ i → i < 2320 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2312) (count := 8) (by decide +kernel)

private theorem checked2304_2320 : ∀ i, 2304 ≤ i → i < 2320 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2304_2312 checked2312_2320

set_option maxHeartbeats 2000000 in
private theorem checked2320_2328 : ∀ i, 2320 ≤ i → i < 2328 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2320) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2328_2336 : ∀ i, 2328 ≤ i → i < 2336 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2328) (count := 8) (by decide +kernel)

private theorem checked2320_2336 : ∀ i, 2320 ≤ i → i < 2336 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2320_2328 checked2328_2336

private theorem checked2304_2336 : ∀ i, 2304 ≤ i → i < 2336 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2304_2320 checked2320_2336

set_option maxHeartbeats 2000000 in
private theorem checked2336_2344 : ∀ i, 2336 ≤ i → i < 2344 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2336) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2344_2352 : ∀ i, 2344 ≤ i → i < 2352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2344) (count := 8) (by decide +kernel)

private theorem checked2336_2352 : ∀ i, 2336 ≤ i → i < 2352 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2336_2344 checked2344_2352

set_option maxHeartbeats 2000000 in
private theorem checked2352_2360 : ∀ i, 2352 ≤ i → i < 2360 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2352) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2360_2368 : ∀ i, 2360 ≤ i → i < 2368 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2360) (count := 8) (by decide +kernel)

private theorem checked2352_2368 : ∀ i, 2352 ≤ i → i < 2368 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2352_2360 checked2360_2368

private theorem checked2336_2368 : ∀ i, 2336 ≤ i → i < 2368 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2336_2352 checked2352_2368

private theorem checked2304_2368 : ∀ i, 2304 ≤ i → i < 2368 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2304_2336 checked2336_2368

set_option maxHeartbeats 2000000 in
private theorem checked2368_2376 : ∀ i, 2368 ≤ i → i < 2376 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2368) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2376_2384 : ∀ i, 2376 ≤ i → i < 2384 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2376) (count := 8) (by decide +kernel)

private theorem checked2368_2384 : ∀ i, 2368 ≤ i → i < 2384 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2368_2376 checked2376_2384

set_option maxHeartbeats 2000000 in
private theorem checked2384_2392 : ∀ i, 2384 ≤ i → i < 2392 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2384) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2392_2400 : ∀ i, 2392 ≤ i → i < 2400 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2392) (count := 8) (by decide +kernel)

private theorem checked2384_2400 : ∀ i, 2384 ≤ i → i < 2400 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2384_2392 checked2392_2400

private theorem checked2368_2400 : ∀ i, 2368 ≤ i → i < 2400 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2368_2384 checked2384_2400

set_option maxHeartbeats 2000000 in
private theorem checked2400_2408 : ∀ i, 2400 ≤ i → i < 2408 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2400) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2408_2416 : ∀ i, 2408 ≤ i → i < 2416 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2408) (count := 8) (by decide +kernel)

private theorem checked2400_2416 : ∀ i, 2400 ≤ i → i < 2416 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2400_2408 checked2408_2416

set_option maxHeartbeats 2000000 in
private theorem checked2416_2424 : ∀ i, 2416 ≤ i → i < 2424 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2416) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2424_2432 : ∀ i, 2424 ≤ i → i < 2432 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2424) (count := 8) (by decide +kernel)

private theorem checked2416_2432 : ∀ i, 2416 ≤ i → i < 2432 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2416_2424 checked2424_2432

private theorem checked2400_2432 : ∀ i, 2400 ≤ i → i < 2432 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2400_2416 checked2416_2432

private theorem checked2368_2432 : ∀ i, 2368 ≤ i → i < 2432 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2368_2400 checked2400_2432

private theorem checked2304_2432 : ∀ i, 2304 ≤ i → i < 2432 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2304_2368 checked2368_2432

set_option maxHeartbeats 2000000 in
private theorem checked2432_2440 : ∀ i, 2432 ≤ i → i < 2440 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2432) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2440_2448 : ∀ i, 2440 ≤ i → i < 2448 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2440) (count := 8) (by decide +kernel)

private theorem checked2432_2448 : ∀ i, 2432 ≤ i → i < 2448 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2432_2440 checked2440_2448

set_option maxHeartbeats 2000000 in
private theorem checked2448_2456 : ∀ i, 2448 ≤ i → i < 2456 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2448) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2456_2464 : ∀ i, 2456 ≤ i → i < 2464 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2456) (count := 8) (by decide +kernel)

private theorem checked2448_2464 : ∀ i, 2448 ≤ i → i < 2464 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2448_2456 checked2456_2464

private theorem checked2432_2464 : ∀ i, 2432 ≤ i → i < 2464 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2432_2448 checked2448_2464

set_option maxHeartbeats 2000000 in
private theorem checked2464_2472 : ∀ i, 2464 ≤ i → i < 2472 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2464) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2472_2480 : ∀ i, 2472 ≤ i → i < 2480 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2472) (count := 8) (by decide +kernel)

private theorem checked2464_2480 : ∀ i, 2464 ≤ i → i < 2480 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2464_2472 checked2472_2480

set_option maxHeartbeats 2000000 in
private theorem checked2480_2488 : ∀ i, 2480 ≤ i → i < 2488 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2480) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2488_2496 : ∀ i, 2488 ≤ i → i < 2496 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2488) (count := 8) (by decide +kernel)

private theorem checked2480_2496 : ∀ i, 2480 ≤ i → i < 2496 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2480_2488 checked2488_2496

private theorem checked2464_2496 : ∀ i, 2464 ≤ i → i < 2496 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2464_2480 checked2480_2496

private theorem checked2432_2496 : ∀ i, 2432 ≤ i → i < 2496 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2432_2464 checked2464_2496

set_option maxHeartbeats 2000000 in
private theorem checked2496_2504 : ∀ i, 2496 ≤ i → i < 2504 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2496) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2504_2512 : ∀ i, 2504 ≤ i → i < 2512 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2504) (count := 8) (by decide +kernel)

private theorem checked2496_2512 : ∀ i, 2496 ≤ i → i < 2512 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2496_2504 checked2504_2512

set_option maxHeartbeats 2000000 in
private theorem checked2512_2520 : ∀ i, 2512 ≤ i → i < 2520 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2512) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2520_2528 : ∀ i, 2520 ≤ i → i < 2528 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2520) (count := 8) (by decide +kernel)

private theorem checked2512_2528 : ∀ i, 2512 ≤ i → i < 2528 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2512_2520 checked2520_2528

private theorem checked2496_2528 : ∀ i, 2496 ≤ i → i < 2528 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2496_2512 checked2512_2528

set_option maxHeartbeats 2000000 in
private theorem checked2528_2536 : ∀ i, 2528 ≤ i → i < 2536 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2528) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2536_2544 : ∀ i, 2536 ≤ i → i < 2544 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2536) (count := 8) (by decide +kernel)

private theorem checked2528_2544 : ∀ i, 2528 ≤ i → i < 2544 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2528_2536 checked2536_2544

set_option maxHeartbeats 2000000 in
private theorem checked2544_2552 : ∀ i, 2544 ≤ i → i < 2552 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2544) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2552_2560 : ∀ i, 2552 ≤ i → i < 2560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2552) (count := 8) (by decide +kernel)

private theorem checked2544_2560 : ∀ i, 2544 ≤ i → i < 2560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2544_2552 checked2552_2560

private theorem checked2528_2560 : ∀ i, 2528 ≤ i → i < 2560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2528_2544 checked2544_2560

private theorem checked2496_2560 : ∀ i, 2496 ≤ i → i < 2560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2496_2528 checked2528_2560

private theorem checked2432_2560 : ∀ i, 2432 ≤ i → i < 2560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2432_2496 checked2496_2560

private theorem checked2304_2560 : ∀ i, 2304 ≤ i → i < 2560 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2304_2432 checked2432_2560

end Part02304

namespace Part02560

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked2560_2568 : ∀ i, 2560 ≤ i → i < 2568 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2560) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2568_2576 : ∀ i, 2568 ≤ i → i < 2576 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2568) (count := 8) (by decide +kernel)

private theorem checked2560_2576 : ∀ i, 2560 ≤ i → i < 2576 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2560_2568 checked2568_2576

set_option maxHeartbeats 2000000 in
private theorem checked2576_2584 : ∀ i, 2576 ≤ i → i < 2584 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2576) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2584_2592 : ∀ i, 2584 ≤ i → i < 2592 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2584) (count := 8) (by decide +kernel)

private theorem checked2576_2592 : ∀ i, 2576 ≤ i → i < 2592 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2576_2584 checked2584_2592

private theorem checked2560_2592 : ∀ i, 2560 ≤ i → i < 2592 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2560_2576 checked2576_2592

set_option maxHeartbeats 2000000 in
private theorem checked2592_2600 : ∀ i, 2592 ≤ i → i < 2600 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2592) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2600_2608 : ∀ i, 2600 ≤ i → i < 2608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2600) (count := 8) (by decide +kernel)

private theorem checked2592_2608 : ∀ i, 2592 ≤ i → i < 2608 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2592_2600 checked2600_2608

set_option maxHeartbeats 2000000 in
private theorem checked2608_2616 : ∀ i, 2608 ≤ i → i < 2616 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2608) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2616_2624 : ∀ i, 2616 ≤ i → i < 2624 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2616) (count := 8) (by decide +kernel)

private theorem checked2608_2624 : ∀ i, 2608 ≤ i → i < 2624 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2608_2616 checked2616_2624

private theorem checked2592_2624 : ∀ i, 2592 ≤ i → i < 2624 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2592_2608 checked2608_2624

private theorem checked2560_2624 : ∀ i, 2560 ≤ i → i < 2624 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2560_2592 checked2592_2624

set_option maxHeartbeats 2000000 in
private theorem checked2624_2632 : ∀ i, 2624 ≤ i → i < 2632 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2624) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2632_2640 : ∀ i, 2632 ≤ i → i < 2640 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2632) (count := 8) (by decide +kernel)

private theorem checked2624_2640 : ∀ i, 2624 ≤ i → i < 2640 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2624_2632 checked2632_2640

set_option maxHeartbeats 2000000 in
private theorem checked2640_2648 : ∀ i, 2640 ≤ i → i < 2648 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2640) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2648_2656 : ∀ i, 2648 ≤ i → i < 2656 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2648) (count := 8) (by decide +kernel)

private theorem checked2640_2656 : ∀ i, 2640 ≤ i → i < 2656 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2640_2648 checked2648_2656

private theorem checked2624_2656 : ∀ i, 2624 ≤ i → i < 2656 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2624_2640 checked2640_2656

set_option maxHeartbeats 2000000 in
private theorem checked2656_2664 : ∀ i, 2656 ≤ i → i < 2664 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2656) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2664_2672 : ∀ i, 2664 ≤ i → i < 2672 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2664) (count := 8) (by decide +kernel)

private theorem checked2656_2672 : ∀ i, 2656 ≤ i → i < 2672 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2656_2664 checked2664_2672

set_option maxHeartbeats 2000000 in
private theorem checked2672_2680 : ∀ i, 2672 ≤ i → i < 2680 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2672) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2680_2688 : ∀ i, 2680 ≤ i → i < 2688 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2680) (count := 8) (by decide +kernel)

private theorem checked2672_2688 : ∀ i, 2672 ≤ i → i < 2688 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2672_2680 checked2680_2688

private theorem checked2656_2688 : ∀ i, 2656 ≤ i → i < 2688 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2656_2672 checked2672_2688

private theorem checked2624_2688 : ∀ i, 2624 ≤ i → i < 2688 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2624_2656 checked2656_2688

private theorem checked2560_2688 : ∀ i, 2560 ≤ i → i < 2688 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2560_2624 checked2624_2688

set_option maxHeartbeats 2000000 in
private theorem checked2688_2696 : ∀ i, 2688 ≤ i → i < 2696 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2688) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2696_2704 : ∀ i, 2696 ≤ i → i < 2704 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2696) (count := 8) (by decide +kernel)

private theorem checked2688_2704 : ∀ i, 2688 ≤ i → i < 2704 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2688_2696 checked2696_2704

set_option maxHeartbeats 2000000 in
private theorem checked2704_2712 : ∀ i, 2704 ≤ i → i < 2712 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2704) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2712_2720 : ∀ i, 2712 ≤ i → i < 2720 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2712) (count := 8) (by decide +kernel)

private theorem checked2704_2720 : ∀ i, 2704 ≤ i → i < 2720 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2704_2712 checked2712_2720

private theorem checked2688_2720 : ∀ i, 2688 ≤ i → i < 2720 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2688_2704 checked2704_2720

set_option maxHeartbeats 2000000 in
private theorem checked2720_2728 : ∀ i, 2720 ≤ i → i < 2728 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2720) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2728_2736 : ∀ i, 2728 ≤ i → i < 2736 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2728) (count := 8) (by decide +kernel)

private theorem checked2720_2736 : ∀ i, 2720 ≤ i → i < 2736 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2720_2728 checked2728_2736

set_option maxHeartbeats 2000000 in
private theorem checked2736_2744 : ∀ i, 2736 ≤ i → i < 2744 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2736) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2744_2752 : ∀ i, 2744 ≤ i → i < 2752 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2744) (count := 8) (by decide +kernel)

private theorem checked2736_2752 : ∀ i, 2736 ≤ i → i < 2752 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2736_2744 checked2744_2752

private theorem checked2720_2752 : ∀ i, 2720 ≤ i → i < 2752 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2720_2736 checked2736_2752

private theorem checked2688_2752 : ∀ i, 2688 ≤ i → i < 2752 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2688_2720 checked2720_2752

set_option maxHeartbeats 2000000 in
private theorem checked2752_2760 : ∀ i, 2752 ≤ i → i < 2760 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2752) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2760_2768 : ∀ i, 2760 ≤ i → i < 2768 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2760) (count := 8) (by decide +kernel)

private theorem checked2752_2768 : ∀ i, 2752 ≤ i → i < 2768 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2752_2760 checked2760_2768

set_option maxHeartbeats 2000000 in
private theorem checked2768_2776 : ∀ i, 2768 ≤ i → i < 2776 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2768) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2776_2784 : ∀ i, 2776 ≤ i → i < 2784 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2776) (count := 8) (by decide +kernel)

private theorem checked2768_2784 : ∀ i, 2768 ≤ i → i < 2784 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2768_2776 checked2776_2784

private theorem checked2752_2784 : ∀ i, 2752 ≤ i → i < 2784 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2752_2768 checked2768_2784

set_option maxHeartbeats 2000000 in
private theorem checked2784_2792 : ∀ i, 2784 ≤ i → i < 2792 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2784) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2792_2800 : ∀ i, 2792 ≤ i → i < 2800 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2792) (count := 8) (by decide +kernel)

private theorem checked2784_2800 : ∀ i, 2784 ≤ i → i < 2800 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2784_2792 checked2792_2800

set_option maxHeartbeats 2000000 in
private theorem checked2800_2808 : ∀ i, 2800 ≤ i → i < 2808 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2800) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2808_2816 : ∀ i, 2808 ≤ i → i < 2816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2808) (count := 8) (by decide +kernel)

private theorem checked2800_2816 : ∀ i, 2800 ≤ i → i < 2816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2800_2808 checked2808_2816

private theorem checked2784_2816 : ∀ i, 2784 ≤ i → i < 2816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2784_2800 checked2800_2816

private theorem checked2752_2816 : ∀ i, 2752 ≤ i → i < 2816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2752_2784 checked2784_2816

private theorem checked2688_2816 : ∀ i, 2688 ≤ i → i < 2816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2688_2752 checked2752_2816

private theorem checked2560_2816 : ∀ i, 2560 ≤ i → i < 2816 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2560_2688 checked2688_2816

end Part02560

namespace Part02816

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked2816_2824 : ∀ i, 2816 ≤ i → i < 2824 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2816) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2824_2832 : ∀ i, 2824 ≤ i → i < 2832 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2824) (count := 8) (by decide +kernel)

private theorem checked2816_2832 : ∀ i, 2816 ≤ i → i < 2832 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2816_2824 checked2824_2832

set_option maxHeartbeats 2000000 in
private theorem checked2832_2840 : ∀ i, 2832 ≤ i → i < 2840 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2832) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2840_2848 : ∀ i, 2840 ≤ i → i < 2848 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2840) (count := 8) (by decide +kernel)

private theorem checked2832_2848 : ∀ i, 2832 ≤ i → i < 2848 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2832_2840 checked2840_2848

private theorem checked2816_2848 : ∀ i, 2816 ≤ i → i < 2848 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2816_2832 checked2832_2848

set_option maxHeartbeats 2000000 in
private theorem checked2848_2856 : ∀ i, 2848 ≤ i → i < 2856 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2848) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2856_2864 : ∀ i, 2856 ≤ i → i < 2864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2856) (count := 8) (by decide +kernel)

private theorem checked2848_2864 : ∀ i, 2848 ≤ i → i < 2864 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2848_2856 checked2856_2864

set_option maxHeartbeats 2000000 in
private theorem checked2864_2872 : ∀ i, 2864 ≤ i → i < 2872 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2864) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2872_2880 : ∀ i, 2872 ≤ i → i < 2880 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2872) (count := 8) (by decide +kernel)

private theorem checked2864_2880 : ∀ i, 2864 ≤ i → i < 2880 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2864_2872 checked2872_2880

private theorem checked2848_2880 : ∀ i, 2848 ≤ i → i < 2880 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2848_2864 checked2864_2880

private theorem checked2816_2880 : ∀ i, 2816 ≤ i → i < 2880 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2816_2848 checked2848_2880

set_option maxHeartbeats 2000000 in
private theorem checked2880_2888 : ∀ i, 2880 ≤ i → i < 2888 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2880) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2888_2896 : ∀ i, 2888 ≤ i → i < 2896 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2888) (count := 8) (by decide +kernel)

private theorem checked2880_2896 : ∀ i, 2880 ≤ i → i < 2896 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2880_2888 checked2888_2896

set_option maxHeartbeats 2000000 in
private theorem checked2896_2904 : ∀ i, 2896 ≤ i → i < 2904 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2896) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2904_2912 : ∀ i, 2904 ≤ i → i < 2912 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2904) (count := 8) (by decide +kernel)

private theorem checked2896_2912 : ∀ i, 2896 ≤ i → i < 2912 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2896_2904 checked2904_2912

private theorem checked2880_2912 : ∀ i, 2880 ≤ i → i < 2912 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2880_2896 checked2896_2912

set_option maxHeartbeats 2000000 in
private theorem checked2912_2920 : ∀ i, 2912 ≤ i → i < 2920 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2912) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2920_2928 : ∀ i, 2920 ≤ i → i < 2928 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2920) (count := 8) (by decide +kernel)

private theorem checked2912_2928 : ∀ i, 2912 ≤ i → i < 2928 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2912_2920 checked2920_2928

set_option maxHeartbeats 2000000 in
private theorem checked2928_2936 : ∀ i, 2928 ≤ i → i < 2936 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2928) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2936_2944 : ∀ i, 2936 ≤ i → i < 2944 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2936) (count := 8) (by decide +kernel)

private theorem checked2928_2944 : ∀ i, 2928 ≤ i → i < 2944 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2928_2936 checked2936_2944

private theorem checked2912_2944 : ∀ i, 2912 ≤ i → i < 2944 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2912_2928 checked2928_2944

private theorem checked2880_2944 : ∀ i, 2880 ≤ i → i < 2944 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2880_2912 checked2912_2944

private theorem checked2816_2944 : ∀ i, 2816 ≤ i → i < 2944 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2816_2880 checked2880_2944

set_option maxHeartbeats 2000000 in
private theorem checked2944_2952 : ∀ i, 2944 ≤ i → i < 2952 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2944) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2952_2960 : ∀ i, 2952 ≤ i → i < 2960 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2952) (count := 8) (by decide +kernel)

private theorem checked2944_2960 : ∀ i, 2944 ≤ i → i < 2960 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2944_2952 checked2952_2960

set_option maxHeartbeats 2000000 in
private theorem checked2960_2968 : ∀ i, 2960 ≤ i → i < 2968 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2960) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2968_2976 : ∀ i, 2968 ≤ i → i < 2976 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2968) (count := 8) (by decide +kernel)

private theorem checked2960_2976 : ∀ i, 2960 ≤ i → i < 2976 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2960_2968 checked2968_2976

private theorem checked2944_2976 : ∀ i, 2944 ≤ i → i < 2976 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2944_2960 checked2960_2976

set_option maxHeartbeats 2000000 in
private theorem checked2976_2984 : ∀ i, 2976 ≤ i → i < 2984 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2976) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked2984_2992 : ∀ i, 2984 ≤ i → i < 2992 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2984) (count := 8) (by decide +kernel)

private theorem checked2976_2992 : ∀ i, 2976 ≤ i → i < 2992 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2976_2984 checked2984_2992

set_option maxHeartbeats 2000000 in
private theorem checked2992_3000 : ∀ i, 2992 ≤ i → i < 3000 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 2992) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3000_3008 : ∀ i, 3000 ≤ i → i < 3008 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3000) (count := 8) (by decide +kernel)

private theorem checked2992_3008 : ∀ i, 2992 ≤ i → i < 3008 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2992_3000 checked3000_3008

private theorem checked2976_3008 : ∀ i, 2976 ≤ i → i < 3008 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2976_2992 checked2992_3008

private theorem checked2944_3008 : ∀ i, 2944 ≤ i → i < 3008 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2944_2976 checked2976_3008

set_option maxHeartbeats 2000000 in
private theorem checked3008_3016 : ∀ i, 3008 ≤ i → i < 3016 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3008) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3016_3024 : ∀ i, 3016 ≤ i → i < 3024 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3016) (count := 8) (by decide +kernel)

private theorem checked3008_3024 : ∀ i, 3008 ≤ i → i < 3024 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3008_3016 checked3016_3024

set_option maxHeartbeats 2000000 in
private theorem checked3024_3032 : ∀ i, 3024 ≤ i → i < 3032 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3024) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3032_3040 : ∀ i, 3032 ≤ i → i < 3040 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3032) (count := 8) (by decide +kernel)

private theorem checked3024_3040 : ∀ i, 3024 ≤ i → i < 3040 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3024_3032 checked3032_3040

private theorem checked3008_3040 : ∀ i, 3008 ≤ i → i < 3040 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3008_3024 checked3024_3040

set_option maxHeartbeats 2000000 in
private theorem checked3040_3048 : ∀ i, 3040 ≤ i → i < 3048 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3040) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3048_3056 : ∀ i, 3048 ≤ i → i < 3056 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3048) (count := 8) (by decide +kernel)

private theorem checked3040_3056 : ∀ i, 3040 ≤ i → i < 3056 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3040_3048 checked3048_3056

set_option maxHeartbeats 2000000 in
private theorem checked3056_3064 : ∀ i, 3056 ≤ i → i < 3064 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3056) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked3064_3072 : ∀ i, 3064 ≤ i → i < 3072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 3064) (count := 8) (by decide +kernel)

private theorem checked3056_3072 : ∀ i, 3056 ≤ i → i < 3072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3056_3064 checked3064_3072

private theorem checked3040_3072 : ∀ i, 3040 ≤ i → i < 3072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3040_3056 checked3056_3072

private theorem checked3008_3072 : ∀ i, 3008 ≤ i → i < 3072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked3008_3040 checked3040_3072

private theorem checked2944_3072 : ∀ i, 2944 ≤ i → i < 3072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2944_3008 checked3008_3072

private theorem checked2816_3072 : ∀ i, 2816 ≤ i → i < 3072 → checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked2816_2944 checked2944_3072

end Part02816

theorem checked (i : Nat) (lo : 2048 ≤ i) (hi : i < 3072) :
    checkPatternAt edges 11 (table.read 11 i) = true :=
  (replay_split (replay_split Part02048.checked2048_2304
  Part02304.checked2304_2560)
  (replay_split Part02560.checked2560_2816
  Part02816.checked2816_3072)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order11From02048
