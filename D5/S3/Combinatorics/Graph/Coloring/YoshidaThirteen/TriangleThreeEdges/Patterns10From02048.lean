/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns10From02048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 2048 through 4095. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From02048

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part02048

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked2048_2056 : ∀ i, 2048 ≤ i → i < 2056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2056_2064 : ∀ i, 2056 ≤ i → i < 2064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2056) (count := 8) rfl

private theorem checked2048_2064 : ∀ i, 2048 ≤ i → i < 2064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2048_2056 checked2056_2064

set_option maxHeartbeats 2000000 in
private theorem checked2064_2072 : ∀ i, 2064 ≤ i → i < 2072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2072_2080 : ∀ i, 2072 ≤ i → i < 2080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2072) (count := 8) rfl

private theorem checked2064_2080 : ∀ i, 2064 ≤ i → i < 2080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2064_2072 checked2072_2080

private theorem checked2048_2080 : ∀ i, 2048 ≤ i → i < 2080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2048_2064 checked2064_2080

set_option maxHeartbeats 2000000 in
private theorem checked2080_2088 : ∀ i, 2080 ≤ i → i < 2088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2088_2096 : ∀ i, 2088 ≤ i → i < 2096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2088) (count := 8) rfl

private theorem checked2080_2096 : ∀ i, 2080 ≤ i → i < 2096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2080_2088 checked2088_2096

set_option maxHeartbeats 2000000 in
private theorem checked2096_2104 : ∀ i, 2096 ≤ i → i < 2104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2104_2112 : ∀ i, 2104 ≤ i → i < 2112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2104) (count := 8) rfl

private theorem checked2096_2112 : ∀ i, 2096 ≤ i → i < 2112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2096_2104 checked2104_2112

private theorem checked2080_2112 : ∀ i, 2080 ≤ i → i < 2112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2080_2096 checked2096_2112

private theorem checked2048_2112 : ∀ i, 2048 ≤ i → i < 2112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2048_2080 checked2080_2112

set_option maxHeartbeats 2000000 in
private theorem checked2112_2120 : ∀ i, 2112 ≤ i → i < 2120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2120_2128 : ∀ i, 2120 ≤ i → i < 2128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2120) (count := 8) rfl

private theorem checked2112_2128 : ∀ i, 2112 ≤ i → i < 2128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2112_2120 checked2120_2128

set_option maxHeartbeats 2000000 in
private theorem checked2128_2136 : ∀ i, 2128 ≤ i → i < 2136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2136_2144 : ∀ i, 2136 ≤ i → i < 2144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2136) (count := 8) rfl

private theorem checked2128_2144 : ∀ i, 2128 ≤ i → i < 2144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2128_2136 checked2136_2144

private theorem checked2112_2144 : ∀ i, 2112 ≤ i → i < 2144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2112_2128 checked2128_2144

set_option maxHeartbeats 2000000 in
private theorem checked2144_2152 : ∀ i, 2144 ≤ i → i < 2152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2152_2160 : ∀ i, 2152 ≤ i → i < 2160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2152) (count := 8) rfl

private theorem checked2144_2160 : ∀ i, 2144 ≤ i → i < 2160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2144_2152 checked2152_2160

set_option maxHeartbeats 2000000 in
private theorem checked2160_2168 : ∀ i, 2160 ≤ i → i < 2168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2168_2176 : ∀ i, 2168 ≤ i → i < 2176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2168) (count := 8) rfl

private theorem checked2160_2176 : ∀ i, 2160 ≤ i → i < 2176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2160_2168 checked2168_2176

private theorem checked2144_2176 : ∀ i, 2144 ≤ i → i < 2176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2144_2160 checked2160_2176

private theorem checked2112_2176 : ∀ i, 2112 ≤ i → i < 2176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2112_2144 checked2144_2176

private theorem checked2048_2176 : ∀ i, 2048 ≤ i → i < 2176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2048_2112 checked2112_2176

set_option maxHeartbeats 2000000 in
private theorem checked2176_2184 : ∀ i, 2176 ≤ i → i < 2184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2184_2192 : ∀ i, 2184 ≤ i → i < 2192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2184) (count := 8) rfl

private theorem checked2176_2192 : ∀ i, 2176 ≤ i → i < 2192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2176_2184 checked2184_2192

set_option maxHeartbeats 2000000 in
private theorem checked2192_2200 : ∀ i, 2192 ≤ i → i < 2200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2200_2208 : ∀ i, 2200 ≤ i → i < 2208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2200) (count := 8) rfl

private theorem checked2192_2208 : ∀ i, 2192 ≤ i → i < 2208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2192_2200 checked2200_2208

private theorem checked2176_2208 : ∀ i, 2176 ≤ i → i < 2208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2176_2192 checked2192_2208

set_option maxHeartbeats 2000000 in
private theorem checked2208_2216 : ∀ i, 2208 ≤ i → i < 2216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2216_2224 : ∀ i, 2216 ≤ i → i < 2224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2216) (count := 8) rfl

private theorem checked2208_2224 : ∀ i, 2208 ≤ i → i < 2224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2208_2216 checked2216_2224

set_option maxHeartbeats 2000000 in
private theorem checked2224_2232 : ∀ i, 2224 ≤ i → i < 2232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2232_2240 : ∀ i, 2232 ≤ i → i < 2240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2232) (count := 8) rfl

private theorem checked2224_2240 : ∀ i, 2224 ≤ i → i < 2240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2224_2232 checked2232_2240

private theorem checked2208_2240 : ∀ i, 2208 ≤ i → i < 2240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2208_2224 checked2224_2240

private theorem checked2176_2240 : ∀ i, 2176 ≤ i → i < 2240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2176_2208 checked2208_2240

set_option maxHeartbeats 2000000 in
private theorem checked2240_2248 : ∀ i, 2240 ≤ i → i < 2248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2248_2256 : ∀ i, 2248 ≤ i → i < 2256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2248) (count := 8) rfl

private theorem checked2240_2256 : ∀ i, 2240 ≤ i → i < 2256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2240_2248 checked2248_2256

set_option maxHeartbeats 2000000 in
private theorem checked2256_2264 : ∀ i, 2256 ≤ i → i < 2264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2264_2272 : ∀ i, 2264 ≤ i → i < 2272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2264) (count := 8) rfl

private theorem checked2256_2272 : ∀ i, 2256 ≤ i → i < 2272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2256_2264 checked2264_2272

private theorem checked2240_2272 : ∀ i, 2240 ≤ i → i < 2272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2240_2256 checked2256_2272

set_option maxHeartbeats 2000000 in
private theorem checked2272_2280 : ∀ i, 2272 ≤ i → i < 2280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2280_2288 : ∀ i, 2280 ≤ i → i < 2288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2280) (count := 8) rfl

private theorem checked2272_2288 : ∀ i, 2272 ≤ i → i < 2288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2272_2280 checked2280_2288

set_option maxHeartbeats 2000000 in
private theorem checked2288_2296 : ∀ i, 2288 ≤ i → i < 2296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2296_2304 : ∀ i, 2296 ≤ i → i < 2304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2296) (count := 8) rfl

private theorem checked2288_2304 : ∀ i, 2288 ≤ i → i < 2304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2288_2296 checked2296_2304

private theorem checked2272_2304 : ∀ i, 2272 ≤ i → i < 2304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2272_2288 checked2288_2304

private theorem checked2240_2304 : ∀ i, 2240 ≤ i → i < 2304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2240_2272 checked2272_2304

private theorem checked2176_2304 : ∀ i, 2176 ≤ i → i < 2304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2176_2240 checked2240_2304

private theorem checked2048_2304 : ∀ i, 2048 ≤ i → i < 2304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2048_2176 checked2176_2304

end Part02048

namespace Part02304

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked2304_2312 : ∀ i, 2304 ≤ i → i < 2312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2312_2320 : ∀ i, 2312 ≤ i → i < 2320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2312) (count := 8) rfl

private theorem checked2304_2320 : ∀ i, 2304 ≤ i → i < 2320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2304_2312 checked2312_2320

set_option maxHeartbeats 2000000 in
private theorem checked2320_2328 : ∀ i, 2320 ≤ i → i < 2328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2328_2336 : ∀ i, 2328 ≤ i → i < 2336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2328) (count := 8) rfl

private theorem checked2320_2336 : ∀ i, 2320 ≤ i → i < 2336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2320_2328 checked2328_2336

private theorem checked2304_2336 : ∀ i, 2304 ≤ i → i < 2336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2304_2320 checked2320_2336

set_option maxHeartbeats 2000000 in
private theorem checked2336_2344 : ∀ i, 2336 ≤ i → i < 2344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2344_2352 : ∀ i, 2344 ≤ i → i < 2352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2344) (count := 8) rfl

private theorem checked2336_2352 : ∀ i, 2336 ≤ i → i < 2352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2336_2344 checked2344_2352

set_option maxHeartbeats 2000000 in
private theorem checked2352_2360 : ∀ i, 2352 ≤ i → i < 2360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2360_2368 : ∀ i, 2360 ≤ i → i < 2368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2360) (count := 8) rfl

private theorem checked2352_2368 : ∀ i, 2352 ≤ i → i < 2368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2352_2360 checked2360_2368

private theorem checked2336_2368 : ∀ i, 2336 ≤ i → i < 2368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2336_2352 checked2352_2368

private theorem checked2304_2368 : ∀ i, 2304 ≤ i → i < 2368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2304_2336 checked2336_2368

set_option maxHeartbeats 2000000 in
private theorem checked2368_2376 : ∀ i, 2368 ≤ i → i < 2376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2376_2384 : ∀ i, 2376 ≤ i → i < 2384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2376) (count := 8) rfl

private theorem checked2368_2384 : ∀ i, 2368 ≤ i → i < 2384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2368_2376 checked2376_2384

set_option maxHeartbeats 2000000 in
private theorem checked2384_2392 : ∀ i, 2384 ≤ i → i < 2392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2392_2400 : ∀ i, 2392 ≤ i → i < 2400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2392) (count := 8) rfl

private theorem checked2384_2400 : ∀ i, 2384 ≤ i → i < 2400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2384_2392 checked2392_2400

private theorem checked2368_2400 : ∀ i, 2368 ≤ i → i < 2400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2368_2384 checked2384_2400

set_option maxHeartbeats 2000000 in
private theorem checked2400_2408 : ∀ i, 2400 ≤ i → i < 2408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2408_2416 : ∀ i, 2408 ≤ i → i < 2416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2408) (count := 8) rfl

private theorem checked2400_2416 : ∀ i, 2400 ≤ i → i < 2416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2400_2408 checked2408_2416

set_option maxHeartbeats 2000000 in
private theorem checked2416_2424 : ∀ i, 2416 ≤ i → i < 2424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2424_2432 : ∀ i, 2424 ≤ i → i < 2432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2424) (count := 8) rfl

private theorem checked2416_2432 : ∀ i, 2416 ≤ i → i < 2432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2416_2424 checked2424_2432

private theorem checked2400_2432 : ∀ i, 2400 ≤ i → i < 2432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2400_2416 checked2416_2432

private theorem checked2368_2432 : ∀ i, 2368 ≤ i → i < 2432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2368_2400 checked2400_2432

private theorem checked2304_2432 : ∀ i, 2304 ≤ i → i < 2432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2304_2368 checked2368_2432

set_option maxHeartbeats 2000000 in
private theorem checked2432_2440 : ∀ i, 2432 ≤ i → i < 2440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2440_2448 : ∀ i, 2440 ≤ i → i < 2448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2440) (count := 8) rfl

private theorem checked2432_2448 : ∀ i, 2432 ≤ i → i < 2448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2432_2440 checked2440_2448

set_option maxHeartbeats 2000000 in
private theorem checked2448_2456 : ∀ i, 2448 ≤ i → i < 2456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2456_2464 : ∀ i, 2456 ≤ i → i < 2464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2456) (count := 8) rfl

private theorem checked2448_2464 : ∀ i, 2448 ≤ i → i < 2464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2448_2456 checked2456_2464

private theorem checked2432_2464 : ∀ i, 2432 ≤ i → i < 2464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2432_2448 checked2448_2464

set_option maxHeartbeats 2000000 in
private theorem checked2464_2472 : ∀ i, 2464 ≤ i → i < 2472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2472_2480 : ∀ i, 2472 ≤ i → i < 2480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2472) (count := 8) rfl

private theorem checked2464_2480 : ∀ i, 2464 ≤ i → i < 2480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2464_2472 checked2472_2480

set_option maxHeartbeats 2000000 in
private theorem checked2480_2488 : ∀ i, 2480 ≤ i → i < 2488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2488_2496 : ∀ i, 2488 ≤ i → i < 2496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2488) (count := 8) rfl

private theorem checked2480_2496 : ∀ i, 2480 ≤ i → i < 2496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2480_2488 checked2488_2496

private theorem checked2464_2496 : ∀ i, 2464 ≤ i → i < 2496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2464_2480 checked2480_2496

private theorem checked2432_2496 : ∀ i, 2432 ≤ i → i < 2496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2432_2464 checked2464_2496

set_option maxHeartbeats 2000000 in
private theorem checked2496_2504 : ∀ i, 2496 ≤ i → i < 2504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2504_2512 : ∀ i, 2504 ≤ i → i < 2512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2504) (count := 8) rfl

private theorem checked2496_2512 : ∀ i, 2496 ≤ i → i < 2512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2496_2504 checked2504_2512

set_option maxHeartbeats 2000000 in
private theorem checked2512_2520 : ∀ i, 2512 ≤ i → i < 2520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2520_2528 : ∀ i, 2520 ≤ i → i < 2528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2520) (count := 8) rfl

private theorem checked2512_2528 : ∀ i, 2512 ≤ i → i < 2528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2512_2520 checked2520_2528

private theorem checked2496_2528 : ∀ i, 2496 ≤ i → i < 2528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2496_2512 checked2512_2528

set_option maxHeartbeats 2000000 in
private theorem checked2528_2536 : ∀ i, 2528 ≤ i → i < 2536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2536_2544 : ∀ i, 2536 ≤ i → i < 2544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2536) (count := 8) rfl

private theorem checked2528_2544 : ∀ i, 2528 ≤ i → i < 2544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2528_2536 checked2536_2544

set_option maxHeartbeats 2000000 in
private theorem checked2544_2552 : ∀ i, 2544 ≤ i → i < 2552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2552_2560 : ∀ i, 2552 ≤ i → i < 2560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2552) (count := 8) rfl

private theorem checked2544_2560 : ∀ i, 2544 ≤ i → i < 2560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2544_2552 checked2552_2560

private theorem checked2528_2560 : ∀ i, 2528 ≤ i → i < 2560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2528_2544 checked2544_2560

private theorem checked2496_2560 : ∀ i, 2496 ≤ i → i < 2560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2496_2528 checked2528_2560

private theorem checked2432_2560 : ∀ i, 2432 ≤ i → i < 2560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2432_2496 checked2496_2560

private theorem checked2304_2560 : ∀ i, 2304 ≤ i → i < 2560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2304_2432 checked2432_2560

end Part02304

namespace Part02560

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked2560_2568 : ∀ i, 2560 ≤ i → i < 2568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2568_2576 : ∀ i, 2568 ≤ i → i < 2576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2568) (count := 8) rfl

private theorem checked2560_2576 : ∀ i, 2560 ≤ i → i < 2576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2560_2568 checked2568_2576

set_option maxHeartbeats 2000000 in
private theorem checked2576_2584 : ∀ i, 2576 ≤ i → i < 2584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2584_2592 : ∀ i, 2584 ≤ i → i < 2592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2584) (count := 8) rfl

private theorem checked2576_2592 : ∀ i, 2576 ≤ i → i < 2592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2576_2584 checked2584_2592

private theorem checked2560_2592 : ∀ i, 2560 ≤ i → i < 2592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2560_2576 checked2576_2592

set_option maxHeartbeats 2000000 in
private theorem checked2592_2600 : ∀ i, 2592 ≤ i → i < 2600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2600_2608 : ∀ i, 2600 ≤ i → i < 2608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2600) (count := 8) rfl

private theorem checked2592_2608 : ∀ i, 2592 ≤ i → i < 2608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2592_2600 checked2600_2608

set_option maxHeartbeats 2000000 in
private theorem checked2608_2616 : ∀ i, 2608 ≤ i → i < 2616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2616_2624 : ∀ i, 2616 ≤ i → i < 2624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2616) (count := 8) rfl

private theorem checked2608_2624 : ∀ i, 2608 ≤ i → i < 2624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2608_2616 checked2616_2624

private theorem checked2592_2624 : ∀ i, 2592 ≤ i → i < 2624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2592_2608 checked2608_2624

private theorem checked2560_2624 : ∀ i, 2560 ≤ i → i < 2624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2560_2592 checked2592_2624

set_option maxHeartbeats 2000000 in
private theorem checked2624_2632 : ∀ i, 2624 ≤ i → i < 2632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2632_2640 : ∀ i, 2632 ≤ i → i < 2640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2632) (count := 8) rfl

private theorem checked2624_2640 : ∀ i, 2624 ≤ i → i < 2640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2624_2632 checked2632_2640

set_option maxHeartbeats 2000000 in
private theorem checked2640_2648 : ∀ i, 2640 ≤ i → i < 2648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2648_2656 : ∀ i, 2648 ≤ i → i < 2656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2648) (count := 8) rfl

private theorem checked2640_2656 : ∀ i, 2640 ≤ i → i < 2656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2640_2648 checked2648_2656

private theorem checked2624_2656 : ∀ i, 2624 ≤ i → i < 2656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2624_2640 checked2640_2656

set_option maxHeartbeats 2000000 in
private theorem checked2656_2664 : ∀ i, 2656 ≤ i → i < 2664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2664_2672 : ∀ i, 2664 ≤ i → i < 2672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2664) (count := 8) rfl

private theorem checked2656_2672 : ∀ i, 2656 ≤ i → i < 2672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2656_2664 checked2664_2672

set_option maxHeartbeats 2000000 in
private theorem checked2672_2680 : ∀ i, 2672 ≤ i → i < 2680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2680_2688 : ∀ i, 2680 ≤ i → i < 2688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2680) (count := 8) rfl

private theorem checked2672_2688 : ∀ i, 2672 ≤ i → i < 2688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2672_2680 checked2680_2688

private theorem checked2656_2688 : ∀ i, 2656 ≤ i → i < 2688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2656_2672 checked2672_2688

private theorem checked2624_2688 : ∀ i, 2624 ≤ i → i < 2688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2624_2656 checked2656_2688

private theorem checked2560_2688 : ∀ i, 2560 ≤ i → i < 2688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2560_2624 checked2624_2688

set_option maxHeartbeats 2000000 in
private theorem checked2688_2696 : ∀ i, 2688 ≤ i → i < 2696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2696_2704 : ∀ i, 2696 ≤ i → i < 2704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2696) (count := 8) rfl

private theorem checked2688_2704 : ∀ i, 2688 ≤ i → i < 2704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2688_2696 checked2696_2704

set_option maxHeartbeats 2000000 in
private theorem checked2704_2712 : ∀ i, 2704 ≤ i → i < 2712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2712_2720 : ∀ i, 2712 ≤ i → i < 2720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2712) (count := 8) rfl

private theorem checked2704_2720 : ∀ i, 2704 ≤ i → i < 2720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2704_2712 checked2712_2720

private theorem checked2688_2720 : ∀ i, 2688 ≤ i → i < 2720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2688_2704 checked2704_2720

set_option maxHeartbeats 2000000 in
private theorem checked2720_2728 : ∀ i, 2720 ≤ i → i < 2728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2728_2736 : ∀ i, 2728 ≤ i → i < 2736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2728) (count := 8) rfl

private theorem checked2720_2736 : ∀ i, 2720 ≤ i → i < 2736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2720_2728 checked2728_2736

set_option maxHeartbeats 2000000 in
private theorem checked2736_2744 : ∀ i, 2736 ≤ i → i < 2744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2744_2752 : ∀ i, 2744 ≤ i → i < 2752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2744) (count := 8) rfl

private theorem checked2736_2752 : ∀ i, 2736 ≤ i → i < 2752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2736_2744 checked2744_2752

private theorem checked2720_2752 : ∀ i, 2720 ≤ i → i < 2752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2720_2736 checked2736_2752

private theorem checked2688_2752 : ∀ i, 2688 ≤ i → i < 2752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2688_2720 checked2720_2752

set_option maxHeartbeats 2000000 in
private theorem checked2752_2760 : ∀ i, 2752 ≤ i → i < 2760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2760_2768 : ∀ i, 2760 ≤ i → i < 2768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2760) (count := 8) rfl

private theorem checked2752_2768 : ∀ i, 2752 ≤ i → i < 2768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2752_2760 checked2760_2768

set_option maxHeartbeats 2000000 in
private theorem checked2768_2776 : ∀ i, 2768 ≤ i → i < 2776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2776_2784 : ∀ i, 2776 ≤ i → i < 2784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2776) (count := 8) rfl

private theorem checked2768_2784 : ∀ i, 2768 ≤ i → i < 2784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2768_2776 checked2776_2784

private theorem checked2752_2784 : ∀ i, 2752 ≤ i → i < 2784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2752_2768 checked2768_2784

set_option maxHeartbeats 2000000 in
private theorem checked2784_2792 : ∀ i, 2784 ≤ i → i < 2792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2792_2800 : ∀ i, 2792 ≤ i → i < 2800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2792) (count := 8) rfl

private theorem checked2784_2800 : ∀ i, 2784 ≤ i → i < 2800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2784_2792 checked2792_2800

set_option maxHeartbeats 2000000 in
private theorem checked2800_2808 : ∀ i, 2800 ≤ i → i < 2808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2808_2816 : ∀ i, 2808 ≤ i → i < 2816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2808) (count := 8) rfl

private theorem checked2800_2816 : ∀ i, 2800 ≤ i → i < 2816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2800_2808 checked2808_2816

private theorem checked2784_2816 : ∀ i, 2784 ≤ i → i < 2816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2784_2800 checked2800_2816

private theorem checked2752_2816 : ∀ i, 2752 ≤ i → i < 2816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2752_2784 checked2784_2816

private theorem checked2688_2816 : ∀ i, 2688 ≤ i → i < 2816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2688_2752 checked2752_2816

private theorem checked2560_2816 : ∀ i, 2560 ≤ i → i < 2816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2560_2688 checked2688_2816

end Part02560

namespace Part02816

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked2816_2824 : ∀ i, 2816 ≤ i → i < 2824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2824_2832 : ∀ i, 2824 ≤ i → i < 2832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2824) (count := 8) rfl

private theorem checked2816_2832 : ∀ i, 2816 ≤ i → i < 2832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2816_2824 checked2824_2832

set_option maxHeartbeats 2000000 in
private theorem checked2832_2840 : ∀ i, 2832 ≤ i → i < 2840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2840_2848 : ∀ i, 2840 ≤ i → i < 2848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2840) (count := 8) rfl

private theorem checked2832_2848 : ∀ i, 2832 ≤ i → i < 2848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2832_2840 checked2840_2848

private theorem checked2816_2848 : ∀ i, 2816 ≤ i → i < 2848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2816_2832 checked2832_2848

set_option maxHeartbeats 2000000 in
private theorem checked2848_2856 : ∀ i, 2848 ≤ i → i < 2856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2856_2864 : ∀ i, 2856 ≤ i → i < 2864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2856) (count := 8) rfl

private theorem checked2848_2864 : ∀ i, 2848 ≤ i → i < 2864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2848_2856 checked2856_2864

set_option maxHeartbeats 2000000 in
private theorem checked2864_2872 : ∀ i, 2864 ≤ i → i < 2872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2872_2880 : ∀ i, 2872 ≤ i → i < 2880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2872) (count := 8) rfl

private theorem checked2864_2880 : ∀ i, 2864 ≤ i → i < 2880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2864_2872 checked2872_2880

private theorem checked2848_2880 : ∀ i, 2848 ≤ i → i < 2880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2848_2864 checked2864_2880

private theorem checked2816_2880 : ∀ i, 2816 ≤ i → i < 2880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2816_2848 checked2848_2880

set_option maxHeartbeats 2000000 in
private theorem checked2880_2888 : ∀ i, 2880 ≤ i → i < 2888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2888_2896 : ∀ i, 2888 ≤ i → i < 2896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2888) (count := 8) rfl

private theorem checked2880_2896 : ∀ i, 2880 ≤ i → i < 2896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2880_2888 checked2888_2896

set_option maxHeartbeats 2000000 in
private theorem checked2896_2904 : ∀ i, 2896 ≤ i → i < 2904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2904_2912 : ∀ i, 2904 ≤ i → i < 2912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2904) (count := 8) rfl

private theorem checked2896_2912 : ∀ i, 2896 ≤ i → i < 2912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2896_2904 checked2904_2912

private theorem checked2880_2912 : ∀ i, 2880 ≤ i → i < 2912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2880_2896 checked2896_2912

set_option maxHeartbeats 2000000 in
private theorem checked2912_2920 : ∀ i, 2912 ≤ i → i < 2920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2920_2928 : ∀ i, 2920 ≤ i → i < 2928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2920) (count := 8) rfl

private theorem checked2912_2928 : ∀ i, 2912 ≤ i → i < 2928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2912_2920 checked2920_2928

set_option maxHeartbeats 2000000 in
private theorem checked2928_2936 : ∀ i, 2928 ≤ i → i < 2936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2936_2944 : ∀ i, 2936 ≤ i → i < 2944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2936) (count := 8) rfl

private theorem checked2928_2944 : ∀ i, 2928 ≤ i → i < 2944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2928_2936 checked2936_2944

private theorem checked2912_2944 : ∀ i, 2912 ≤ i → i < 2944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2912_2928 checked2928_2944

private theorem checked2880_2944 : ∀ i, 2880 ≤ i → i < 2944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2880_2912 checked2912_2944

private theorem checked2816_2944 : ∀ i, 2816 ≤ i → i < 2944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2816_2880 checked2880_2944

set_option maxHeartbeats 2000000 in
private theorem checked2944_2952 : ∀ i, 2944 ≤ i → i < 2952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2952_2960 : ∀ i, 2952 ≤ i → i < 2960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2952) (count := 8) rfl

private theorem checked2944_2960 : ∀ i, 2944 ≤ i → i < 2960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2944_2952 checked2952_2960

set_option maxHeartbeats 2000000 in
private theorem checked2960_2968 : ∀ i, 2960 ≤ i → i < 2968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2968_2976 : ∀ i, 2968 ≤ i → i < 2976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2968) (count := 8) rfl

private theorem checked2960_2976 : ∀ i, 2960 ≤ i → i < 2976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2960_2968 checked2968_2976

private theorem checked2944_2976 : ∀ i, 2944 ≤ i → i < 2976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2944_2960 checked2960_2976

set_option maxHeartbeats 2000000 in
private theorem checked2976_2984 : ∀ i, 2976 ≤ i → i < 2984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked2984_2992 : ∀ i, 2984 ≤ i → i < 2992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2984) (count := 8) rfl

private theorem checked2976_2992 : ∀ i, 2976 ≤ i → i < 2992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2976_2984 checked2984_2992

set_option maxHeartbeats 2000000 in
private theorem checked2992_3000 : ∀ i, 2992 ≤ i → i < 3000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 2992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3000_3008 : ∀ i, 3000 ≤ i → i < 3008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3000) (count := 8) rfl

private theorem checked2992_3008 : ∀ i, 2992 ≤ i → i < 3008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2992_3000 checked3000_3008

private theorem checked2976_3008 : ∀ i, 2976 ≤ i → i < 3008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2976_2992 checked2992_3008

private theorem checked2944_3008 : ∀ i, 2944 ≤ i → i < 3008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2944_2976 checked2976_3008

set_option maxHeartbeats 2000000 in
private theorem checked3008_3016 : ∀ i, 3008 ≤ i → i < 3016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3016_3024 : ∀ i, 3016 ≤ i → i < 3024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3016) (count := 8) rfl

private theorem checked3008_3024 : ∀ i, 3008 ≤ i → i < 3024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3008_3016 checked3016_3024

set_option maxHeartbeats 2000000 in
private theorem checked3024_3032 : ∀ i, 3024 ≤ i → i < 3032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3032_3040 : ∀ i, 3032 ≤ i → i < 3040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3032) (count := 8) rfl

private theorem checked3024_3040 : ∀ i, 3024 ≤ i → i < 3040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3024_3032 checked3032_3040

private theorem checked3008_3040 : ∀ i, 3008 ≤ i → i < 3040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3008_3024 checked3024_3040

set_option maxHeartbeats 2000000 in
private theorem checked3040_3048 : ∀ i, 3040 ≤ i → i < 3048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3048_3056 : ∀ i, 3048 ≤ i → i < 3056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3048) (count := 8) rfl

private theorem checked3040_3056 : ∀ i, 3040 ≤ i → i < 3056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3040_3048 checked3048_3056

set_option maxHeartbeats 2000000 in
private theorem checked3056_3064 : ∀ i, 3056 ≤ i → i < 3064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3064_3072 : ∀ i, 3064 ≤ i → i < 3072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3064) (count := 8) rfl

private theorem checked3056_3072 : ∀ i, 3056 ≤ i → i < 3072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3056_3064 checked3064_3072

private theorem checked3040_3072 : ∀ i, 3040 ≤ i → i < 3072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3040_3056 checked3056_3072

private theorem checked3008_3072 : ∀ i, 3008 ≤ i → i < 3072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3008_3040 checked3040_3072

private theorem checked2944_3072 : ∀ i, 2944 ≤ i → i < 3072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2944_3008 checked3008_3072

private theorem checked2816_3072 : ∀ i, 2816 ≤ i → i < 3072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked2816_2944 checked2944_3072

end Part02816

namespace Part03072

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked3072_3080 : ∀ i, 3072 ≤ i → i < 3080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3080_3088 : ∀ i, 3080 ≤ i → i < 3088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3080) (count := 8) rfl

private theorem checked3072_3088 : ∀ i, 3072 ≤ i → i < 3088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3072_3080 checked3080_3088

set_option maxHeartbeats 2000000 in
private theorem checked3088_3096 : ∀ i, 3088 ≤ i → i < 3096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3096_3104 : ∀ i, 3096 ≤ i → i < 3104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3096) (count := 8) rfl

private theorem checked3088_3104 : ∀ i, 3088 ≤ i → i < 3104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3088_3096 checked3096_3104

private theorem checked3072_3104 : ∀ i, 3072 ≤ i → i < 3104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3072_3088 checked3088_3104

set_option maxHeartbeats 2000000 in
private theorem checked3104_3112 : ∀ i, 3104 ≤ i → i < 3112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3112_3120 : ∀ i, 3112 ≤ i → i < 3120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3112) (count := 8) rfl

private theorem checked3104_3120 : ∀ i, 3104 ≤ i → i < 3120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3104_3112 checked3112_3120

set_option maxHeartbeats 2000000 in
private theorem checked3120_3128 : ∀ i, 3120 ≤ i → i < 3128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3128_3136 : ∀ i, 3128 ≤ i → i < 3136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3128) (count := 8) rfl

private theorem checked3120_3136 : ∀ i, 3120 ≤ i → i < 3136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3120_3128 checked3128_3136

private theorem checked3104_3136 : ∀ i, 3104 ≤ i → i < 3136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3104_3120 checked3120_3136

private theorem checked3072_3136 : ∀ i, 3072 ≤ i → i < 3136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3072_3104 checked3104_3136

set_option maxHeartbeats 2000000 in
private theorem checked3136_3144 : ∀ i, 3136 ≤ i → i < 3144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3144_3152 : ∀ i, 3144 ≤ i → i < 3152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3144) (count := 8) rfl

private theorem checked3136_3152 : ∀ i, 3136 ≤ i → i < 3152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3136_3144 checked3144_3152

set_option maxHeartbeats 2000000 in
private theorem checked3152_3160 : ∀ i, 3152 ≤ i → i < 3160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3160_3168 : ∀ i, 3160 ≤ i → i < 3168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3160) (count := 8) rfl

private theorem checked3152_3168 : ∀ i, 3152 ≤ i → i < 3168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3152_3160 checked3160_3168

private theorem checked3136_3168 : ∀ i, 3136 ≤ i → i < 3168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3136_3152 checked3152_3168

set_option maxHeartbeats 2000000 in
private theorem checked3168_3176 : ∀ i, 3168 ≤ i → i < 3176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3176_3184 : ∀ i, 3176 ≤ i → i < 3184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3176) (count := 8) rfl

private theorem checked3168_3184 : ∀ i, 3168 ≤ i → i < 3184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3168_3176 checked3176_3184

set_option maxHeartbeats 2000000 in
private theorem checked3184_3192 : ∀ i, 3184 ≤ i → i < 3192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3192_3200 : ∀ i, 3192 ≤ i → i < 3200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3192) (count := 8) rfl

private theorem checked3184_3200 : ∀ i, 3184 ≤ i → i < 3200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3184_3192 checked3192_3200

private theorem checked3168_3200 : ∀ i, 3168 ≤ i → i < 3200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3168_3184 checked3184_3200

private theorem checked3136_3200 : ∀ i, 3136 ≤ i → i < 3200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3136_3168 checked3168_3200

private theorem checked3072_3200 : ∀ i, 3072 ≤ i → i < 3200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3072_3136 checked3136_3200

set_option maxHeartbeats 2000000 in
private theorem checked3200_3208 : ∀ i, 3200 ≤ i → i < 3208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3208_3216 : ∀ i, 3208 ≤ i → i < 3216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3208) (count := 8) rfl

private theorem checked3200_3216 : ∀ i, 3200 ≤ i → i < 3216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3200_3208 checked3208_3216

set_option maxHeartbeats 2000000 in
private theorem checked3216_3224 : ∀ i, 3216 ≤ i → i < 3224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3224_3232 : ∀ i, 3224 ≤ i → i < 3232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3224) (count := 8) rfl

private theorem checked3216_3232 : ∀ i, 3216 ≤ i → i < 3232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3216_3224 checked3224_3232

private theorem checked3200_3232 : ∀ i, 3200 ≤ i → i < 3232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3200_3216 checked3216_3232

set_option maxHeartbeats 2000000 in
private theorem checked3232_3240 : ∀ i, 3232 ≤ i → i < 3240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3240_3248 : ∀ i, 3240 ≤ i → i < 3248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3240) (count := 8) rfl

private theorem checked3232_3248 : ∀ i, 3232 ≤ i → i < 3248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3232_3240 checked3240_3248

set_option maxHeartbeats 2000000 in
private theorem checked3248_3256 : ∀ i, 3248 ≤ i → i < 3256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3256_3264 : ∀ i, 3256 ≤ i → i < 3264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3256) (count := 8) rfl

private theorem checked3248_3264 : ∀ i, 3248 ≤ i → i < 3264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3248_3256 checked3256_3264

private theorem checked3232_3264 : ∀ i, 3232 ≤ i → i < 3264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3232_3248 checked3248_3264

private theorem checked3200_3264 : ∀ i, 3200 ≤ i → i < 3264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3200_3232 checked3232_3264

set_option maxHeartbeats 2000000 in
private theorem checked3264_3272 : ∀ i, 3264 ≤ i → i < 3272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3272_3280 : ∀ i, 3272 ≤ i → i < 3280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3272) (count := 8) rfl

private theorem checked3264_3280 : ∀ i, 3264 ≤ i → i < 3280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3264_3272 checked3272_3280

set_option maxHeartbeats 2000000 in
private theorem checked3280_3288 : ∀ i, 3280 ≤ i → i < 3288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3288_3296 : ∀ i, 3288 ≤ i → i < 3296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3288) (count := 8) rfl

private theorem checked3280_3296 : ∀ i, 3280 ≤ i → i < 3296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3280_3288 checked3288_3296

private theorem checked3264_3296 : ∀ i, 3264 ≤ i → i < 3296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3264_3280 checked3280_3296

set_option maxHeartbeats 2000000 in
private theorem checked3296_3304 : ∀ i, 3296 ≤ i → i < 3304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3304_3312 : ∀ i, 3304 ≤ i → i < 3312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3304) (count := 8) rfl

private theorem checked3296_3312 : ∀ i, 3296 ≤ i → i < 3312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3296_3304 checked3304_3312

set_option maxHeartbeats 2000000 in
private theorem checked3312_3320 : ∀ i, 3312 ≤ i → i < 3320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3320_3328 : ∀ i, 3320 ≤ i → i < 3328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3320) (count := 8) rfl

private theorem checked3312_3328 : ∀ i, 3312 ≤ i → i < 3328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3312_3320 checked3320_3328

private theorem checked3296_3328 : ∀ i, 3296 ≤ i → i < 3328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3296_3312 checked3312_3328

private theorem checked3264_3328 : ∀ i, 3264 ≤ i → i < 3328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3264_3296 checked3296_3328

private theorem checked3200_3328 : ∀ i, 3200 ≤ i → i < 3328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3200_3264 checked3264_3328

private theorem checked3072_3328 : ∀ i, 3072 ≤ i → i < 3328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3072_3200 checked3200_3328

end Part03072

namespace Part03328

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked3328_3336 : ∀ i, 3328 ≤ i → i < 3336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3336_3344 : ∀ i, 3336 ≤ i → i < 3344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3336) (count := 8) rfl

private theorem checked3328_3344 : ∀ i, 3328 ≤ i → i < 3344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3328_3336 checked3336_3344

set_option maxHeartbeats 2000000 in
private theorem checked3344_3352 : ∀ i, 3344 ≤ i → i < 3352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3352_3360 : ∀ i, 3352 ≤ i → i < 3360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3352) (count := 8) rfl

private theorem checked3344_3360 : ∀ i, 3344 ≤ i → i < 3360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3344_3352 checked3352_3360

private theorem checked3328_3360 : ∀ i, 3328 ≤ i → i < 3360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3328_3344 checked3344_3360

set_option maxHeartbeats 2000000 in
private theorem checked3360_3368 : ∀ i, 3360 ≤ i → i < 3368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3368_3376 : ∀ i, 3368 ≤ i → i < 3376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3368) (count := 8) rfl

private theorem checked3360_3376 : ∀ i, 3360 ≤ i → i < 3376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3360_3368 checked3368_3376

set_option maxHeartbeats 2000000 in
private theorem checked3376_3384 : ∀ i, 3376 ≤ i → i < 3384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3384_3392 : ∀ i, 3384 ≤ i → i < 3392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3384) (count := 8) rfl

private theorem checked3376_3392 : ∀ i, 3376 ≤ i → i < 3392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3376_3384 checked3384_3392

private theorem checked3360_3392 : ∀ i, 3360 ≤ i → i < 3392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3360_3376 checked3376_3392

private theorem checked3328_3392 : ∀ i, 3328 ≤ i → i < 3392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3328_3360 checked3360_3392

set_option maxHeartbeats 2000000 in
private theorem checked3392_3400 : ∀ i, 3392 ≤ i → i < 3400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3400_3408 : ∀ i, 3400 ≤ i → i < 3408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3400) (count := 8) rfl

private theorem checked3392_3408 : ∀ i, 3392 ≤ i → i < 3408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3392_3400 checked3400_3408

set_option maxHeartbeats 2000000 in
private theorem checked3408_3416 : ∀ i, 3408 ≤ i → i < 3416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3416_3424 : ∀ i, 3416 ≤ i → i < 3424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3416) (count := 8) rfl

private theorem checked3408_3424 : ∀ i, 3408 ≤ i → i < 3424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3408_3416 checked3416_3424

private theorem checked3392_3424 : ∀ i, 3392 ≤ i → i < 3424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3392_3408 checked3408_3424

set_option maxHeartbeats 2000000 in
private theorem checked3424_3432 : ∀ i, 3424 ≤ i → i < 3432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3432_3440 : ∀ i, 3432 ≤ i → i < 3440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3432) (count := 8) rfl

private theorem checked3424_3440 : ∀ i, 3424 ≤ i → i < 3440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3424_3432 checked3432_3440

set_option maxHeartbeats 2000000 in
private theorem checked3440_3448 : ∀ i, 3440 ≤ i → i < 3448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3448_3456 : ∀ i, 3448 ≤ i → i < 3456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3448) (count := 8) rfl

private theorem checked3440_3456 : ∀ i, 3440 ≤ i → i < 3456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3440_3448 checked3448_3456

private theorem checked3424_3456 : ∀ i, 3424 ≤ i → i < 3456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3424_3440 checked3440_3456

private theorem checked3392_3456 : ∀ i, 3392 ≤ i → i < 3456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3392_3424 checked3424_3456

private theorem checked3328_3456 : ∀ i, 3328 ≤ i → i < 3456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3328_3392 checked3392_3456

set_option maxHeartbeats 2000000 in
private theorem checked3456_3464 : ∀ i, 3456 ≤ i → i < 3464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3464_3472 : ∀ i, 3464 ≤ i → i < 3472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3464) (count := 8) rfl

private theorem checked3456_3472 : ∀ i, 3456 ≤ i → i < 3472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3456_3464 checked3464_3472

set_option maxHeartbeats 2000000 in
private theorem checked3472_3480 : ∀ i, 3472 ≤ i → i < 3480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3480_3488 : ∀ i, 3480 ≤ i → i < 3488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3480) (count := 8) rfl

private theorem checked3472_3488 : ∀ i, 3472 ≤ i → i < 3488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3472_3480 checked3480_3488

private theorem checked3456_3488 : ∀ i, 3456 ≤ i → i < 3488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3456_3472 checked3472_3488

set_option maxHeartbeats 2000000 in
private theorem checked3488_3496 : ∀ i, 3488 ≤ i → i < 3496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3496_3504 : ∀ i, 3496 ≤ i → i < 3504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3496) (count := 8) rfl

private theorem checked3488_3504 : ∀ i, 3488 ≤ i → i < 3504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3488_3496 checked3496_3504

set_option maxHeartbeats 2000000 in
private theorem checked3504_3512 : ∀ i, 3504 ≤ i → i < 3512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3512_3520 : ∀ i, 3512 ≤ i → i < 3520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3512) (count := 8) rfl

private theorem checked3504_3520 : ∀ i, 3504 ≤ i → i < 3520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3504_3512 checked3512_3520

private theorem checked3488_3520 : ∀ i, 3488 ≤ i → i < 3520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3488_3504 checked3504_3520

private theorem checked3456_3520 : ∀ i, 3456 ≤ i → i < 3520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3456_3488 checked3488_3520

set_option maxHeartbeats 2000000 in
private theorem checked3520_3528 : ∀ i, 3520 ≤ i → i < 3528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3528_3536 : ∀ i, 3528 ≤ i → i < 3536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3528) (count := 8) rfl

private theorem checked3520_3536 : ∀ i, 3520 ≤ i → i < 3536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3520_3528 checked3528_3536

set_option maxHeartbeats 2000000 in
private theorem checked3536_3544 : ∀ i, 3536 ≤ i → i < 3544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3544_3552 : ∀ i, 3544 ≤ i → i < 3552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3544) (count := 8) rfl

private theorem checked3536_3552 : ∀ i, 3536 ≤ i → i < 3552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3536_3544 checked3544_3552

private theorem checked3520_3552 : ∀ i, 3520 ≤ i → i < 3552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3520_3536 checked3536_3552

set_option maxHeartbeats 2000000 in
private theorem checked3552_3560 : ∀ i, 3552 ≤ i → i < 3560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3560_3568 : ∀ i, 3560 ≤ i → i < 3568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3560) (count := 8) rfl

private theorem checked3552_3568 : ∀ i, 3552 ≤ i → i < 3568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3552_3560 checked3560_3568

set_option maxHeartbeats 2000000 in
private theorem checked3568_3576 : ∀ i, 3568 ≤ i → i < 3576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3576_3584 : ∀ i, 3576 ≤ i → i < 3584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3576) (count := 8) rfl

private theorem checked3568_3584 : ∀ i, 3568 ≤ i → i < 3584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3568_3576 checked3576_3584

private theorem checked3552_3584 : ∀ i, 3552 ≤ i → i < 3584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3552_3568 checked3568_3584

private theorem checked3520_3584 : ∀ i, 3520 ≤ i → i < 3584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3520_3552 checked3552_3584

private theorem checked3456_3584 : ∀ i, 3456 ≤ i → i < 3584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3456_3520 checked3520_3584

private theorem checked3328_3584 : ∀ i, 3328 ≤ i → i < 3584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3328_3456 checked3456_3584

end Part03328

namespace Part03584

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked3584_3592 : ∀ i, 3584 ≤ i → i < 3592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3592_3600 : ∀ i, 3592 ≤ i → i < 3600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3592) (count := 8) rfl

private theorem checked3584_3600 : ∀ i, 3584 ≤ i → i < 3600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3584_3592 checked3592_3600

set_option maxHeartbeats 2000000 in
private theorem checked3600_3608 : ∀ i, 3600 ≤ i → i < 3608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3608_3616 : ∀ i, 3608 ≤ i → i < 3616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3608) (count := 8) rfl

private theorem checked3600_3616 : ∀ i, 3600 ≤ i → i < 3616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3600_3608 checked3608_3616

private theorem checked3584_3616 : ∀ i, 3584 ≤ i → i < 3616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3584_3600 checked3600_3616

set_option maxHeartbeats 2000000 in
private theorem checked3616_3624 : ∀ i, 3616 ≤ i → i < 3624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3624_3632 : ∀ i, 3624 ≤ i → i < 3632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3624) (count := 8) rfl

private theorem checked3616_3632 : ∀ i, 3616 ≤ i → i < 3632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3616_3624 checked3624_3632

set_option maxHeartbeats 2000000 in
private theorem checked3632_3640 : ∀ i, 3632 ≤ i → i < 3640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3640_3648 : ∀ i, 3640 ≤ i → i < 3648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3640) (count := 8) rfl

private theorem checked3632_3648 : ∀ i, 3632 ≤ i → i < 3648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3632_3640 checked3640_3648

private theorem checked3616_3648 : ∀ i, 3616 ≤ i → i < 3648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3616_3632 checked3632_3648

private theorem checked3584_3648 : ∀ i, 3584 ≤ i → i < 3648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3584_3616 checked3616_3648

set_option maxHeartbeats 2000000 in
private theorem checked3648_3656 : ∀ i, 3648 ≤ i → i < 3656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3656_3664 : ∀ i, 3656 ≤ i → i < 3664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3656) (count := 8) rfl

private theorem checked3648_3664 : ∀ i, 3648 ≤ i → i < 3664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3648_3656 checked3656_3664

set_option maxHeartbeats 2000000 in
private theorem checked3664_3672 : ∀ i, 3664 ≤ i → i < 3672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3672_3680 : ∀ i, 3672 ≤ i → i < 3680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3672) (count := 8) rfl

private theorem checked3664_3680 : ∀ i, 3664 ≤ i → i < 3680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3664_3672 checked3672_3680

private theorem checked3648_3680 : ∀ i, 3648 ≤ i → i < 3680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3648_3664 checked3664_3680

set_option maxHeartbeats 2000000 in
private theorem checked3680_3688 : ∀ i, 3680 ≤ i → i < 3688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3688_3696 : ∀ i, 3688 ≤ i → i < 3696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3688) (count := 8) rfl

private theorem checked3680_3696 : ∀ i, 3680 ≤ i → i < 3696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3680_3688 checked3688_3696

set_option maxHeartbeats 2000000 in
private theorem checked3696_3704 : ∀ i, 3696 ≤ i → i < 3704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3704_3712 : ∀ i, 3704 ≤ i → i < 3712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3704) (count := 8) rfl

private theorem checked3696_3712 : ∀ i, 3696 ≤ i → i < 3712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3696_3704 checked3704_3712

private theorem checked3680_3712 : ∀ i, 3680 ≤ i → i < 3712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3680_3696 checked3696_3712

private theorem checked3648_3712 : ∀ i, 3648 ≤ i → i < 3712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3648_3680 checked3680_3712

private theorem checked3584_3712 : ∀ i, 3584 ≤ i → i < 3712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3584_3648 checked3648_3712

set_option maxHeartbeats 2000000 in
private theorem checked3712_3720 : ∀ i, 3712 ≤ i → i < 3720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3720_3728 : ∀ i, 3720 ≤ i → i < 3728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3720) (count := 8) rfl

private theorem checked3712_3728 : ∀ i, 3712 ≤ i → i < 3728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3712_3720 checked3720_3728

set_option maxHeartbeats 2000000 in
private theorem checked3728_3736 : ∀ i, 3728 ≤ i → i < 3736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3736_3744 : ∀ i, 3736 ≤ i → i < 3744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3736) (count := 8) rfl

private theorem checked3728_3744 : ∀ i, 3728 ≤ i → i < 3744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3728_3736 checked3736_3744

private theorem checked3712_3744 : ∀ i, 3712 ≤ i → i < 3744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3712_3728 checked3728_3744

set_option maxHeartbeats 2000000 in
private theorem checked3744_3752 : ∀ i, 3744 ≤ i → i < 3752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3752_3760 : ∀ i, 3752 ≤ i → i < 3760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3752) (count := 8) rfl

private theorem checked3744_3760 : ∀ i, 3744 ≤ i → i < 3760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3744_3752 checked3752_3760

set_option maxHeartbeats 2000000 in
private theorem checked3760_3768 : ∀ i, 3760 ≤ i → i < 3768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3768_3776 : ∀ i, 3768 ≤ i → i < 3776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3768) (count := 8) rfl

private theorem checked3760_3776 : ∀ i, 3760 ≤ i → i < 3776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3760_3768 checked3768_3776

private theorem checked3744_3776 : ∀ i, 3744 ≤ i → i < 3776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3744_3760 checked3760_3776

private theorem checked3712_3776 : ∀ i, 3712 ≤ i → i < 3776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3712_3744 checked3744_3776

set_option maxHeartbeats 2000000 in
private theorem checked3776_3784 : ∀ i, 3776 ≤ i → i < 3784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3784_3792 : ∀ i, 3784 ≤ i → i < 3792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3784) (count := 8) rfl

private theorem checked3776_3792 : ∀ i, 3776 ≤ i → i < 3792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3776_3784 checked3784_3792

set_option maxHeartbeats 2000000 in
private theorem checked3792_3800 : ∀ i, 3792 ≤ i → i < 3800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3800_3808 : ∀ i, 3800 ≤ i → i < 3808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3800) (count := 8) rfl

private theorem checked3792_3808 : ∀ i, 3792 ≤ i → i < 3808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3792_3800 checked3800_3808

private theorem checked3776_3808 : ∀ i, 3776 ≤ i → i < 3808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3776_3792 checked3792_3808

set_option maxHeartbeats 2000000 in
private theorem checked3808_3816 : ∀ i, 3808 ≤ i → i < 3816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3816_3824 : ∀ i, 3816 ≤ i → i < 3824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3816) (count := 8) rfl

private theorem checked3808_3824 : ∀ i, 3808 ≤ i → i < 3824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3808_3816 checked3816_3824

set_option maxHeartbeats 2000000 in
private theorem checked3824_3832 : ∀ i, 3824 ≤ i → i < 3832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3832_3840 : ∀ i, 3832 ≤ i → i < 3840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3832) (count := 8) rfl

private theorem checked3824_3840 : ∀ i, 3824 ≤ i → i < 3840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3824_3832 checked3832_3840

private theorem checked3808_3840 : ∀ i, 3808 ≤ i → i < 3840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3808_3824 checked3824_3840

private theorem checked3776_3840 : ∀ i, 3776 ≤ i → i < 3840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3776_3808 checked3808_3840

private theorem checked3712_3840 : ∀ i, 3712 ≤ i → i < 3840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3712_3776 checked3776_3840

private theorem checked3584_3840 : ∀ i, 3584 ≤ i → i < 3840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3584_3712 checked3712_3840

end Part03584

namespace Part03840

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked3840_3848 : ∀ i, 3840 ≤ i → i < 3848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3848_3856 : ∀ i, 3848 ≤ i → i < 3856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3848) (count := 8) rfl

private theorem checked3840_3856 : ∀ i, 3840 ≤ i → i < 3856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3840_3848 checked3848_3856

set_option maxHeartbeats 2000000 in
private theorem checked3856_3864 : ∀ i, 3856 ≤ i → i < 3864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3864_3872 : ∀ i, 3864 ≤ i → i < 3872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3864) (count := 8) rfl

private theorem checked3856_3872 : ∀ i, 3856 ≤ i → i < 3872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3856_3864 checked3864_3872

private theorem checked3840_3872 : ∀ i, 3840 ≤ i → i < 3872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3840_3856 checked3856_3872

set_option maxHeartbeats 2000000 in
private theorem checked3872_3880 : ∀ i, 3872 ≤ i → i < 3880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3880_3888 : ∀ i, 3880 ≤ i → i < 3888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3880) (count := 8) rfl

private theorem checked3872_3888 : ∀ i, 3872 ≤ i → i < 3888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3872_3880 checked3880_3888

set_option maxHeartbeats 2000000 in
private theorem checked3888_3896 : ∀ i, 3888 ≤ i → i < 3896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3896_3904 : ∀ i, 3896 ≤ i → i < 3904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3896) (count := 8) rfl

private theorem checked3888_3904 : ∀ i, 3888 ≤ i → i < 3904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3888_3896 checked3896_3904

private theorem checked3872_3904 : ∀ i, 3872 ≤ i → i < 3904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3872_3888 checked3888_3904

private theorem checked3840_3904 : ∀ i, 3840 ≤ i → i < 3904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3840_3872 checked3872_3904

set_option maxHeartbeats 2000000 in
private theorem checked3904_3912 : ∀ i, 3904 ≤ i → i < 3912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3912_3920 : ∀ i, 3912 ≤ i → i < 3920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3912) (count := 8) rfl

private theorem checked3904_3920 : ∀ i, 3904 ≤ i → i < 3920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3904_3912 checked3912_3920

set_option maxHeartbeats 2000000 in
private theorem checked3920_3928 : ∀ i, 3920 ≤ i → i < 3928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3928_3936 : ∀ i, 3928 ≤ i → i < 3936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3928) (count := 8) rfl

private theorem checked3920_3936 : ∀ i, 3920 ≤ i → i < 3936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3920_3928 checked3928_3936

private theorem checked3904_3936 : ∀ i, 3904 ≤ i → i < 3936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3904_3920 checked3920_3936

set_option maxHeartbeats 2000000 in
private theorem checked3936_3944 : ∀ i, 3936 ≤ i → i < 3944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3944_3952 : ∀ i, 3944 ≤ i → i < 3952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3944) (count := 8) rfl

private theorem checked3936_3952 : ∀ i, 3936 ≤ i → i < 3952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3936_3944 checked3944_3952

set_option maxHeartbeats 2000000 in
private theorem checked3952_3960 : ∀ i, 3952 ≤ i → i < 3960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3960_3968 : ∀ i, 3960 ≤ i → i < 3968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3960) (count := 8) rfl

private theorem checked3952_3968 : ∀ i, 3952 ≤ i → i < 3968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3952_3960 checked3960_3968

private theorem checked3936_3968 : ∀ i, 3936 ≤ i → i < 3968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3936_3952 checked3952_3968

private theorem checked3904_3968 : ∀ i, 3904 ≤ i → i < 3968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3904_3936 checked3936_3968

private theorem checked3840_3968 : ∀ i, 3840 ≤ i → i < 3968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3840_3904 checked3904_3968

set_option maxHeartbeats 2000000 in
private theorem checked3968_3976 : ∀ i, 3968 ≤ i → i < 3976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3976_3984 : ∀ i, 3976 ≤ i → i < 3984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3976) (count := 8) rfl

private theorem checked3968_3984 : ∀ i, 3968 ≤ i → i < 3984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3968_3976 checked3976_3984

set_option maxHeartbeats 2000000 in
private theorem checked3984_3992 : ∀ i, 3984 ≤ i → i < 3992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked3992_4000 : ∀ i, 3992 ≤ i → i < 4000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 3992) (count := 8) rfl

private theorem checked3984_4000 : ∀ i, 3984 ≤ i → i < 4000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3984_3992 checked3992_4000

private theorem checked3968_4000 : ∀ i, 3968 ≤ i → i < 4000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3968_3984 checked3984_4000

set_option maxHeartbeats 2000000 in
private theorem checked4000_4008 : ∀ i, 4000 ≤ i → i < 4008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4008_4016 : ∀ i, 4008 ≤ i → i < 4016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4008) (count := 8) rfl

private theorem checked4000_4016 : ∀ i, 4000 ≤ i → i < 4016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4000_4008 checked4008_4016

set_option maxHeartbeats 2000000 in
private theorem checked4016_4024 : ∀ i, 4016 ≤ i → i < 4024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4024_4032 : ∀ i, 4024 ≤ i → i < 4032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4024) (count := 8) rfl

private theorem checked4016_4032 : ∀ i, 4016 ≤ i → i < 4032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4016_4024 checked4024_4032

private theorem checked4000_4032 : ∀ i, 4000 ≤ i → i < 4032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4000_4016 checked4016_4032

private theorem checked3968_4032 : ∀ i, 3968 ≤ i → i < 4032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3968_4000 checked4000_4032

set_option maxHeartbeats 2000000 in
private theorem checked4032_4040 : ∀ i, 4032 ≤ i → i < 4040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4040_4048 : ∀ i, 4040 ≤ i → i < 4048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4040) (count := 8) rfl

private theorem checked4032_4048 : ∀ i, 4032 ≤ i → i < 4048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4032_4040 checked4040_4048

set_option maxHeartbeats 2000000 in
private theorem checked4048_4056 : ∀ i, 4048 ≤ i → i < 4056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4056_4064 : ∀ i, 4056 ≤ i → i < 4064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4056) (count := 8) rfl

private theorem checked4048_4064 : ∀ i, 4048 ≤ i → i < 4064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4048_4056 checked4056_4064

private theorem checked4032_4064 : ∀ i, 4032 ≤ i → i < 4064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4032_4048 checked4048_4064

set_option maxHeartbeats 2000000 in
private theorem checked4064_4072 : ∀ i, 4064 ≤ i → i < 4072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4072_4080 : ∀ i, 4072 ≤ i → i < 4080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4072) (count := 8) rfl

private theorem checked4064_4080 : ∀ i, 4064 ≤ i → i < 4080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4064_4072 checked4072_4080

set_option maxHeartbeats 2000000 in
private theorem checked4080_4088 : ∀ i, 4080 ≤ i → i < 4088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked4088_4096 : ∀ i, 4088 ≤ i → i < 4096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 4088) (count := 8) rfl

private theorem checked4080_4096 : ∀ i, 4080 ≤ i → i < 4096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4080_4088 checked4088_4096

private theorem checked4064_4096 : ∀ i, 4064 ≤ i → i < 4096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4064_4080 checked4080_4096

private theorem checked4032_4096 : ∀ i, 4032 ≤ i → i < 4096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked4032_4064 checked4064_4096

private theorem checked3968_4096 : ∀ i, 3968 ≤ i → i < 4096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3968_4032 checked4032_4096

private theorem checked3840_4096 : ∀ i, 3840 ≤ i → i < 4096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked3840_3968 checked3968_4096

end Part03840

theorem checked (i : Nat) (lo : 2048 ≤ i) (hi : i < 4096) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split (replay_split Part02048.checked2048_2304
  Part02304.checked2304_2560)
  (replay_split Part02560.checked2560_2816
  Part02816.checked2816_3072))
  (replay_split (replay_split Part03072.checked3072_3328
  Part03328.checked3328_3584)
  (replay_split Part03584.checked3584_3840
  Part03840.checked3840_4096))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From02048
