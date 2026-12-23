/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns92048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92048

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked2048_2056 : ∀ i, 2048 ≤ i → i < 2056 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2048) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2056_2064 : ∀ i, 2056 ≤ i → i < 2064 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2056) (count := 8) rfl

private theorem checked2048_2064 : ∀ i, 2048 ≤ i → i < 2064 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2048_2056 checked2056_2064

set_option maxHeartbeats 1000000 in
private theorem checked2064_2072 : ∀ i, 2064 ≤ i → i < 2072 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2064) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2072_2080 : ∀ i, 2072 ≤ i → i < 2080 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2072) (count := 8) rfl

private theorem checked2064_2080 : ∀ i, 2064 ≤ i → i < 2080 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2064_2072 checked2072_2080

private theorem checked2048_2080 : ∀ i, 2048 ≤ i → i < 2080 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2048_2064 checked2064_2080

set_option maxHeartbeats 1000000 in
private theorem checked2080_2088 : ∀ i, 2080 ≤ i → i < 2088 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2080) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2088_2096 : ∀ i, 2088 ≤ i → i < 2096 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2088) (count := 8) rfl

private theorem checked2080_2096 : ∀ i, 2080 ≤ i → i < 2096 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2080_2088 checked2088_2096

set_option maxHeartbeats 1000000 in
private theorem checked2096_2104 : ∀ i, 2096 ≤ i → i < 2104 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2096) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2104_2112 : ∀ i, 2104 ≤ i → i < 2112 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2104) (count := 8) rfl

private theorem checked2096_2112 : ∀ i, 2096 ≤ i → i < 2112 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2096_2104 checked2104_2112

private theorem checked2080_2112 : ∀ i, 2080 ≤ i → i < 2112 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2080_2096 checked2096_2112

private theorem checked2048_2112 : ∀ i, 2048 ≤ i → i < 2112 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2048_2080 checked2080_2112

set_option maxHeartbeats 1000000 in
private theorem checked2112_2120 : ∀ i, 2112 ≤ i → i < 2120 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2112) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2120_2128 : ∀ i, 2120 ≤ i → i < 2128 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2120) (count := 8) rfl

private theorem checked2112_2128 : ∀ i, 2112 ≤ i → i < 2128 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2112_2120 checked2120_2128

set_option maxHeartbeats 1000000 in
private theorem checked2128_2136 : ∀ i, 2128 ≤ i → i < 2136 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2128) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2136_2144 : ∀ i, 2136 ≤ i → i < 2144 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2136) (count := 8) rfl

private theorem checked2128_2144 : ∀ i, 2128 ≤ i → i < 2144 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2128_2136 checked2136_2144

private theorem checked2112_2144 : ∀ i, 2112 ≤ i → i < 2144 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2112_2128 checked2128_2144

set_option maxHeartbeats 1000000 in
private theorem checked2144_2152 : ∀ i, 2144 ≤ i → i < 2152 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2144) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2152_2160 : ∀ i, 2152 ≤ i → i < 2160 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2152) (count := 8) rfl

private theorem checked2144_2160 : ∀ i, 2144 ≤ i → i < 2160 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2144_2152 checked2152_2160

set_option maxHeartbeats 1000000 in
private theorem checked2160_2168 : ∀ i, 2160 ≤ i → i < 2168 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2160) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2168_2176 : ∀ i, 2168 ≤ i → i < 2176 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2168) (count := 8) rfl

private theorem checked2160_2176 : ∀ i, 2160 ≤ i → i < 2176 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2160_2168 checked2168_2176

private theorem checked2144_2176 : ∀ i, 2144 ≤ i → i < 2176 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2144_2160 checked2160_2176

private theorem checked2112_2176 : ∀ i, 2112 ≤ i → i < 2176 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2112_2144 checked2144_2176

private theorem checked2048_2176 : ∀ i, 2048 ≤ i → i < 2176 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2048_2112 checked2112_2176

set_option maxHeartbeats 1000000 in
private theorem checked2176_2184 : ∀ i, 2176 ≤ i → i < 2184 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2176) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2184_2192 : ∀ i, 2184 ≤ i → i < 2192 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2184) (count := 8) rfl

private theorem checked2176_2192 : ∀ i, 2176 ≤ i → i < 2192 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2176_2184 checked2184_2192

set_option maxHeartbeats 1000000 in
private theorem checked2192_2200 : ∀ i, 2192 ≤ i → i < 2200 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2192) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2200_2208 : ∀ i, 2200 ≤ i → i < 2208 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2200) (count := 8) rfl

private theorem checked2192_2208 : ∀ i, 2192 ≤ i → i < 2208 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2192_2200 checked2200_2208

private theorem checked2176_2208 : ∀ i, 2176 ≤ i → i < 2208 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2176_2192 checked2192_2208

set_option maxHeartbeats 1000000 in
private theorem checked2208_2216 : ∀ i, 2208 ≤ i → i < 2216 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2208) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2216_2224 : ∀ i, 2216 ≤ i → i < 2224 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2216) (count := 8) rfl

private theorem checked2208_2224 : ∀ i, 2208 ≤ i → i < 2224 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2208_2216 checked2216_2224

set_option maxHeartbeats 1000000 in
private theorem checked2224_2232 : ∀ i, 2224 ≤ i → i < 2232 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2224) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2232_2240 : ∀ i, 2232 ≤ i → i < 2240 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2232) (count := 8) rfl

private theorem checked2224_2240 : ∀ i, 2224 ≤ i → i < 2240 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2224_2232 checked2232_2240

private theorem checked2208_2240 : ∀ i, 2208 ≤ i → i < 2240 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2208_2224 checked2224_2240

private theorem checked2176_2240 : ∀ i, 2176 ≤ i → i < 2240 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2176_2208 checked2208_2240

set_option maxHeartbeats 1000000 in
private theorem checked2240_2248 : ∀ i, 2240 ≤ i → i < 2248 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2240) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2248_2256 : ∀ i, 2248 ≤ i → i < 2256 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2248) (count := 8) rfl

private theorem checked2240_2256 : ∀ i, 2240 ≤ i → i < 2256 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2240_2248 checked2248_2256

set_option maxHeartbeats 1000000 in
private theorem checked2256_2264 : ∀ i, 2256 ≤ i → i < 2264 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2256) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2264_2272 : ∀ i, 2264 ≤ i → i < 2272 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2264) (count := 8) rfl

private theorem checked2256_2272 : ∀ i, 2256 ≤ i → i < 2272 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2256_2264 checked2264_2272

private theorem checked2240_2272 : ∀ i, 2240 ≤ i → i < 2272 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2240_2256 checked2256_2272

set_option maxHeartbeats 1000000 in
private theorem checked2272_2280 : ∀ i, 2272 ≤ i → i < 2280 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2272) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2280_2288 : ∀ i, 2280 ≤ i → i < 2288 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2280) (count := 8) rfl

private theorem checked2272_2288 : ∀ i, 2272 ≤ i → i < 2288 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2272_2280 checked2280_2288

set_option maxHeartbeats 1000000 in
private theorem checked2288_2296 : ∀ i, 2288 ≤ i → i < 2296 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2288) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2296_2304 : ∀ i, 2296 ≤ i → i < 2304 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2296) (count := 8) rfl

private theorem checked2288_2304 : ∀ i, 2288 ≤ i → i < 2304 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2288_2296 checked2296_2304

private theorem checked2272_2304 : ∀ i, 2272 ≤ i → i < 2304 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2272_2288 checked2288_2304

private theorem checked2240_2304 : ∀ i, 2240 ≤ i → i < 2304 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2240_2272 checked2272_2304

private theorem checked2176_2304 : ∀ i, 2176 ≤ i → i < 2304 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2176_2240 checked2240_2304

theorem checked2048_2304 : ∀ i, 2048 ≤ i → i < 2304 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2048_2176 checked2176_2304

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92048
