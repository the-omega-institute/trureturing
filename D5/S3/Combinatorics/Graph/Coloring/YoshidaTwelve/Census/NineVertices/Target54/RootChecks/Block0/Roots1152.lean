/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1152
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1152.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1152

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2404), (1, leaf 2405), (3, leaf 2406), (7, leaf 2102), (15, leaf 2103)],
  branch [(0, leaf 2407), (1, leaf 2408), (3, leaf 2409), (7, leaf 2410), (15, leaf 2108)],
  branch [(0, leaf 2411), (1, leaf 2097)],
  branch [(0, leaf 2404), (1, leaf 2405), (3, leaf 2406), (7, leaf 2102), (15, leaf 2103)],
  branch [(0, leaf 2386), (1, leaf 2387), (3, leaf 2388), (7, leaf 2389), (15, leaf 2390)],
  branch [(0, leaf 2391), (1, leaf 2080)],
  branch [(0, leaf 2412), (1, leaf 2127)],
  branch [(0, leaf 2392), (1, leaf 2118)],
  branch [(0, leaf 2413), (1, leaf 2414), (3, leaf 2415), (7, leaf 2132), (15, leaf 2093)],
  branch [(0, leaf 2397), (1, leaf 2095)],
  branch [(0, leaf 2392), (1, leaf 2118)],
  branch [(0, leaf 2393), (1, leaf 2394), (3, leaf 2395), (7, leaf 2396), (15, leaf 2093)],
  branch [(0, leaf 2397), (1, leaf 2095)],
  branch [(0, leaf 2398), (1, leaf 2097)],
  branch [(0, leaf 2399), (1, leaf 2400), (3, leaf 2401), (7, leaf 2402), (15, leaf 2093)],
  branch [(0, leaf 2397), (1, leaf 2095)],
  branch [(0, leaf 2403), (1, leaf 2080)],
  branch [(0, leaf 2404), (1, leaf 2405), (3, leaf 2406), (7, leaf 2102), (15, leaf 2103)],
  branch [(0, leaf 2416), (1, leaf 2134)],
  branch [(0, leaf 2412), (1, leaf 2127)],
  branch [(0, leaf 2392), (1, leaf 2118)],
  branch [(0, leaf 2417), (1, leaf 2136), (2, leaf 2137), (3, leaf 2138), (7, leaf 2139), (15, leaf 2093)],
  branch [(0, leaf 2397), (1, leaf 2095)],
  branch [(0, leaf 2418), (128, leaf 2141), (129, leaf 2142), (131, leaf 2419)],
  branch [(0, leaf 2420), (1, leaf 2421)],
  branch [(0, leaf 2422), (1, leaf 2423)],
  branch [(0, leaf 2424), (1, leaf 2425)],
  branch [(0, leaf 2426), (1, leaf 2427)],
  branch [(0, leaf 2428), (1, leaf 2429)],
  branch [(0, leaf 2430), (1, leaf 2425)],
  branch [(0, leaf 2431), (1, leaf 2427)],
  branch [(0, leaf 2432), (1, leaf 2433)],
  branch [(0, leaf 2422), (1, leaf 2423)],
  branch [(0, leaf 2424), (1, leaf 2425)],
  branch [(0, leaf 2420), (1, leaf 2421)],
  branch [(0, leaf 2422), (1, leaf 2423)],
  branch [(0, leaf 2424), (1, leaf 2425)],
  branch [(0, leaf 2426), (1, leaf 2427)],
  branch [(0, leaf 2428), (1, leaf 2429)],
  branch [(0, leaf 2430), (1, leaf 2425)],
  branch [(0, leaf 2431), (1, leaf 2427)],
  branch [(0, leaf 2331), (1, leaf 2434)],
  branch [(0, leaf 2432), (1, leaf 2433)],
  branch [(0, leaf 2422), (1, leaf 2423)],
  branch [(0, leaf 2424), (1, leaf 2425)],
  branch [(0, leaf 2435), (128, leaf 2436), (129, leaf 2437), (131, leaf 2336)],
  branch [(0, leaf 2438), (1, leaf 2439), (3, leaf 2440), (7, leaf 2441), (15, leaf 2262)],
  branch [(0, leaf 2442), (1, leaf 2249)],
  branch [(0, leaf 2443), (1, leaf 2444), (3, leaf 2445), (7, leaf 2446), (15, leaf 2262)],
  branch [(0, leaf 2442), (1, leaf 2249)],
  branch [(0, leaf 2447), (1, leaf 2448), (3, leaf 2449), (7, leaf 2450), (15, leaf 2271)],
  branch [(0, leaf 2451), (1, leaf 2452), (3, leaf 2453), (7, leaf 2454), (15, leaf 2276)],
  branch [(0, leaf 2455), (1, leaf 2265)],
  branch [(0, leaf 2456), (1, leaf 2292)],
  branch [(0, leaf 2457), (1, leaf 2257)],
  branch [(0, leaf 2458), (1, leaf 2294), (3, leaf 2459), (7, leaf 2460), (15, leaf 2262)],
  branch [(0, leaf 2442), (1, leaf 2249)],
  branch [(0, leaf 2461), (1, leaf 2265)],
  branch [(0, leaf 2438), (1, leaf 2439), (3, leaf 2440), (7, leaf 2441), (15, leaf 2262)],
  branch [(0, leaf 2442), (1, leaf 2249)],
  branch [(0, leaf 2443), (1, leaf 2444), (3, leaf 2445), (7, leaf 2446), (15, leaf 2262)],
  branch [(0, leaf 2442), (1, leaf 2249)],
  branch [(0, leaf 2447), (1, leaf 2448), (3, leaf 2449), (7, leaf 2450), (15, leaf 2271)],
  branch [(0, leaf 2451), (1, leaf 2452), (3, leaf 2453), (7, leaf 2454), (15, leaf 2276)],
  branch [(0, leaf 2455), (1, leaf 2265)],
  branch [(0, leaf 2462), (1, leaf 2463)],
  branch [(0, leaf 2456), (1, leaf 2292)],
  branch [(0, leaf 2457), (1, leaf 2257)],
  branch [(0, leaf 2464), (1, leaf 2299), (2, leaf 2300), (3, leaf 2301), (7, leaf 2465), (15, leaf 2262)],
  branch [(0, leaf 2442), (1, leaf 2249)],
  branch [(0, leaf 2461), (1, leaf 2265)],
  branch [(0, leaf 2466), (128, leaf 2304), (129, leaf 2305), (131, leaf 2419)],
  branch [(0, leaf 2467), (1, leaf 2317)],
  branch [(0, leaf 2468), (1, leaf 2319)],
  branch [(0, leaf 2467), (1, leaf 2317)],
  branch [(0, leaf 2469), (1, leaf 2309)],
  branch [(0, leaf 2470), (1, leaf 2323)],
  branch [(0, leaf 2471), (1, leaf 2329)],
  branch [(0, leaf 2472), (1, leaf 2315)],
  branch [(0, leaf 2467), (1, leaf 2317)],
  branch [(0, leaf 2467), (1, leaf 2317)],
  branch [(0, leaf 2468), (1, leaf 2319)],
  branch [(0, leaf 2467), (1, leaf 2317)],
  branch [(0, leaf 2469), (1, leaf 2309)],
  branch [(0, leaf 2470), (1, leaf 2323)],
  branch [(0, leaf 2473), (1, leaf 2332)],
  branch [(0, leaf 2471), (1, leaf 2329)],
  branch [(0, leaf 2472), (1, leaf 2315)],
  branch [(0, leaf 2467), (1, leaf 2317)],
  branch [(0, leaf 2474), (128, leaf 2334), (129, leaf 2335), (131, leaf 2336)],
  branch [(0, leaf 2475), (1, leaf 2343), (3, leaf 2344), (7, leaf 2345), (15, leaf 2346)],
  branch [(0, leaf 2367), (1, leaf 2368)],
  branch [(0, leaf 2369), (1, leaf 2370), (3, leaf 2371), (7, leaf 2476), (15, leaf 2341)],
  branch [(0, leaf 2475), (1, leaf 2343), (3, leaf 2344), (7, leaf 2345), (15, leaf 2346)],
  branch [(0, leaf 2233), (1, leaf 2234)],
  branch [(0, leaf 2367), (1, leaf 2368)],
  branch [(0, leaf 2373), (1, leaf 2374), (2, leaf 2375), (3, leaf 2376), (7, leaf 2377), (15, leaf 2341)],
  branch [(0, leaf 2378), (128, branch [(0, leaf 1152), (1, leaf 1153)]), (129, leaf 2379), (130, leaf 2477), (131, leaf 2380), (132, leaf 2381), (135, leaf 2478), (136, leaf 2382), (144, leaf 2383), (160, leaf 2384), (192, leaf 2385)],
  branch [(0, leaf 2479), (1, leaf 2480)],
  branch [(0, leaf 2481), (1, leaf 2482)],
  branch [(0, leaf 2483), (1, leaf 2484)],
  branch [(0, leaf 2485), (1, leaf 2486)],
  branch [(0, leaf 2473), (1, leaf 2434)],
  branch [(0, leaf 2479), (1, leaf 2480)],
  branch [(0, leaf 2481), (1, leaf 2482)],
  branch [(0, leaf 2483), (1, leaf 2484)],
  branch [(0, leaf 2485), (1, leaf 2486)],
  branch [(0, leaf 2487), (128, leaf 2488), (129, leaf 2489), (131, leaf 2336)],
  branch [(0, leaf 2458), (1, leaf 2294), (3, leaf 2459), (7, leaf 2490), (15, leaf 2262)],
  branch [(0, leaf 2442), (1, leaf 2249)],
  branch [(0, leaf 2491), (1, leaf 2463)],
  branch [(0, leaf 2492), (1, leaf 2299), (3, leaf 2301), (7, leaf 2493), (23, leaf 2494), (55, leaf 2495), (64, leaf 2496), (119, leaf 2497), (247, branch [(0, leaf 1154), (1, leaf 1155)]), (255, leaf 2262)],
  branch [(0, leaf 2442), (1, leaf 2249)],
  branch [(0, leaf 2466), (128, leaf 2304), (129, leaf 2305), (131, leaf 2498)],
  branch [(0, leaf 2473), (1, leaf 2434)],
  branch [(0, leaf 2499), (1, leaf 2500), (64, leaf 2501), (128, leaf 2502), (192, leaf 2503), (193, leaf 2504), (195, leaf 2505)],
  branch [(0, leaf 2506), (1, leaf 2507), (3, leaf 2508), (7, leaf 2509), (15, leaf 2510)],
  branch [(0, leaf 2511), (1, leaf 2512), (3, leaf 2513), (7, leaf 2514), (15, leaf 2515)],
  branch [(0, leaf 2516), (1, leaf 2517)],
  branch [(0, leaf 2518), (1, leaf 2519)],
  branch [(0, leaf 2520), (1, leaf 2521), (3, leaf 2522), (7, leaf 2523), (15, leaf 2524)],
  branch [(0, leaf 2525), (1, leaf 2526), (3, leaf 2527), (7, leaf 2528), (15, leaf 2529)],
  branch [(0, leaf 2530), (1, leaf 2531), (3, leaf 2532), (7, leaf 2533), (15, leaf 2534)],
  branch [(0, leaf 2535), (1, leaf 2536)],
  branch [(0, leaf 2520), (1, leaf 2521), (3, leaf 2522), (7, leaf 2523), (15, leaf 2524)],
  branch [(0, leaf 2525), (1, leaf 2526), (3, leaf 2527), (7, leaf 2528), (15, leaf 2529)],
  branch [(0, leaf 2530), (1, leaf 2531), (3, leaf 2532), (7, leaf 2533), (15, leaf 2534)],
  branch [(0, leaf 2520), (1, leaf 2521), (3, leaf 2522), (7, leaf 2523), (15, leaf 2524)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1152) (leaf 0))

private theorem checked1152_1156 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1156) :
    checkRoot i = true :=
  checkBlock_sound (start := 1152) (count := 4) rfl i hl hh
private theorem checked1156_1160 (i : Nat) (hl : 1156 ≤ i) (hh : i < 1160) :
    checkRoot i = true :=
  checkBlock_sound (start := 1156) (count := 4) rfl i hl hh
private theorem checked1152_1160 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1160) :
    checkRoot i = true :=
  replay_split checked1152_1156 checked1156_1160 i hl hh
private theorem checked1160_1164 (i : Nat) (hl : 1160 ≤ i) (hh : i < 1164) :
    checkRoot i = true :=
  checkBlock_sound (start := 1160) (count := 4) rfl i hl hh
private theorem checked1164_1168 (i : Nat) (hl : 1164 ≤ i) (hh : i < 1168) :
    checkRoot i = true :=
  checkBlock_sound (start := 1164) (count := 4) rfl i hl hh
private theorem checked1160_1168 (i : Nat) (hl : 1160 ≤ i) (hh : i < 1168) :
    checkRoot i = true :=
  replay_split checked1160_1164 checked1164_1168 i hl hh
private theorem checked1152_1168 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1168) :
    checkRoot i = true :=
  replay_split checked1152_1160 checked1160_1168 i hl hh
private theorem checked1168_1172 (i : Nat) (hl : 1168 ≤ i) (hh : i < 1172) :
    checkRoot i = true :=
  checkBlock_sound (start := 1168) (count := 4) rfl i hl hh
private theorem checked1172_1176 (i : Nat) (hl : 1172 ≤ i) (hh : i < 1176) :
    checkRoot i = true :=
  checkBlock_sound (start := 1172) (count := 4) rfl i hl hh
private theorem checked1168_1176 (i : Nat) (hl : 1168 ≤ i) (hh : i < 1176) :
    checkRoot i = true :=
  replay_split checked1168_1172 checked1172_1176 i hl hh
private theorem checked1176_1180 (i : Nat) (hl : 1176 ≤ i) (hh : i < 1180) :
    checkRoot i = true :=
  checkBlock_sound (start := 1176) (count := 4) rfl i hl hh
private theorem checked1180_1184 (i : Nat) (hl : 1180 ≤ i) (hh : i < 1184) :
    checkRoot i = true :=
  checkBlock_sound (start := 1180) (count := 4) rfl i hl hh
private theorem checked1176_1184 (i : Nat) (hl : 1176 ≤ i) (hh : i < 1184) :
    checkRoot i = true :=
  replay_split checked1176_1180 checked1180_1184 i hl hh
private theorem checked1168_1184 (i : Nat) (hl : 1168 ≤ i) (hh : i < 1184) :
    checkRoot i = true :=
  replay_split checked1168_1176 checked1176_1184 i hl hh
private theorem checked1152_1184 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1184) :
    checkRoot i = true :=
  replay_split checked1152_1168 checked1168_1184 i hl hh
private theorem checked1184_1188 (i : Nat) (hl : 1184 ≤ i) (hh : i < 1188) :
    checkRoot i = true :=
  checkBlock_sound (start := 1184) (count := 4) rfl i hl hh
private theorem checked1188_1192 (i : Nat) (hl : 1188 ≤ i) (hh : i < 1192) :
    checkRoot i = true :=
  checkBlock_sound (start := 1188) (count := 4) rfl i hl hh
private theorem checked1184_1192 (i : Nat) (hl : 1184 ≤ i) (hh : i < 1192) :
    checkRoot i = true :=
  replay_split checked1184_1188 checked1188_1192 i hl hh
private theorem checked1192_1196 (i : Nat) (hl : 1192 ≤ i) (hh : i < 1196) :
    checkRoot i = true :=
  checkBlock_sound (start := 1192) (count := 4) rfl i hl hh
private theorem checked1196_1200 (i : Nat) (hl : 1196 ≤ i) (hh : i < 1200) :
    checkRoot i = true :=
  checkBlock_sound (start := 1196) (count := 4) rfl i hl hh
private theorem checked1192_1200 (i : Nat) (hl : 1192 ≤ i) (hh : i < 1200) :
    checkRoot i = true :=
  replay_split checked1192_1196 checked1196_1200 i hl hh
private theorem checked1184_1200 (i : Nat) (hl : 1184 ≤ i) (hh : i < 1200) :
    checkRoot i = true :=
  replay_split checked1184_1192 checked1192_1200 i hl hh
private theorem checked1200_1204 (i : Nat) (hl : 1200 ≤ i) (hh : i < 1204) :
    checkRoot i = true :=
  checkBlock_sound (start := 1200) (count := 4) rfl i hl hh
private theorem checked1204_1208 (i : Nat) (hl : 1204 ≤ i) (hh : i < 1208) :
    checkRoot i = true :=
  checkBlock_sound (start := 1204) (count := 4) rfl i hl hh
private theorem checked1200_1208 (i : Nat) (hl : 1200 ≤ i) (hh : i < 1208) :
    checkRoot i = true :=
  replay_split checked1200_1204 checked1204_1208 i hl hh
private theorem checked1208_1212 (i : Nat) (hl : 1208 ≤ i) (hh : i < 1212) :
    checkRoot i = true :=
  checkBlock_sound (start := 1208) (count := 4) rfl i hl hh
private theorem checked1212_1216 (i : Nat) (hl : 1212 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  checkBlock_sound (start := 1212) (count := 4) rfl i hl hh
private theorem checked1208_1216 (i : Nat) (hl : 1208 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  replay_split checked1208_1212 checked1212_1216 i hl hh
private theorem checked1200_1216 (i : Nat) (hl : 1200 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  replay_split checked1200_1208 checked1208_1216 i hl hh
private theorem checked1184_1216 (i : Nat) (hl : 1184 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  replay_split checked1184_1200 checked1200_1216 i hl hh
private theorem checked1152_1216 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  replay_split checked1152_1184 checked1184_1216 i hl hh
private theorem checked1216_1220 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1220) :
    checkRoot i = true :=
  checkBlock_sound (start := 1216) (count := 4) rfl i hl hh
private theorem checked1220_1224 (i : Nat) (hl : 1220 ≤ i) (hh : i < 1224) :
    checkRoot i = true :=
  checkBlock_sound (start := 1220) (count := 4) rfl i hl hh
private theorem checked1216_1224 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1224) :
    checkRoot i = true :=
  replay_split checked1216_1220 checked1220_1224 i hl hh
private theorem checked1224_1228 (i : Nat) (hl : 1224 ≤ i) (hh : i < 1228) :
    checkRoot i = true :=
  checkBlock_sound (start := 1224) (count := 4) rfl i hl hh
private theorem checked1228_1232 (i : Nat) (hl : 1228 ≤ i) (hh : i < 1232) :
    checkRoot i = true :=
  checkBlock_sound (start := 1228) (count := 4) rfl i hl hh
private theorem checked1224_1232 (i : Nat) (hl : 1224 ≤ i) (hh : i < 1232) :
    checkRoot i = true :=
  replay_split checked1224_1228 checked1228_1232 i hl hh
private theorem checked1216_1232 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1232) :
    checkRoot i = true :=
  replay_split checked1216_1224 checked1224_1232 i hl hh
private theorem checked1232_1236 (i : Nat) (hl : 1232 ≤ i) (hh : i < 1236) :
    checkRoot i = true :=
  checkBlock_sound (start := 1232) (count := 4) rfl i hl hh
private theorem checked1236_1240 (i : Nat) (hl : 1236 ≤ i) (hh : i < 1240) :
    checkRoot i = true :=
  checkBlock_sound (start := 1236) (count := 4) rfl i hl hh
private theorem checked1232_1240 (i : Nat) (hl : 1232 ≤ i) (hh : i < 1240) :
    checkRoot i = true :=
  replay_split checked1232_1236 checked1236_1240 i hl hh
private theorem checked1240_1244 (i : Nat) (hl : 1240 ≤ i) (hh : i < 1244) :
    checkRoot i = true :=
  checkBlock_sound (start := 1240) (count := 4) rfl i hl hh
private theorem checked1244_1248 (i : Nat) (hl : 1244 ≤ i) (hh : i < 1248) :
    checkRoot i = true :=
  checkBlock_sound (start := 1244) (count := 4) rfl i hl hh
private theorem checked1240_1248 (i : Nat) (hl : 1240 ≤ i) (hh : i < 1248) :
    checkRoot i = true :=
  replay_split checked1240_1244 checked1244_1248 i hl hh
private theorem checked1232_1248 (i : Nat) (hl : 1232 ≤ i) (hh : i < 1248) :
    checkRoot i = true :=
  replay_split checked1232_1240 checked1240_1248 i hl hh
private theorem checked1216_1248 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1248) :
    checkRoot i = true :=
  replay_split checked1216_1232 checked1232_1248 i hl hh
private theorem checked1248_1252 (i : Nat) (hl : 1248 ≤ i) (hh : i < 1252) :
    checkRoot i = true :=
  checkBlock_sound (start := 1248) (count := 4) rfl i hl hh
private theorem checked1252_1256 (i : Nat) (hl : 1252 ≤ i) (hh : i < 1256) :
    checkRoot i = true :=
  checkBlock_sound (start := 1252) (count := 4) rfl i hl hh
private theorem checked1248_1256 (i : Nat) (hl : 1248 ≤ i) (hh : i < 1256) :
    checkRoot i = true :=
  replay_split checked1248_1252 checked1252_1256 i hl hh
private theorem checked1256_1260 (i : Nat) (hl : 1256 ≤ i) (hh : i < 1260) :
    checkRoot i = true :=
  checkBlock_sound (start := 1256) (count := 4) rfl i hl hh
private theorem checked1260_1264 (i : Nat) (hl : 1260 ≤ i) (hh : i < 1264) :
    checkRoot i = true :=
  checkBlock_sound (start := 1260) (count := 4) rfl i hl hh
private theorem checked1256_1264 (i : Nat) (hl : 1256 ≤ i) (hh : i < 1264) :
    checkRoot i = true :=
  replay_split checked1256_1260 checked1260_1264 i hl hh
private theorem checked1248_1264 (i : Nat) (hl : 1248 ≤ i) (hh : i < 1264) :
    checkRoot i = true :=
  replay_split checked1248_1256 checked1256_1264 i hl hh
private theorem checked1264_1268 (i : Nat) (hl : 1264 ≤ i) (hh : i < 1268) :
    checkRoot i = true :=
  checkBlock_sound (start := 1264) (count := 4) rfl i hl hh
private theorem checked1268_1272 (i : Nat) (hl : 1268 ≤ i) (hh : i < 1272) :
    checkRoot i = true :=
  checkBlock_sound (start := 1268) (count := 4) rfl i hl hh
private theorem checked1264_1272 (i : Nat) (hl : 1264 ≤ i) (hh : i < 1272) :
    checkRoot i = true :=
  replay_split checked1264_1268 checked1268_1272 i hl hh
private theorem checked1272_1276 (i : Nat) (hl : 1272 ≤ i) (hh : i < 1276) :
    checkRoot i = true :=
  checkBlock_sound (start := 1272) (count := 4) rfl i hl hh
private theorem checked1276_1280 (i : Nat) (hl : 1276 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  checkBlock_sound (start := 1276) (count := 4) rfl i hl hh
private theorem checked1272_1280 (i : Nat) (hl : 1272 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1272_1276 checked1276_1280 i hl hh
private theorem checked1264_1280 (i : Nat) (hl : 1264 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1264_1272 checked1272_1280 i hl hh
private theorem checked1248_1280 (i : Nat) (hl : 1248 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1248_1264 checked1264_1280 i hl hh
private theorem checked1216_1280 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1216_1248 checked1248_1280 i hl hh
private theorem checked1152_1280 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1152_1216 checked1216_1280 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1152 ≤ i)
    (hh : i < 1280) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1152_1280 i hl hh)

set_option linter.style.longLine.maxLineLength 236

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1152
