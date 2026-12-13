/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1024.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1024

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2196), (1, leaf 2197), (3, leaf 2198), (7, leaf 2199), (15, leaf 2200)],
  branch [(0, leaf 2233), (1, leaf 2234)],
  branch [(0, leaf 2228), (1, leaf 2229)],
  branch [(0, leaf 2235), (1, leaf 2236), (2, leaf 2237), (3, leaf 2238), (7, leaf 2239), (15, leaf 2216)],
  branch [(0, leaf 2240), (128, branch [(0, leaf 1150), (1, leaf 1151)]), (129, leaf 2241), (130, branch [(0, leaf 1150), (1, leaf 1151)]), (131, leaf 2242), (132, leaf 2243), (135, leaf 2244), (136, leaf 2245), (144, leaf 2246), (160, branch [(0, leaf 1150), (1, leaf 1151)]), (162, branch [(0, leaf 1150), (1, leaf 1151)]),
    (192, leaf 2247)],
  branch [(0, leaf 2248), (1, leaf 2249)],
  branch [(0, leaf 2250), (1, leaf 2251), (3, leaf 2252), (7, leaf 2253), (15, leaf 2254)],
  branch [(0, leaf 2250), (1, leaf 2255)],
  branch [(0, leaf 2256), (1, leaf 2257)],
  branch [(0, leaf 2258), (1, leaf 2259), (3, leaf 2260), (7, leaf 2261), (15, leaf 2262)],
  branch [(0, leaf 2263), (1, leaf 2249)],
  branch [(0, leaf 2264), (1, leaf 2265)],
  branch [(0, leaf 2266), (1, leaf 2255)],
  branch [(0, leaf 2267), (1, leaf 2268), (3, leaf 2269), (7, leaf 2270), (15, leaf 2271)],
  branch [(0, leaf 2272), (1, leaf 2273), (3, leaf 2274), (7, leaf 2275), (15, leaf 2276)],
  branch [(0, leaf 2277), (1, leaf 2265)],
  branch [(0, leaf 2250), (1, leaf 2255)],
  branch [(0, leaf 2278), (1, leaf 2279), (3, leaf 2280), (7, leaf 2281), (15, leaf 2262)],
  branch [(0, leaf 2248), (1, leaf 2249)],
  branch [(0, leaf 2267), (1, leaf 2268), (3, leaf 2269), (7, leaf 2270), (15, leaf 2271)],
  branch [(0, leaf 2272), (1, leaf 2273), (3, leaf 2274), (7, leaf 2275), (15, leaf 2276)],
  branch [(0, leaf 2282), (1, leaf 2283), (3, leaf 2284), (7, leaf 2285), (15, leaf 2286)],
  branch [(0, leaf 2277), (1, leaf 2265)],
  branch [(0, leaf 2287), (1, leaf 2255)],
  branch [(0, leaf 2277), (1, leaf 2288), (3, leaf 2289), (7, leaf 2290), (15, leaf 2276)],
  branch [(0, leaf 2250), (1, leaf 2251), (3, leaf 2252), (7, leaf 2253), (15, leaf 2254)],
  branch [(0, leaf 2250), (1, leaf 2255)],
  branch [(0, leaf 2291), (1, leaf 2292)],
  branch [(0, leaf 2293), (1, leaf 2294), (3, leaf 2295), (7, leaf 2296), (15, leaf 2262)],
  branch [(0, leaf 2263), (1, leaf 2249)],
  branch [(0, leaf 2264), (1, leaf 2265)],
  branch [(0, leaf 2256), (1, leaf 2257)],
  branch [(0, leaf 2258), (1, leaf 2259), (3, leaf 2260), (7, leaf 2261), (15, leaf 2262)],
  branch [(0, leaf 2263), (1, leaf 2249)],
  branch [(0, leaf 2264), (1, leaf 2265)],
  branch [(0, leaf 2266), (1, leaf 2255)],
  branch [(0, leaf 2267), (1, leaf 2268), (3, leaf 2269), (7, leaf 2270), (15, leaf 2271)],
  branch [(0, leaf 2272), (1, leaf 2273), (3, leaf 2274), (7, leaf 2275), (15, leaf 2276)],
  branch [(0, leaf 2277), (1, leaf 2265)],
  branch [(0, leaf 2250), (1, leaf 2255)],
  branch [(0, leaf 2133), (1, leaf 2297)],
  branch [(0, leaf 2291), (1, leaf 2292)],
  branch [(0, leaf 2298), (1, leaf 2299), (2, leaf 2300), (3, leaf 2301), (7, leaf 2302), (15, leaf 2262)],
  branch [(0, leaf 2263), (1, leaf 2249)],
  branch [(0, leaf 2264), (1, leaf 2265)],
  branch [(0, leaf 2303), (128, leaf 2304), (129, leaf 2305), (131, leaf 2306), (135, leaf 2307)],
  branch [(0, leaf 2308), (1, leaf 2309)],
  branch [(0, leaf 2310), (1, leaf 2309)],
  branch [(0, leaf 2311), (1, leaf 2309)],
  branch [(0, leaf 2310), (1, leaf 2309)],
  branch [(0, leaf 2312), (1, leaf 2313)],
  branch [(0, leaf 2314), (1, leaf 2315)],
  branch [(0, leaf 2316), (1, leaf 2317)],
  branch [(0, leaf 2318), (1, leaf 2319)],
  branch [(0, leaf 2320), (1, leaf 2309)],
  branch [(0, leaf 2321), (1, leaf 2317)],
  branch [(0, leaf 2308), (1, leaf 2309)],
  branch [(0, leaf 2322), (1, leaf 2323)],
  branch [(0, leaf 2310), (1, leaf 2309)],
  branch [(0, leaf 2321), (1, leaf 2317)],
  branch [(0, leaf 2324), (1, leaf 2319)],
  branch [(0, leaf 2308), (1, leaf 2309)],
  branch [(0, leaf 2322), (1, leaf 2323)],
  branch [(0, leaf 2325), (1, leaf 2319)],
  branch [(0, leaf 2310), (1, leaf 2309)],
  branch [(0, leaf 2311), (1, leaf 2309)],
  branch [(0, leaf 2322), (1, leaf 2326), (3, leaf 2327)],
  branch [(0, leaf 2310), (1, leaf 2309)],
  branch [(0, leaf 2312), (1, leaf 2313)],
  branch [(0, leaf 2328), (1, leaf 2329)],
  branch [(0, leaf 2330), (1, leaf 2315)],
  branch [(0, leaf 2316), (1, leaf 2317)],
  branch [(0, leaf 2320), (1, leaf 2309)],
  branch [(0, leaf 2314), (1, leaf 2315)],
  branch [(0, leaf 2316), (1, leaf 2317)],
  branch [(0, leaf 2318), (1, leaf 2319)],
  branch [(0, leaf 2320), (1, leaf 2309)],
  branch [(0, leaf 2321), (1, leaf 2317)],
  branch [(0, leaf 2308), (1, leaf 2309)],
  branch [(0, leaf 2322), (1, leaf 2323)],
  branch [(0, leaf 2310), (1, leaf 2309)],
  branch [(0, leaf 2331), (1, leaf 2332)],
  branch [(0, leaf 2328), (1, leaf 2329)],
  branch [(0, leaf 2330), (1, leaf 2315)],
  branch [(0, leaf 2316), (1, leaf 2317)],
  branch [(0, leaf 2320), (1, leaf 2309)],
  branch [(0, leaf 2333), (128, leaf 2334), (129, leaf 2335), (131, leaf 2336)],
  branch [(0, leaf 2337), (1, leaf 2338), (3, leaf 2339), (7, leaf 2340), (15, leaf 2341)],
  branch [(0, leaf 2342), (1, leaf 2343), (3, leaf 2344), (7, leaf 2345), (15, leaf 2346)],
  branch [(0, leaf 2347), (1, leaf 2348)],
  branch [(0, leaf 2349), (1, leaf 2350), (3, leaf 2351), (7, leaf 2352), (15, leaf 2341)],
  branch [(0, leaf 2353), (1, leaf 2354)],
  branch [(0, leaf 2337), (1, leaf 2338), (3, leaf 2339), (7, leaf 2340), (15, leaf 2341)],
  branch [(0, leaf 2353), (1, leaf 2354)],
  branch [(0, leaf 2355), (1, leaf 2356)],
  branch [(0, leaf 2342), (1, leaf 2343), (3, leaf 2344), (7, leaf 2345), (15, leaf 2346)],
  branch [(0, leaf 2357), (1, leaf 2358), (3, leaf 2359), (7, leaf 2360), (15, leaf 2361)],
  branch [(0, leaf 2342), (1, leaf 2343), (3, leaf 2344), (7, leaf 2345), (15, leaf 2346)],
  branch [(0, leaf 2342), (1, leaf 2343), (3, leaf 2344), (7, leaf 2345), (15, leaf 2346)],
  branch [(0, leaf 2362), (1, leaf 2363), (3, leaf 2364), (7, leaf 2365), (15, leaf 2366)],
  branch [(0, leaf 2367), (1, leaf 2368)],
  branch [(0, leaf 2347), (1, leaf 2348)],
  branch [(0, leaf 2369), (1, leaf 2370), (3, leaf 2371), (7, leaf 2372), (15, leaf 2341)],
  branch [(0, leaf 2353), (1, leaf 2354)],
  branch [(0, leaf 2347), (1, leaf 2348)],
  branch [(0, leaf 2349), (1, leaf 2350), (3, leaf 2351), (7, leaf 2352), (15, leaf 2341)],
  branch [(0, leaf 2353), (1, leaf 2354)],
  branch [(0, leaf 2337), (1, leaf 2338), (3, leaf 2339), (7, leaf 2340), (15, leaf 2341)],
  branch [(0, leaf 2353), (1, leaf 2354)],
  branch [(0, leaf 2355), (1, leaf 2356)],
  branch [(0, leaf 2342), (1, leaf 2343), (3, leaf 2344), (7, leaf 2345), (15, leaf 2346)],
  branch [(0, leaf 2357), (1, leaf 2358), (3, leaf 2359), (7, leaf 2360), (15, leaf 2361)],
  branch [(0, leaf 2233), (1, leaf 2234)],
  branch [(0, leaf 2367), (1, leaf 2368)],
  branch [(0, leaf 2347), (1, leaf 2348)],
  branch [(0, leaf 2373), (1, leaf 2374), (2, leaf 2375), (3, leaf 2376), (7, leaf 2377), (15, leaf 2341)],
  branch [(0, leaf 2353), (1, leaf 2354)],
  branch [(0, leaf 2378), (128, branch [(0, leaf 1152), (1, leaf 1153)]), (129, leaf 2379), (130, branch [(0, leaf 1152), (1, leaf 1153)]), (131, leaf 2380), (132, leaf 2381), (135, leaf 2244), (136, leaf 2382), (144, leaf 2383), (160, leaf 2384), (192, leaf 2385)],
  branch [(0, leaf 2386), (1, leaf 2387), (3, leaf 2388), (7, leaf 2389), (15, leaf 2390)],
  branch [(0, leaf 2391), (1, leaf 2080)],
  branch [(0, leaf 2392), (1, leaf 2118)],
  branch [(0, leaf 2393), (1, leaf 2394), (3, leaf 2395), (7, leaf 2396), (15, leaf 2093)],
  branch [(0, leaf 2397), (1, leaf 2095)],
  branch [(0, leaf 2398), (1, leaf 2097)],
  branch [(0, leaf 2399), (1, leaf 2400), (3, leaf 2401), (7, leaf 2402), (15, leaf 2093)],
  branch [(0, leaf 2397), (1, leaf 2095)],
  branch [(0, leaf 2403), (1, leaf 2080)],
  branch [(0, leaf 2404), (1, leaf 2405), (3, leaf 2406), (7, leaf 2102), (15, leaf 2103)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1024) (leaf 0))

private theorem checked1024_1028 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1028) :
    checkRoot i = true :=
  checkBlock_sound (start := 1024) (count := 4) rfl i hl hh
private theorem checked1028_1032 (i : Nat) (hl : 1028 ≤ i) (hh : i < 1032) :
    checkRoot i = true :=
  checkBlock_sound (start := 1028) (count := 4) rfl i hl hh
private theorem checked1024_1032 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1032) :
    checkRoot i = true :=
  replay_split checked1024_1028 checked1028_1032 i hl hh
private theorem checked1032_1036 (i : Nat) (hl : 1032 ≤ i) (hh : i < 1036) :
    checkRoot i = true :=
  checkBlock_sound (start := 1032) (count := 4) rfl i hl hh
private theorem checked1036_1040 (i : Nat) (hl : 1036 ≤ i) (hh : i < 1040) :
    checkRoot i = true :=
  checkBlock_sound (start := 1036) (count := 4) rfl i hl hh
private theorem checked1032_1040 (i : Nat) (hl : 1032 ≤ i) (hh : i < 1040) :
    checkRoot i = true :=
  replay_split checked1032_1036 checked1036_1040 i hl hh
private theorem checked1024_1040 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1040) :
    checkRoot i = true :=
  replay_split checked1024_1032 checked1032_1040 i hl hh
private theorem checked1040_1044 (i : Nat) (hl : 1040 ≤ i) (hh : i < 1044) :
    checkRoot i = true :=
  checkBlock_sound (start := 1040) (count := 4) rfl i hl hh
private theorem checked1044_1048 (i : Nat) (hl : 1044 ≤ i) (hh : i < 1048) :
    checkRoot i = true :=
  checkBlock_sound (start := 1044) (count := 4) rfl i hl hh
private theorem checked1040_1048 (i : Nat) (hl : 1040 ≤ i) (hh : i < 1048) :
    checkRoot i = true :=
  replay_split checked1040_1044 checked1044_1048 i hl hh
private theorem checked1048_1052 (i : Nat) (hl : 1048 ≤ i) (hh : i < 1052) :
    checkRoot i = true :=
  checkBlock_sound (start := 1048) (count := 4) rfl i hl hh
private theorem checked1052_1056 (i : Nat) (hl : 1052 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  checkBlock_sound (start := 1052) (count := 4) rfl i hl hh
private theorem checked1048_1056 (i : Nat) (hl : 1048 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  replay_split checked1048_1052 checked1052_1056 i hl hh
private theorem checked1040_1056 (i : Nat) (hl : 1040 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  replay_split checked1040_1048 checked1048_1056 i hl hh
private theorem checked1024_1056 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  replay_split checked1024_1040 checked1040_1056 i hl hh
private theorem checked1056_1060 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1060) :
    checkRoot i = true :=
  checkBlock_sound (start := 1056) (count := 4) rfl i hl hh
private theorem checked1060_1064 (i : Nat) (hl : 1060 ≤ i) (hh : i < 1064) :
    checkRoot i = true :=
  checkBlock_sound (start := 1060) (count := 4) rfl i hl hh
private theorem checked1056_1064 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1064) :
    checkRoot i = true :=
  replay_split checked1056_1060 checked1060_1064 i hl hh
private theorem checked1064_1068 (i : Nat) (hl : 1064 ≤ i) (hh : i < 1068) :
    checkRoot i = true :=
  checkBlock_sound (start := 1064) (count := 4) rfl i hl hh
private theorem checked1068_1072 (i : Nat) (hl : 1068 ≤ i) (hh : i < 1072) :
    checkRoot i = true :=
  checkBlock_sound (start := 1068) (count := 4) rfl i hl hh
private theorem checked1064_1072 (i : Nat) (hl : 1064 ≤ i) (hh : i < 1072) :
    checkRoot i = true :=
  replay_split checked1064_1068 checked1068_1072 i hl hh
private theorem checked1056_1072 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1072) :
    checkRoot i = true :=
  replay_split checked1056_1064 checked1064_1072 i hl hh
private theorem checked1072_1076 (i : Nat) (hl : 1072 ≤ i) (hh : i < 1076) :
    checkRoot i = true :=
  checkBlock_sound (start := 1072) (count := 4) rfl i hl hh
private theorem checked1076_1080 (i : Nat) (hl : 1076 ≤ i) (hh : i < 1080) :
    checkRoot i = true :=
  checkBlock_sound (start := 1076) (count := 4) rfl i hl hh
private theorem checked1072_1080 (i : Nat) (hl : 1072 ≤ i) (hh : i < 1080) :
    checkRoot i = true :=
  replay_split checked1072_1076 checked1076_1080 i hl hh
private theorem checked1080_1084 (i : Nat) (hl : 1080 ≤ i) (hh : i < 1084) :
    checkRoot i = true :=
  checkBlock_sound (start := 1080) (count := 4) rfl i hl hh
private theorem checked1084_1088 (i : Nat) (hl : 1084 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  checkBlock_sound (start := 1084) (count := 4) rfl i hl hh
private theorem checked1080_1088 (i : Nat) (hl : 1080 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1080_1084 checked1084_1088 i hl hh
private theorem checked1072_1088 (i : Nat) (hl : 1072 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1072_1080 checked1080_1088 i hl hh
private theorem checked1056_1088 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1056_1072 checked1072_1088 i hl hh
private theorem checked1024_1088 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1024_1056 checked1056_1088 i hl hh
private theorem checked1088_1092 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1092) :
    checkRoot i = true :=
  checkBlock_sound (start := 1088) (count := 4) rfl i hl hh
private theorem checked1092_1096 (i : Nat) (hl : 1092 ≤ i) (hh : i < 1096) :
    checkRoot i = true :=
  checkBlock_sound (start := 1092) (count := 4) rfl i hl hh
private theorem checked1088_1096 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1096) :
    checkRoot i = true :=
  replay_split checked1088_1092 checked1092_1096 i hl hh
private theorem checked1096_1100 (i : Nat) (hl : 1096 ≤ i) (hh : i < 1100) :
    checkRoot i = true :=
  checkBlock_sound (start := 1096) (count := 4) rfl i hl hh
private theorem checked1100_1104 (i : Nat) (hl : 1100 ≤ i) (hh : i < 1104) :
    checkRoot i = true :=
  checkBlock_sound (start := 1100) (count := 4) rfl i hl hh
private theorem checked1096_1104 (i : Nat) (hl : 1096 ≤ i) (hh : i < 1104) :
    checkRoot i = true :=
  replay_split checked1096_1100 checked1100_1104 i hl hh
private theorem checked1088_1104 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1104) :
    checkRoot i = true :=
  replay_split checked1088_1096 checked1096_1104 i hl hh
private theorem checked1104_1108 (i : Nat) (hl : 1104 ≤ i) (hh : i < 1108) :
    checkRoot i = true :=
  checkBlock_sound (start := 1104) (count := 4) rfl i hl hh
private theorem checked1108_1112 (i : Nat) (hl : 1108 ≤ i) (hh : i < 1112) :
    checkRoot i = true :=
  checkBlock_sound (start := 1108) (count := 4) rfl i hl hh
private theorem checked1104_1112 (i : Nat) (hl : 1104 ≤ i) (hh : i < 1112) :
    checkRoot i = true :=
  replay_split checked1104_1108 checked1108_1112 i hl hh
private theorem checked1112_1116 (i : Nat) (hl : 1112 ≤ i) (hh : i < 1116) :
    checkRoot i = true :=
  checkBlock_sound (start := 1112) (count := 4) rfl i hl hh
private theorem checked1116_1120 (i : Nat) (hl : 1116 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  checkBlock_sound (start := 1116) (count := 4) rfl i hl hh
private theorem checked1112_1120 (i : Nat) (hl : 1112 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  replay_split checked1112_1116 checked1116_1120 i hl hh
private theorem checked1104_1120 (i : Nat) (hl : 1104 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  replay_split checked1104_1112 checked1112_1120 i hl hh
private theorem checked1088_1120 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  replay_split checked1088_1104 checked1104_1120 i hl hh
private theorem checked1120_1124 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1124) :
    checkRoot i = true :=
  checkBlock_sound (start := 1120) (count := 4) rfl i hl hh
private theorem checked1124_1128 (i : Nat) (hl : 1124 ≤ i) (hh : i < 1128) :
    checkRoot i = true :=
  checkBlock_sound (start := 1124) (count := 4) rfl i hl hh
private theorem checked1120_1128 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1128) :
    checkRoot i = true :=
  replay_split checked1120_1124 checked1124_1128 i hl hh
private theorem checked1128_1132 (i : Nat) (hl : 1128 ≤ i) (hh : i < 1132) :
    checkRoot i = true :=
  checkBlock_sound (start := 1128) (count := 4) rfl i hl hh
private theorem checked1132_1136 (i : Nat) (hl : 1132 ≤ i) (hh : i < 1136) :
    checkRoot i = true :=
  checkBlock_sound (start := 1132) (count := 4) rfl i hl hh
private theorem checked1128_1136 (i : Nat) (hl : 1128 ≤ i) (hh : i < 1136) :
    checkRoot i = true :=
  replay_split checked1128_1132 checked1132_1136 i hl hh
private theorem checked1120_1136 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1136) :
    checkRoot i = true :=
  replay_split checked1120_1128 checked1128_1136 i hl hh
private theorem checked1136_1140 (i : Nat) (hl : 1136 ≤ i) (hh : i < 1140) :
    checkRoot i = true :=
  checkBlock_sound (start := 1136) (count := 4) rfl i hl hh
private theorem checked1140_1144 (i : Nat) (hl : 1140 ≤ i) (hh : i < 1144) :
    checkRoot i = true :=
  checkBlock_sound (start := 1140) (count := 4) rfl i hl hh
private theorem checked1136_1144 (i : Nat) (hl : 1136 ≤ i) (hh : i < 1144) :
    checkRoot i = true :=
  replay_split checked1136_1140 checked1140_1144 i hl hh
private theorem checked1144_1148 (i : Nat) (hl : 1144 ≤ i) (hh : i < 1148) :
    checkRoot i = true :=
  checkBlock_sound (start := 1144) (count := 4) rfl i hl hh
private theorem checked1148_1152 (i : Nat) (hl : 1148 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  checkBlock_sound (start := 1148) (count := 4) rfl i hl hh
private theorem checked1144_1152 (i : Nat) (hl : 1144 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1144_1148 checked1148_1152 i hl hh
private theorem checked1136_1152 (i : Nat) (hl : 1136 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1136_1144 checked1144_1152 i hl hh
private theorem checked1120_1152 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1120_1136 checked1136_1152 i hl hh
private theorem checked1088_1152 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1088_1120 checked1120_1152 i hl hh
private theorem checked1024_1152 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1024_1088 checked1088_1152 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1024 ≤ i)
    (hh : i < 1152) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1024_1152 i hl hh)

set_option linter.style.longLine.maxLineLength 325

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1024
