/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1024.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1024

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2139), (1, leaf 2140), (3, leaf 2141), (7, leaf 2142), (15, leaf 2143)],
  branch [(0, leaf 2091), (1, leaf 2175)],
  branch [(0, leaf 2085), (1, leaf 2170)],
  branch [(0, leaf 2176), (1, leaf 2177), (2, leaf 2178), (3, leaf 2179), (7, leaf 2180), (15, leaf 2159)],
  branch [(0, leaf 2098), (128, branch [(0, leaf 1208), (1, leaf 1209)]), (129, leaf 2181), (130, branch [(0, leaf 1208), (1, leaf 1209)]), (131, leaf 2182), (132, leaf 2183), (135, leaf 2184), (136, leaf 2185), (144, leaf 2186), (160,
    branch [(0, leaf 1208), (1, leaf 1209)]), (162, branch [(0, leaf 1208), (1, leaf 1209)]), (192, leaf 2187)],
  branch [(0, leaf 2188), (1, leaf 2189)],
  branch [(0, leaf 2190), (1, leaf 2191), (3, leaf 2192), (7, leaf 2193), (15, leaf 2194)],
  branch [(0, leaf 2190), (1, leaf 2195)],
  branch [(0, leaf 2196), (1, leaf 2197)],
  branch [(0, leaf 2198), (1, leaf 2199), (3, leaf 2200), (7, leaf 2201), (15, leaf 2202)],
  branch [(0, leaf 2203), (1, leaf 2189)],
  branch [(0, leaf 2204), (1, leaf 2205)],
  branch [(0, leaf 2206), (1, leaf 2195)],
  branch [(0, leaf 2207), (1, leaf 2208), (3, leaf 2209), (7, leaf 2210), (15, leaf 2211)],
  branch [(0, leaf 2212), (1, leaf 2213), (3, leaf 2214), (7, leaf 2215), (15, leaf 2216)],
  branch [(0, leaf 2217), (1, leaf 2205)],
  branch [(0, leaf 2190), (1, leaf 2195)],
  branch [(0, leaf 2218), (1, leaf 2219), (3, leaf 2220), (7, leaf 2221), (15, leaf 2202)],
  branch [(0, leaf 2188), (1, leaf 2189)],
  branch [(0, leaf 2207), (1, leaf 2208), (3, leaf 2209), (7, leaf 2210), (15, leaf 2211)],
  branch [(0, leaf 2212), (1, leaf 2213), (3, leaf 2214), (7, leaf 2215), (15, leaf 2216)],
  branch [(0, leaf 2222), (1, leaf 2223), (3, leaf 2224), (7, leaf 2225), (15, leaf 2226)],
  branch [(0, leaf 2217), (1, leaf 2205)],
  branch [(0, leaf 2227), (1, leaf 2195)],
  branch [(0, leaf 2217), (1, leaf 2228), (3, leaf 2229), (7, leaf 2230), (15, leaf 2216)],
  branch [(0, leaf 2190), (1, leaf 2191), (3, leaf 2192), (7, leaf 2193), (15, leaf 2194)],
  branch [(0, leaf 2190), (1, leaf 2195)],
  branch [(0, leaf 2231), (1, leaf 2232)],
  branch [(0, leaf 2233), (1, leaf 2234), (3, leaf 2235), (7, leaf 2236), (15, leaf 2202)],
  branch [(0, leaf 2203), (1, leaf 2189)],
  branch [(0, leaf 2204), (1, leaf 2205)],
  branch [(0, leaf 2196), (1, leaf 2197)],
  branch [(0, leaf 2198), (1, leaf 2199), (3, leaf 2200), (7, leaf 2201), (15, leaf 2202)],
  branch [(0, leaf 2203), (1, leaf 2189)],
  branch [(0, leaf 2204), (1, leaf 2205)],
  branch [(0, leaf 2206), (1, leaf 2195)],
  branch [(0, leaf 2207), (1, leaf 2208), (3, leaf 2209), (7, leaf 2210), (15, leaf 2211)],
  branch [(0, leaf 2212), (1, leaf 2213), (3, leaf 2214), (7, leaf 2215), (15, leaf 2216)],
  branch [(0, leaf 2217), (1, leaf 2205)],
  branch [(0, leaf 2190), (1, leaf 2195)],
  branch [(0, leaf 2237), (1, leaf 2238)],
  branch [(0, leaf 2231), (1, leaf 2232)],
  branch [(0, leaf 2239), (1, leaf 2240), (2, leaf 2241), (3, leaf 2242), (7, leaf 2243), (15, leaf 2202)],
  branch [(0, leaf 2203), (1, leaf 2189)],
  branch [(0, leaf 2204), (1, leaf 2205)],
  branch [(0, leaf 2244), (128, leaf 2245), (129, leaf 2246), (131, leaf 2247), (135, leaf 2248)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2251), (1, leaf 2250)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2249), (1, leaf 2252)],
  branch [(0, leaf 2253), (1, leaf 2254)],
  branch [(0, leaf 2255), (1, leaf 2256)],
  branch [(0, leaf 2257), (1, leaf 2258)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2255), (1, leaf 2256)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2259), (1, leaf 2260)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2255), (1, leaf 2256)],
  branch [(0, leaf 2257), (1, leaf 2258)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2259), (1, leaf 2260)],
  branch [(0, leaf 2257), (1, leaf 2258)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2251), (1, leaf 2250)],
  branch [(0, leaf 2259), (1, leaf 2261), (3, leaf 2262)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2249), (1, leaf 2252)],
  branch [(0, leaf 2263), (1, leaf 2264)],
  branch [(0, leaf 2253), (1, leaf 2254)],
  branch [(0, leaf 2255), (1, leaf 2256)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2253), (1, leaf 2254)],
  branch [(0, leaf 2255), (1, leaf 2256)],
  branch [(0, leaf 2257), (1, leaf 2258)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2255), (1, leaf 2256)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2259), (1, leaf 2260)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2265), (1, leaf 2266)],
  branch [(0, leaf 2263), (1, leaf 2264)],
  branch [(0, leaf 2253), (1, leaf 2254)],
  branch [(0, leaf 2255), (1, leaf 2256)],
  branch [(0, leaf 2249), (1, leaf 2250)],
  branch [(0, leaf 2267), (128, leaf 2268), (129, leaf 2269), (131, leaf 2270), (135, leaf 2271)],
  branch [(0, leaf 2272), (1, leaf 2273), (3, leaf 2274), (7, leaf 2275), (15, leaf 2276)],
  branch [(0, leaf 2277), (1, leaf 2278), (3, leaf 2279), (7, leaf 2280), (15, leaf 2281)],
  branch [(0, leaf 2282), (1, leaf 2283)],
  branch [(0, leaf 2284), (1, leaf 2285), (3, leaf 2286), (7, leaf 2287), (15, leaf 2276)],
  branch [(0, leaf 2288), (1, leaf 2289)],
  branch [(0, leaf 2272), (1, leaf 2273), (3, leaf 2274), (7, leaf 2275), (15, leaf 2276)],
  branch [(0, leaf 2288), (1, leaf 2289)],
  branch [(0, leaf 2290), (1, leaf 2291)],
  branch [(0, leaf 2277), (1, leaf 2278), (3, leaf 2279), (7, leaf 2280), (15, leaf 2281)],
  branch [(0, leaf 2292), (1, leaf 2293), (3, leaf 2294), (7, leaf 2295), (15, leaf 2296)],
  branch [(0, leaf 2277), (1, leaf 2278), (3, leaf 2279), (7, leaf 2280), (15, leaf 2281)],
  branch [(0, leaf 2277), (1, leaf 2278), (3, leaf 2279), (7, leaf 2280), (15, leaf 2281)],
  branch [(0, leaf 2297), (1, leaf 2298), (3, leaf 2299), (7, leaf 2300), (15, leaf 2301)],
  branch [(0, leaf 2302), (1, leaf 2303)],
  branch [(0, leaf 2282), (1, leaf 2283)],
  branch [(0, leaf 2304), (1, leaf 2305), (3, leaf 2306), (7, leaf 2307), (15, leaf 2276)],
  branch [(0, leaf 2288), (1, leaf 2289)],
  branch [(0, leaf 2282), (1, leaf 2283)],
  branch [(0, leaf 2284), (1, leaf 2285), (3, leaf 2286), (7, leaf 2287), (15, leaf 2276)],
  branch [(0, leaf 2288), (1, leaf 2289)],
  branch [(0, leaf 2272), (1, leaf 2273), (3, leaf 2274), (7, leaf 2275), (15, leaf 2276)],
  branch [(0, leaf 2288), (1, leaf 2289)],
  branch [(0, leaf 2290), (1, leaf 2291)],
  branch [(0, leaf 2277), (1, leaf 2278), (3, leaf 2279), (7, leaf 2280), (15, leaf 2281)],
  branch [(0, leaf 2292), (1, leaf 2293), (3, leaf 2294), (7, leaf 2295), (15, leaf 2296)],
  branch [(0, leaf 2237), (1, leaf 2308)],
  branch [(0, leaf 2302), (1, leaf 2303)],
  branch [(0, leaf 2282), (1, leaf 2283)],
  branch [(0, leaf 2309), (1, leaf 2310), (2, leaf 2311), (3, leaf 2312), (7, leaf 2313), (15, leaf 2276)],
  branch [(0, leaf 2288), (1, leaf 2289)],
  branch [(0, leaf 2314), (128, branch [(0, leaf 1210), (1, leaf 1211)]), (129, leaf 2315), (130, branch [(0, leaf 1210), (1, leaf 1211)]), (131, leaf 2316), (132, leaf 2317), (135, leaf 2318), (136, leaf 2319), (144, leaf 2320), (160, leaf
    2321), (192, leaf 2322)],
  branch [(0, leaf 2040), (1, leaf 2041), (3, leaf 2042), (7, leaf 2323), (15, leaf 2044)],
  branch [(0, leaf 2045), (1, leaf 2046)],
  branch [(0, leaf 2324), (1, leaf 2325)],
  branch [(0, leaf 2080), (1, leaf 2081), (3, leaf 2082), (7, leaf 2083), (15, leaf 2059)],
  branch [(0, leaf 2326), (1, leaf 2327)],
  branch [(0, leaf 2328), (1, leaf 2329)],
  branch [(0, leaf 2055), (1, leaf 2056), (3, leaf 2057), (7, leaf 2058), (15, leaf 2059)],
  branch [(0, leaf 2326), (1, leaf 2327)],
  branch [(0, leaf 2064), (1, leaf 2046)],
  branch [(0, leaf 2065), (1, leaf 2066), (3, leaf 2067), (7, leaf 2330), (15, leaf 2069)]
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

theorem covered (i : Nat) (hl : 1024 ≤ i)
    (hh : i < 1152) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1024_1152 i hl hh)

set_option linter.style.longLine.maxLineLength 325

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1024
