/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2176
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2176.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2176

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3135), (1, leaf 3136)],
  branch [(0, leaf 3149), (1, leaf 3150)],
  branch [(0, leaf 3141), (1, leaf 3142)],
  branch [(0, leaf 3117), (1, leaf 3118)],
  branch [(0, leaf 3151), (1, leaf 3152), (2, leaf 3153), (3, leaf 3154), (7, leaf 3155), (15, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3125)],
  branch [(0, leaf 3156), (128, branch [(0, leaf 1223), (1, leaf 1224)]), (129, leaf 3157), (130, leaf 3158), (131, leaf 3159), (132, leaf 3160), (136, leaf 3161), (144, leaf 3162), (160, branch [(0, leaf 1223), (1, leaf 1224)]), (192, leaf
    3163)],
  branch [(0, leaf 3164), (1, leaf 3165)],
  branch [(0, leaf 3166), (1, leaf 3167)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 2990), (1, leaf 3170)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 3171), (1, leaf 3172)],
  branch [(0, leaf 3164), (1, leaf 3165)],
  branch [(0, leaf 3166), (1, leaf 3167)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 2990), (1, leaf 3170)],
  branch [(0, leaf 3164), (1, leaf 3165)],
  branch [(0, leaf 3166), (1, leaf 3167)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 2990), (1, leaf 3170)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 2982), (1, leaf 2983)],
  branch [(0, leaf 3171), (1, leaf 3172)],
  branch [(0, leaf 3164), (1, leaf 3165)],
  branch [(0, leaf 3166), (1, leaf 3167)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 2990), (1, leaf 3170)],
  branch [(0, leaf 3173), (128, leaf 3174), (129, leaf 3175), (131, leaf 3176)],
  branch [(0, leaf 3177), (1, leaf 3178), (3, leaf 3179), (7, leaf 3180), (15, leaf 2918)],
  branch [(0, leaf 2947), (1, leaf 2948)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 2949), (1, leaf 2950), (3, leaf 2951), (7, leaf 3181), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 3177), (1, leaf 3178), (3, leaf 3179), (7, leaf 3180), (15, leaf 2918)],
  branch [(0, leaf 2953), (1, leaf 2954)],
  branch [(0, leaf 2947), (1, leaf 2948)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 3182), (1, leaf 3183), (2, leaf 2957), (3, leaf 3184), (7, leaf 3185), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2960), (128, leaf 2961), (129, leaf 2962), (131, leaf 3186)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2980), (1, leaf 2981)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2982), (1, leaf 2983)],
  branch [(0, leaf 2980), (1, leaf 2981)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2984), (128, leaf 3187), (129, leaf 2986), (131, leaf 3073)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 2934), (1, leaf 2935), (3, leaf 2936), (7, leaf 2937), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2947), (1, leaf 2948)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 2949), (1, leaf 2950), (3, leaf 2951), (7, leaf 2952), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 2934), (1, leaf 2935), (3, leaf 2936), (7, leaf 2937), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2914), (1, leaf 2915), (3, leaf 2916), (7, leaf 2917), (15, leaf 2918)],
  branch [(0, leaf 2941), (1, leaf 2942), (3, leaf 2943), (7, leaf 2944), (15, leaf 2945)],
  branch [(0, leaf 2919), (1, leaf 2920), (3, leaf 2921), (7, leaf 2922), (15, leaf 2923)],
  branch [(0, leaf 2953), (1, leaf 2954)],
  branch [(0, leaf 2947), (1, leaf 2948)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 2955), (1, leaf 2956), (2, leaf 2957), (3, leaf 2958), (7, leaf 2959), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2960), (128, leaf 2961), (129, leaf 2962), (131, leaf 3097)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2980), (1, leaf 2981)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2970), (1, leaf 2972)],
  branch [(0, leaf 2979), (1, leaf 2978)],
  branch [(0, leaf 2966), (1, leaf 2967)],
  branch [(0, leaf 2982), (1, leaf 2983)],
  branch [(0, leaf 2980), (1, leaf 2981)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2984), (128, leaf 2985), (129, leaf 2986), (131, leaf 3115)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2904), (1, leaf 2905)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2990), (1, leaf 2991)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2176) (leaf 0))

private theorem checked2176_2180 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2180) :
    checkRoot i = true :=
  checkBlock_sound (start := 2176) (count := 4) rfl i hl hh
private theorem checked2180_2184 (i : Nat) (hl : 2180 ≤ i) (hh : i < 2184) :
    checkRoot i = true :=
  checkBlock_sound (start := 2180) (count := 4) rfl i hl hh
private theorem checked2176_2184 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2184) :
    checkRoot i = true :=
  replay_split checked2176_2180 checked2180_2184 i hl hh
private theorem checked2184_2188 (i : Nat) (hl : 2184 ≤ i) (hh : i < 2188) :
    checkRoot i = true :=
  checkBlock_sound (start := 2184) (count := 4) rfl i hl hh
private theorem checked2188_2192 (i : Nat) (hl : 2188 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  checkBlock_sound (start := 2188) (count := 4) rfl i hl hh
private theorem checked2184_2192 (i : Nat) (hl : 2184 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  replay_split checked2184_2188 checked2188_2192 i hl hh
private theorem checked2176_2192 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  replay_split checked2176_2184 checked2184_2192 i hl hh
private theorem checked2192_2196 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2196) :
    checkRoot i = true :=
  checkBlock_sound (start := 2192) (count := 4) rfl i hl hh
private theorem checked2196_2200 (i : Nat) (hl : 2196 ≤ i) (hh : i < 2200) :
    checkRoot i = true :=
  checkBlock_sound (start := 2196) (count := 4) rfl i hl hh
private theorem checked2192_2200 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2200) :
    checkRoot i = true :=
  replay_split checked2192_2196 checked2196_2200 i hl hh
private theorem checked2200_2204 (i : Nat) (hl : 2200 ≤ i) (hh : i < 2204) :
    checkRoot i = true :=
  checkBlock_sound (start := 2200) (count := 4) rfl i hl hh
private theorem checked2204_2208 (i : Nat) (hl : 2204 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  checkBlock_sound (start := 2204) (count := 4) rfl i hl hh
private theorem checked2200_2208 (i : Nat) (hl : 2200 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2200_2204 checked2204_2208 i hl hh
private theorem checked2192_2208 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2192_2200 checked2200_2208 i hl hh
private theorem checked2176_2208 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2176_2192 checked2192_2208 i hl hh
private theorem checked2208_2212 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2212) :
    checkRoot i = true :=
  checkBlock_sound (start := 2208) (count := 4) rfl i hl hh
private theorem checked2212_2216 (i : Nat) (hl : 2212 ≤ i) (hh : i < 2216) :
    checkRoot i = true :=
  checkBlock_sound (start := 2212) (count := 4) rfl i hl hh
private theorem checked2208_2216 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2216) :
    checkRoot i = true :=
  replay_split checked2208_2212 checked2212_2216 i hl hh
private theorem checked2216_2220 (i : Nat) (hl : 2216 ≤ i) (hh : i < 2220) :
    checkRoot i = true :=
  checkBlock_sound (start := 2216) (count := 4) rfl i hl hh
private theorem checked2220_2224 (i : Nat) (hl : 2220 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  checkBlock_sound (start := 2220) (count := 4) rfl i hl hh
private theorem checked2216_2224 (i : Nat) (hl : 2216 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  replay_split checked2216_2220 checked2220_2224 i hl hh
private theorem checked2208_2224 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  replay_split checked2208_2216 checked2216_2224 i hl hh
private theorem checked2224_2228 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2228) :
    checkRoot i = true :=
  checkBlock_sound (start := 2224) (count := 4) rfl i hl hh
private theorem checked2228_2232 (i : Nat) (hl : 2228 ≤ i) (hh : i < 2232) :
    checkRoot i = true :=
  checkBlock_sound (start := 2228) (count := 4) rfl i hl hh
private theorem checked2224_2232 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2232) :
    checkRoot i = true :=
  replay_split checked2224_2228 checked2228_2232 i hl hh
private theorem checked2232_2236 (i : Nat) (hl : 2232 ≤ i) (hh : i < 2236) :
    checkRoot i = true :=
  checkBlock_sound (start := 2232) (count := 4) rfl i hl hh
private theorem checked2236_2240 (i : Nat) (hl : 2236 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  checkBlock_sound (start := 2236) (count := 4) rfl i hl hh
private theorem checked2232_2240 (i : Nat) (hl : 2232 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2232_2236 checked2236_2240 i hl hh
private theorem checked2224_2240 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2224_2232 checked2232_2240 i hl hh
private theorem checked2208_2240 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2208_2224 checked2224_2240 i hl hh
private theorem checked2176_2240 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2176_2208 checked2208_2240 i hl hh
private theorem checked2240_2244 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2244) :
    checkRoot i = true :=
  checkBlock_sound (start := 2240) (count := 4) rfl i hl hh
private theorem checked2244_2248 (i : Nat) (hl : 2244 ≤ i) (hh : i < 2248) :
    checkRoot i = true :=
  checkBlock_sound (start := 2244) (count := 4) rfl i hl hh
private theorem checked2240_2248 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2248) :
    checkRoot i = true :=
  replay_split checked2240_2244 checked2244_2248 i hl hh
private theorem checked2248_2252 (i : Nat) (hl : 2248 ≤ i) (hh : i < 2252) :
    checkRoot i = true :=
  checkBlock_sound (start := 2248) (count := 4) rfl i hl hh
private theorem checked2252_2256 (i : Nat) (hl : 2252 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  checkBlock_sound (start := 2252) (count := 4) rfl i hl hh
private theorem checked2248_2256 (i : Nat) (hl : 2248 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  replay_split checked2248_2252 checked2252_2256 i hl hh
private theorem checked2240_2256 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  replay_split checked2240_2248 checked2248_2256 i hl hh
private theorem checked2256_2260 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2260) :
    checkRoot i = true :=
  checkBlock_sound (start := 2256) (count := 4) rfl i hl hh
private theorem checked2260_2264 (i : Nat) (hl : 2260 ≤ i) (hh : i < 2264) :
    checkRoot i = true :=
  checkBlock_sound (start := 2260) (count := 4) rfl i hl hh
private theorem checked2256_2264 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2264) :
    checkRoot i = true :=
  replay_split checked2256_2260 checked2260_2264 i hl hh
private theorem checked2264_2268 (i : Nat) (hl : 2264 ≤ i) (hh : i < 2268) :
    checkRoot i = true :=
  checkBlock_sound (start := 2264) (count := 4) rfl i hl hh
private theorem checked2268_2272 (i : Nat) (hl : 2268 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  checkBlock_sound (start := 2268) (count := 4) rfl i hl hh
private theorem checked2264_2272 (i : Nat) (hl : 2264 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2264_2268 checked2268_2272 i hl hh
private theorem checked2256_2272 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2256_2264 checked2264_2272 i hl hh
private theorem checked2240_2272 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2240_2256 checked2256_2272 i hl hh
private theorem checked2272_2276 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2276) :
    checkRoot i = true :=
  checkBlock_sound (start := 2272) (count := 4) rfl i hl hh
private theorem checked2276_2280 (i : Nat) (hl : 2276 ≤ i) (hh : i < 2280) :
    checkRoot i = true :=
  checkBlock_sound (start := 2276) (count := 4) rfl i hl hh
private theorem checked2272_2280 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2280) :
    checkRoot i = true :=
  replay_split checked2272_2276 checked2276_2280 i hl hh
private theorem checked2280_2284 (i : Nat) (hl : 2280 ≤ i) (hh : i < 2284) :
    checkRoot i = true :=
  checkBlock_sound (start := 2280) (count := 4) rfl i hl hh
private theorem checked2284_2288 (i : Nat) (hl : 2284 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  checkBlock_sound (start := 2284) (count := 4) rfl i hl hh
private theorem checked2280_2288 (i : Nat) (hl : 2280 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  replay_split checked2280_2284 checked2284_2288 i hl hh
private theorem checked2272_2288 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  replay_split checked2272_2280 checked2280_2288 i hl hh
private theorem checked2288_2292 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2292) :
    checkRoot i = true :=
  checkBlock_sound (start := 2288) (count := 4) rfl i hl hh
private theorem checked2292_2296 (i : Nat) (hl : 2292 ≤ i) (hh : i < 2296) :
    checkRoot i = true :=
  checkBlock_sound (start := 2292) (count := 4) rfl i hl hh
private theorem checked2288_2296 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2296) :
    checkRoot i = true :=
  replay_split checked2288_2292 checked2292_2296 i hl hh
private theorem checked2296_2300 (i : Nat) (hl : 2296 ≤ i) (hh : i < 2300) :
    checkRoot i = true :=
  checkBlock_sound (start := 2296) (count := 4) rfl i hl hh
private theorem checked2300_2304 (i : Nat) (hl : 2300 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  checkBlock_sound (start := 2300) (count := 4) rfl i hl hh
private theorem checked2296_2304 (i : Nat) (hl : 2296 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2296_2300 checked2300_2304 i hl hh
private theorem checked2288_2304 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2288_2296 checked2296_2304 i hl hh
private theorem checked2272_2304 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2272_2288 checked2288_2304 i hl hh
private theorem checked2240_2304 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2240_2272 checked2272_2304 i hl hh
private theorem checked2176_2304 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2176_2240 checked2240_2304 i hl hh

theorem covered (i : Nat) (hl : 2176 ≤ i)
    (hh : i < 2304) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2176_2304 i hl hh)

set_option linter.style.longLine.maxLineLength 248

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2176
