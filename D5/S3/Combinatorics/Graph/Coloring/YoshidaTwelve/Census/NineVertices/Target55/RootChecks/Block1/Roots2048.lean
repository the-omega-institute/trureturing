/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2048.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2048

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3036), (1, leaf 3021)],
  branch [(0, leaf 3090), (128, leaf 3051), (129, leaf 3052), (131, leaf 3091)],
  branch [(0, leaf 2860), (1, leaf 2861)],
  branch [(0, leaf 2862), (1, leaf 2863), (3, leaf 2864), (7, leaf 2865), (15, leaf 2845)],
  branch [(0, leaf 2866), (1, leaf 2867)],
  branch [(0, leaf 2841), (1, leaf 2842), (3, leaf 2843), (7, leaf 2844), (15, leaf 2845)],
  branch [(0, leaf 2866), (1, leaf 2867)],
  branch [(0, leaf 2846), (1, leaf 2847)],
  branch [(0, leaf 2848), (1, leaf 2849), (3, leaf 2850), (7, leaf 2851), (15, leaf 2852)],
  branch [(0, leaf 2853), (1, leaf 2854)],
  branch [(0, leaf 2848), (1, leaf 2849), (3, leaf 2850), (7, leaf 2851), (15, leaf 2852)],
  branch [(0, leaf 2855), (1, leaf 2856), (3, leaf 2857), (7, leaf 2858), (15, leaf 2859)],
  branch [(0, leaf 2853), (1, leaf 2854)],
  branch [(0, leaf 3092), (1, leaf 2847)],
  branch [(0, leaf 2853), (1, leaf 3093), (3, leaf 3094), (7, leaf 3095), (15, leaf 3096)],
  branch [(0, leaf 2868), (1, leaf 2869)],
  branch [(0, leaf 2860), (1, leaf 2861)],
  branch [(0, leaf 2870), (1, leaf 2871), (3, leaf 2872), (7, leaf 2873), (15, leaf 2845)],
  branch [(0, leaf 2866), (1, leaf 2867)],
  branch [(0, leaf 2841), (1, leaf 2842), (3, leaf 2843), (7, leaf 2844), (15, leaf 2845)],
  branch [(0, leaf 2866), (1, leaf 2867)],
  branch [(0, leaf 2846), (1, leaf 2847)],
  branch [(0, leaf 2848), (1, leaf 2849), (3, leaf 2850), (7, leaf 2851), (15, leaf 2852)],
  branch [(0, leaf 2853), (1, leaf 2854)],
  branch [(0, leaf 2874), (1, leaf 2875)],
  branch [(0, leaf 2860), (1, leaf 2861)],
  branch [(0, leaf 2876), (1, leaf 2877), (2, leaf 2878), (3, leaf 2879), (7, leaf 2880), (15, leaf 2845)],
  branch [(0, leaf 2866), (1, leaf 2867)],
  branch [(0, leaf 2881), (128, leaf 2882), (129, leaf 2883), (131, leaf 3097)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3098), (1, leaf 3099)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3098), (1, leaf 3099)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3103), (1, leaf 3104)],
  branch [(0, leaf 3105), (1, leaf 3102)],
  branch [(0, leaf 3098), (1, leaf 3099)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3103), (1, leaf 3104)],
  branch [(0, leaf 3105), (1, leaf 3102)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3103), (1, leaf 3106), (3, leaf 3107)],
  branch [(0, leaf 3103), (1, leaf 3104)],
  branch [(0, leaf 3105), (1, leaf 3102)],
  branch [(0, leaf 3108), (1, leaf 3109)],
  branch [(0, leaf 3110), (1, leaf 3111)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3098), (1, leaf 3099)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3098), (1, leaf 3099)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3098), (1, leaf 3099)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3103), (1, leaf 3104)],
  branch [(0, leaf 3105), (1, leaf 3102)],
  branch [(0, leaf 3068), (1, leaf 3069)],
  branch [(0, leaf 3110), (1, leaf 3111)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3098), (1, leaf 3099)],
  branch [(0, leaf 3100), (1, leaf 3055)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3112), (128, leaf 3113), (129, leaf 3114), (131, leaf 3115)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2893), (1, leaf 2894)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2887), (1, leaf 2897)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2889), (1, leaf 2890)],
  branch [(0, leaf 2887), (1, leaf 2899)],
  branch [(0, leaf 2904), (1, leaf 2905)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2893), (1, leaf 2894)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2906), (1, leaf 2907)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2908), (128, leaf 2909), (129, leaf 2910), (131, leaf 2911), (135, leaf 3116)],
  branch [(0, leaf 3117), (1, leaf 3118)],
  branch [(0, leaf 3119), (1, leaf 3120), (3, leaf 3121), (7, leaf 3122), (15, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3125)],
  branch [(0, leaf 3126), (1, leaf 3127), (3, leaf 3128), (7, leaf 3129), (15, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3125)],
  branch [(0, leaf 3130), (1, leaf 3131), (3, leaf 3132), (7, leaf 3133), (15, leaf 3134)],
  branch [(0, leaf 3135), (1, leaf 3136)],
  branch [(0, leaf 3126), (1, leaf 3127), (3, leaf 3128), (7, leaf 3129), (15, leaf 3123)],
  branch [(0, leaf 3130), (1, leaf 3131), (3, leaf 3132), (7, leaf 3133), (15, leaf 3134)],
  branch [(0, leaf 3135), (1, leaf 3136)],
  branch [(0, leaf 3135), (1, leaf 3137), (3, leaf 3138), (7, leaf 3139), (15, leaf 3140)],
  branch [(0, leaf 3141), (1, leaf 3142)],
  branch [(0, leaf 3117), (1, leaf 3118)],
  branch [(0, leaf 3143), (1, leaf 3144), (3, leaf 3145), (7, leaf 3146), (15, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3125)],
  branch [(0, leaf 3117), (1, leaf 3118)],
  branch [(0, leaf 3119), (1, leaf 3120), (3, leaf 3121), (7, leaf 3122), (15, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3125)],
  branch [(0, leaf 3126), (1, leaf 3127), (3, leaf 3128), (7, leaf 3129), (15, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3125)],
  branch [(0, leaf 3147), (1, leaf 3148)],
  branch [(0, leaf 3130), (1, leaf 3131), (3, leaf 3132), (7, leaf 3133), (15, leaf 3134)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2048) (leaf 0))

private theorem checked2048_2052 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2052) :
    checkRoot i = true :=
  checkBlock_sound (start := 2048) (count := 4) rfl i hl hh
private theorem checked2052_2056 (i : Nat) (hl : 2052 ≤ i) (hh : i < 2056) :
    checkRoot i = true :=
  checkBlock_sound (start := 2052) (count := 4) rfl i hl hh
private theorem checked2048_2056 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2056) :
    checkRoot i = true :=
  replay_split checked2048_2052 checked2052_2056 i hl hh
private theorem checked2056_2060 (i : Nat) (hl : 2056 ≤ i) (hh : i < 2060) :
    checkRoot i = true :=
  checkBlock_sound (start := 2056) (count := 4) rfl i hl hh
private theorem checked2060_2064 (i : Nat) (hl : 2060 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  checkBlock_sound (start := 2060) (count := 4) rfl i hl hh
private theorem checked2056_2064 (i : Nat) (hl : 2056 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  replay_split checked2056_2060 checked2060_2064 i hl hh
private theorem checked2048_2064 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  replay_split checked2048_2056 checked2056_2064 i hl hh
private theorem checked2064_2068 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2068) :
    checkRoot i = true :=
  checkBlock_sound (start := 2064) (count := 4) rfl i hl hh
private theorem checked2068_2072 (i : Nat) (hl : 2068 ≤ i) (hh : i < 2072) :
    checkRoot i = true :=
  checkBlock_sound (start := 2068) (count := 4) rfl i hl hh
private theorem checked2064_2072 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2072) :
    checkRoot i = true :=
  replay_split checked2064_2068 checked2068_2072 i hl hh
private theorem checked2072_2076 (i : Nat) (hl : 2072 ≤ i) (hh : i < 2076) :
    checkRoot i = true :=
  checkBlock_sound (start := 2072) (count := 4) rfl i hl hh
private theorem checked2076_2080 (i : Nat) (hl : 2076 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  checkBlock_sound (start := 2076) (count := 4) rfl i hl hh
private theorem checked2072_2080 (i : Nat) (hl : 2072 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2072_2076 checked2076_2080 i hl hh
private theorem checked2064_2080 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2064_2072 checked2072_2080 i hl hh
private theorem checked2048_2080 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2048_2064 checked2064_2080 i hl hh
private theorem checked2080_2084 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2084) :
    checkRoot i = true :=
  checkBlock_sound (start := 2080) (count := 4) rfl i hl hh
private theorem checked2084_2088 (i : Nat) (hl : 2084 ≤ i) (hh : i < 2088) :
    checkRoot i = true :=
  checkBlock_sound (start := 2084) (count := 4) rfl i hl hh
private theorem checked2080_2088 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2088) :
    checkRoot i = true :=
  replay_split checked2080_2084 checked2084_2088 i hl hh
private theorem checked2088_2092 (i : Nat) (hl : 2088 ≤ i) (hh : i < 2092) :
    checkRoot i = true :=
  checkBlock_sound (start := 2088) (count := 4) rfl i hl hh
private theorem checked2092_2096 (i : Nat) (hl : 2092 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  checkBlock_sound (start := 2092) (count := 4) rfl i hl hh
private theorem checked2088_2096 (i : Nat) (hl : 2088 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  replay_split checked2088_2092 checked2092_2096 i hl hh
private theorem checked2080_2096 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  replay_split checked2080_2088 checked2088_2096 i hl hh
private theorem checked2096_2100 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2100) :
    checkRoot i = true :=
  checkBlock_sound (start := 2096) (count := 4) rfl i hl hh
private theorem checked2100_2104 (i : Nat) (hl : 2100 ≤ i) (hh : i < 2104) :
    checkRoot i = true :=
  checkBlock_sound (start := 2100) (count := 4) rfl i hl hh
private theorem checked2096_2104 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2104) :
    checkRoot i = true :=
  replay_split checked2096_2100 checked2100_2104 i hl hh
private theorem checked2104_2108 (i : Nat) (hl : 2104 ≤ i) (hh : i < 2108) :
    checkRoot i = true :=
  checkBlock_sound (start := 2104) (count := 4) rfl i hl hh
private theorem checked2108_2112 (i : Nat) (hl : 2108 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  checkBlock_sound (start := 2108) (count := 4) rfl i hl hh
private theorem checked2104_2112 (i : Nat) (hl : 2104 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2104_2108 checked2108_2112 i hl hh
private theorem checked2096_2112 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2096_2104 checked2104_2112 i hl hh
private theorem checked2080_2112 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2080_2096 checked2096_2112 i hl hh
private theorem checked2048_2112 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2048_2080 checked2080_2112 i hl hh
private theorem checked2112_2116 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2116) :
    checkRoot i = true :=
  checkBlock_sound (start := 2112) (count := 4) rfl i hl hh
private theorem checked2116_2120 (i : Nat) (hl : 2116 ≤ i) (hh : i < 2120) :
    checkRoot i = true :=
  checkBlock_sound (start := 2116) (count := 4) rfl i hl hh
private theorem checked2112_2120 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2120) :
    checkRoot i = true :=
  replay_split checked2112_2116 checked2116_2120 i hl hh
private theorem checked2120_2124 (i : Nat) (hl : 2120 ≤ i) (hh : i < 2124) :
    checkRoot i = true :=
  checkBlock_sound (start := 2120) (count := 4) rfl i hl hh
private theorem checked2124_2128 (i : Nat) (hl : 2124 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  checkBlock_sound (start := 2124) (count := 4) rfl i hl hh
private theorem checked2120_2128 (i : Nat) (hl : 2120 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  replay_split checked2120_2124 checked2124_2128 i hl hh
private theorem checked2112_2128 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  replay_split checked2112_2120 checked2120_2128 i hl hh
private theorem checked2128_2132 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2132) :
    checkRoot i = true :=
  checkBlock_sound (start := 2128) (count := 4) rfl i hl hh
private theorem checked2132_2136 (i : Nat) (hl : 2132 ≤ i) (hh : i < 2136) :
    checkRoot i = true :=
  checkBlock_sound (start := 2132) (count := 4) rfl i hl hh
private theorem checked2128_2136 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2136) :
    checkRoot i = true :=
  replay_split checked2128_2132 checked2132_2136 i hl hh
private theorem checked2136_2140 (i : Nat) (hl : 2136 ≤ i) (hh : i < 2140) :
    checkRoot i = true :=
  checkBlock_sound (start := 2136) (count := 4) rfl i hl hh
private theorem checked2140_2144 (i : Nat) (hl : 2140 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  checkBlock_sound (start := 2140) (count := 4) rfl i hl hh
private theorem checked2136_2144 (i : Nat) (hl : 2136 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2136_2140 checked2140_2144 i hl hh
private theorem checked2128_2144 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2128_2136 checked2136_2144 i hl hh
private theorem checked2112_2144 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2112_2128 checked2128_2144 i hl hh
private theorem checked2144_2148 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2148) :
    checkRoot i = true :=
  checkBlock_sound (start := 2144) (count := 4) rfl i hl hh
private theorem checked2148_2152 (i : Nat) (hl : 2148 ≤ i) (hh : i < 2152) :
    checkRoot i = true :=
  checkBlock_sound (start := 2148) (count := 4) rfl i hl hh
private theorem checked2144_2152 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2152) :
    checkRoot i = true :=
  replay_split checked2144_2148 checked2148_2152 i hl hh
private theorem checked2152_2156 (i : Nat) (hl : 2152 ≤ i) (hh : i < 2156) :
    checkRoot i = true :=
  checkBlock_sound (start := 2152) (count := 4) rfl i hl hh
private theorem checked2156_2160 (i : Nat) (hl : 2156 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  checkBlock_sound (start := 2156) (count := 4) rfl i hl hh
private theorem checked2152_2160 (i : Nat) (hl : 2152 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  replay_split checked2152_2156 checked2156_2160 i hl hh
private theorem checked2144_2160 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  replay_split checked2144_2152 checked2152_2160 i hl hh
private theorem checked2160_2164 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2164) :
    checkRoot i = true :=
  checkBlock_sound (start := 2160) (count := 4) rfl i hl hh
private theorem checked2164_2168 (i : Nat) (hl : 2164 ≤ i) (hh : i < 2168) :
    checkRoot i = true :=
  checkBlock_sound (start := 2164) (count := 4) rfl i hl hh
private theorem checked2160_2168 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2168) :
    checkRoot i = true :=
  replay_split checked2160_2164 checked2164_2168 i hl hh
private theorem checked2168_2172 (i : Nat) (hl : 2168 ≤ i) (hh : i < 2172) :
    checkRoot i = true :=
  checkBlock_sound (start := 2168) (count := 4) rfl i hl hh
private theorem checked2172_2176 (i : Nat) (hl : 2172 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  checkBlock_sound (start := 2172) (count := 4) rfl i hl hh
private theorem checked2168_2176 (i : Nat) (hl : 2168 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2168_2172 checked2172_2176 i hl hh
private theorem checked2160_2176 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2160_2168 checked2168_2176 i hl hh
private theorem checked2144_2176 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2144_2160 checked2160_2176 i hl hh
private theorem checked2112_2176 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2112_2144 checked2144_2176 i hl hh
private theorem checked2048_2176 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2048_2112 checked2112_2176 i hl hh

theorem covered (i : Nat) (hl : 2048 ≤ i)
    (hh : i < 2176) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2048_2176 i hl hh)

set_option linter.style.longLine.maxLineLength 116

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2048
