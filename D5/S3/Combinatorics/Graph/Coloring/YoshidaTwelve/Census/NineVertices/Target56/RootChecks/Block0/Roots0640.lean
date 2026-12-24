/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0640
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0640.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0640

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2728), (1, leaf 2729), (2, leaf 2730), (3, leaf 2731), (4, leaf 2732), (7, leaf 2733),
    (15, leaf 2734), (31, leaf 2735), (33, leaf 2736), (34, leaf 2737), (35, leaf 2738), (39, leaf 2739),
    (63, leaf 2740), (97, leaf 2741), (98, leaf 2742), (99, leaf 2743), (103, leaf 2744), (127, leaf
    2745), (225, leaf 2746), (226, leaf 2747), (227, leaf 2748), (231, leaf 2749), (255, branch [(0, leaf
    2298), (1, leaf 2235)])],
  branch [(0, leaf 2750), (1, leaf 2331), (3, leaf 2326), (7, leaf 2333), (15, leaf 2751), (31, leaf
    2240), (32, leaf 2752), (96, leaf 2753), (224, leaf 2754)],
  branch [(0, leaf 2312), (1, leaf 2313), (2, leaf 2314), (3, leaf 2315), (7, leaf 2316), (15, leaf
    2317)],
  branch [(0, leaf 2755), (1, leaf 2319), (2, leaf 2320), (3, leaf 2321), (7, leaf 2322), (15, leaf
    2292)],
  branch [(0, leaf 2756), (1, leaf 2324), (2, leaf 2325), (3, leaf 2326), (7, leaf 2757), (15, leaf 2327),
    (47, leaf 2328), (111, leaf 2339), (239, branch [(0, leaf 2240), (1, leaf 2241)]), (255, leaf 2261)],
  branch [(0, leaf 2750), (1, leaf 2331), (3, leaf 2333), (11, leaf 2266), (32, leaf 2752), (96, leaf
    2753), (224, leaf 2754)],
  branch [(0, leaf 2758), (1, leaf 2335), (2, leaf 2336), (5, leaf 2337), (13, leaf 2271)],
  branch [(0, leaf 2759), (2, leaf 2760), (128, branch [(0, leaf 2299), (1, leaf 2300), (3, leaf 2301),
    (7, leaf 2302), (15, leaf 2246)]), (129, branch [(0, leaf 2247), (1, leaf 2248)]), (130, branch [(0,
    leaf 2303), (1, leaf 2250)]), (131, branch [(0, leaf 2251), (1, leaf 2252)]), (132, branch [(0, leaf
    2299), (1, leaf 2253)]), (133, branch [(0, leaf 2247), (1, leaf 2254)]), (134, branch [(0, leaf 2304),
    (1, leaf 2250)]), (135, branch [(0, leaf 2256), (1, leaf 2257)]), (136, leaf 2340), (137, leaf 2341),
    (139, leaf 2342), (143, leaf 2343), (144, leaf 2344), (145, leaf 2345), (147, leaf 2346), (151, leaf
    2347), (159, leaf 2348), (160, branch [(0, leaf 2299), (1, leaf 2258)]), (161, branch [(0, leaf 2247),
    (1, leaf 2259)]), (162, branch [(0, leaf 2303), (1, leaf 2250)]), (163, branch [(0, leaf 2251), (1,
    leaf 2252)]), (164, branch [(0, leaf 2299), (1, leaf 2253)]), (165, branch [(0, leaf 2247), (1, leaf
    2254)]), (166, branch [(0, leaf 2304), (1, leaf 2250)]), (167, branch [(0, leaf 2256), (1, leaf
    2257)]), (191, leaf 2349), (192, branch [(0, leaf 2299), (1, leaf 2260)]), (193, branch [(0, leaf
    2247), (1, leaf 2261)]), (194, branch [(0, leaf 2303), (1, leaf 2250)]), (195, branch [(0, leaf 2251),
    (1, leaf 2252)]), (196, branch [(0, leaf 2299), (1, leaf 2253)]), (197, branch [(0, leaf 2247), (1,
    leaf 2254)]), (198, branch [(0, leaf 2304), (1, leaf 2250)]), (199, branch [(0, leaf 2256), (1, leaf
    2257)]), (224, branch [(0, leaf 2299), (1, leaf 2258)]), (225, branch [(0, leaf 2247), (1, leaf
    2259)]), (226, branch [(0, leaf 2303), (1, leaf 2250)]), (227, branch [(0, leaf 2251), (1, leaf
    2252)]), (228, branch [(0, leaf 2299), (1, leaf 2253)]), (229, branch [(0, leaf 2247), (1, leaf
    2254)]), (230, branch [(0, leaf 2304), (1, leaf 2250)]), (231, branch [(0, leaf 2256), (1, leaf
    2257)]), (255, leaf 2350)],
  branch [(0, leaf 2761), (1, leaf 2762), (3, leaf 2763), (7, leaf 2764), (15, leaf 2765), (31, leaf
    2373)],
  branch [(0, leaf 2766), (1, leaf 2375)],
  branch [(0, leaf 2767), (1, leaf 2377)],
  branch [(0, leaf 2768), (1, leaf 2358)],
  branch [(0, leaf 2399), (1, leaf 2400)],
  branch [(0, leaf 2769), (1, leaf 2762), (3, leaf 2770), (7, leaf 2402), (15, leaf 2771), (31, leaf
    2373)],
  branch [(0, leaf 2403), (1, leaf 2375)],
  branch [(0, leaf 2404), (1, leaf 2377)],
  branch [(0, leaf 2772), (1, leaf 2358)],
  branch [(0, leaf 2761), (1, leaf 2773), (3, leaf 2763), (7, leaf 2764), (15, leaf 2774), (31, leaf
    2373)],
  branch [(0, leaf 2766), (1, leaf 2375)],
  branch [(0, leaf 2767), (1, leaf 2377)],
  branch [(0, leaf 2768), (1, leaf 2358)],
  branch [(0, leaf 2775), (1, leaf 2776), (2, leaf 2420), (3, leaf 2777), (7, leaf 2415), (15, leaf 2778),
    (31, leaf 2384)],
  branch [(0, leaf 2779), (1, leaf 2780), (3, leaf 2781), (7, leaf 2782), (15, leaf 2783), (31, leaf
    2390)],
  branch [(0, leaf 2784), (1, leaf 2785), (3, leaf 2786), (7, leaf 2787), (15, leaf 2788), (31, leaf
    2356)],
  branch [(0, leaf 2789), (1, leaf 2790), (3, leaf 2791), (7, leaf 2394)],
  branch [(0, leaf 2792), (1, leaf 2377)],
  branch [(0, leaf 2793), (1, leaf 2358)],
  branch [(0, leaf 2407), (1, leaf 2408), (2, leaf 2409)],
  branch [(0, leaf 2794), (1, leaf 2400), (2, leaf 2411)],
  branch [(0, leaf 2795), (1, leaf 2796), (2, leaf 2413), (3, leaf 2414), (5, leaf 2797), (7, leaf 2415),
    (15, leaf 2416), (47, leaf 2417), (111, leaf 2798), (239, branch [(0, leaf 2262), (1, leaf 2263)]),
    (255, leaf 2373)],
  branch [(0, leaf 2775), (1, leaf 2375), (2, leaf 2420)],
  branch [(0, leaf 2799), (1, leaf 2377), (4, leaf 2800)],
  branch [(0, leaf 2801), (1, leaf 2358), (2, leaf 2424)],
  branch [(0, leaf 2802), (1, leaf 2426), (3, leaf 2427), (7, leaf 2428), (15, leaf 2429), (31, leaf
    2430), (63, leaf 2431), (127, leaf 2432), (128, branch [(0, leaf 2305), (1, leaf 2265)]), (130, leaf
    2433), (132, leaf 2434), (136, leaf 2435), (144, leaf 2436), (160, branch [(0, leaf 2305), (1, leaf
    2265)]), (192, branch [(0, leaf 2305), (1, leaf 2265)]), (224, branch [(0, leaf 2305), (1, leaf
    2265)]), (255, leaf 2437)],
  branch [(0, leaf 2803), (1, leaf 2449)],
  branch [(0, leaf 2804), (1, leaf 2442)],
  branch [(0, leaf 2192), (1, leaf 2456)],
  branch [(0, leaf 2194), (1, leaf 2449)],
  branch [(0, leaf 2804), (1, leaf 2442)],
  branch [(0, leaf 2803), (1, leaf 2449)],
  branch [(0, leaf 2805), (1, leaf 2442), (2, leaf 2806)],
  branch [(0, leaf 2807), (1, leaf 2808), (3, leaf 2634), (7, leaf 2629), (15, leaf 2440)],
  branch [(0, leaf 2809), (1, leaf 2442), (2, leaf 2810)],
  branch [(0, leaf 2811), (1, leaf 2444), (2, leaf 2812)],
  branch [(0, leaf 2201), (1, leaf 2459), (2, leaf 2203)],
  branch [(0, leaf 2813), (1, leaf 2456), (2, leaf 2461)],
  branch [(0, leaf 2637), (1, leaf 2449), (2, leaf 2206)],
  branch [(0, leaf 2814), (1, leaf 2442), (64, leaf 2815), (192, leaf 2816)],
  branch [(0, leaf 2639), (1, leaf 2462), (3, leaf 2817), (128, branch [(0, leaf 2306), (1, leaf 2267)]),
    (130, leaf 2464), (132, leaf 2465), (136, leaf 2466), (144, leaf 2225), (160, branch [(0, leaf 2306),
    (1, leaf 2267)]), (192, branch [(0, leaf 2307), (1, leaf 2267), (2, leaf 2308)]), (224, branch [(0,
    leaf 2307), (1, leaf 2267), (2, leaf 2308)])],
  branch [(0, leaf 2818), (1, leaf 2819), (2, leaf 2820)],
  branch [(0, leaf 2818), (1, leaf 2819), (2, leaf 2820)],
  branch [(0, leaf 2821), (1, leaf 2822), (3, leaf 2823), (64, leaf 2824), (192, branch [(0, leaf 2309),
    (1, leaf 2310)]), (194, leaf 2825), (196, leaf 2826), (200, leaf 2827), (208, leaf 2828), (224, branch
    [(0, leaf 2309), (1, leaf 2310)])],
  branch [(0, leaf 2829), (64, leaf 2830), (128, branch [(0, leaf 2311), (1, leaf 2310)]), (129, leaf
    2822), (130, leaf 2825), (131, leaf 2823), (132, leaf 2831), (136, leaf 2832), (144, leaf 2833), (160,
    branch [(0, leaf 2311), (1, leaf 2310)]), (192, branch [(0, leaf 2312), (1, leaf 2310), (2, leaf
    2313)]), (224, branch [(0, leaf 2312), (1, leaf 2310), (2, leaf 2313)])],
  branch [(0, leaf 2648), (1, leaf 2834)],
  branch [(0, leaf 2835), (1, leaf 2836), (2, leaf 2662), (3, leaf 2837), (7, leaf 2838), (15, leaf 2839),
    (31, leaf 2840)],
  branch [(0, leaf 2841), (1, leaf 2842)],
  branch [(0, leaf 2835), (1, leaf 2661), (2, leaf 2662)],
  branch [(0, leaf 2843), (1, leaf 2844), (3, leaf 2845), (64, leaf 2846), (192, leaf 2847)],
  branch [(0, leaf 2848), (2, leaf 2849), (64, leaf 2850), (66, leaf 2851), (192, branch [(0, leaf 2314),
    (1, leaf 2315)]), (193, branch [(0, leaf 2316), (1, leaf 2317)]), (194, branch [(0, leaf 2318), (1,
    leaf 2319)]), (195, branch [(0, leaf 2320), (1, leaf 2321)]), (196, branch [(0, leaf 2314), (1, leaf
    2322)]), (197, branch [(0, leaf 2316), (1, leaf 2323)]), (198, branch [(0, leaf 2324), (1, leaf
    2319)]), (199, branch [(0, leaf 2325), (1, leaf 2326)]), (200, branch [(0, leaf 2314), (1, leaf
    2327)]), (201, branch [(0, leaf 2316), (1, leaf 2328)]), (202, branch [(0, leaf 2318), (1, leaf
    2319)]), (203, branch [(0, leaf 2320), (1, leaf 2321)]), (204, branch [(0, leaf 2314), (1, leaf
    2322)]), (205, branch [(0, leaf 2316), (1, leaf 2323)]), (206, branch [(0, leaf 2329), (1, leaf
    2319)]), (207, branch [(0, leaf 2330), (1, leaf 2331)]), (208, leaf 2852), (209, leaf 2853), (211,
    leaf 2854), (215, leaf 2855), (223, leaf 2856), (224, branch [(0, leaf 2314), (1, leaf 2332)]), (225,
    branch [(0, leaf 2316), (1, leaf 2333)]), (226, branch [(0, leaf 2318), (1, leaf 2319)]), (227, branch
    [(0, leaf 2320), (1, leaf 2321)]), (228, branch [(0, leaf 2314), (1, leaf 2322)]), (229, branch [(0,
    leaf 2316), (1, leaf 2323)]), (230, branch [(0, leaf 2324), (1, leaf 2319)]), (231, branch [(0, leaf
    2325), (1, leaf 2326)]), (232, branch [(0, leaf 2314), (1, leaf 2327)]), (233, branch [(0, leaf 2316),
    (1, leaf 2328)]), (234, branch [(0, leaf 2318), (1, leaf 2319)]), (235, branch [(0, leaf 2320), (1,
    leaf 2321)]), (236, branch [(0, leaf 2314), (1, leaf 2322)]), (237, branch [(0, leaf 2316), (1, leaf
    2323)]), (238, branch [(0, leaf 2329), (1, leaf 2319)]), (239, branch [(0, leaf 2334), (64, leaf
    2335)]), (255, leaf 2857)],
  branch [(0, leaf 2858), (1, leaf 2859), (3, leaf 2860), (7, leaf 2861), (64, leaf 2862), (192, leaf
    2863)],
  branch [(0, leaf 2864), (64, leaf 2865), (128, branch [(0, leaf 2336), (1, leaf 2337)]), (129, leaf
    2866), (130, leaf 2867), (131, leaf 2868), (132, leaf 2869), (133, leaf 2870), (134, leaf 2871), (135,
    leaf 2678), (136, leaf 2872), (144, leaf 2873), (160, branch [(0, leaf 2336), (1, leaf 2337)]), (192,
    branch [(0, leaf 2338), (1, leaf 2337), (2, leaf 2339)]), (224, branch [(0, leaf 2338), (1, leaf
    2337), (2, leaf 2339)])],
  branch [(0, leaf 2874), (1, leaf 2875)],
  branch [(0, leaf 2769), (1, leaf 2876)],
  branch [(0, leaf 2877), (1, leaf 2698), (4, leaf 2878)],
  branch [(0, leaf 2772), (1, leaf 2879)],
  branch [(0, leaf 2877), (1, leaf 2698), (4, leaf 2878)],
  branch [(0, leaf 2880), (1, leaf 2875), (64, leaf 2881), (192, leaf 2882)],
  branch [(0, leaf 2883), (1, leaf 2884), (3, leaf 2885), (64, leaf 2886), (192, leaf 2887)],
  branch [(0, leaf 2888), (1, leaf 2889), (5, leaf 2890), (64, leaf 2891), (192, branch [(0, leaf 2340),
    (1, leaf 2341)]), (194, leaf 2892), (196, leaf 2893), (200, leaf 2894), (208, leaf 2895), (224, branch
    [(0, leaf 2340), (1, leaf 2341)])],
  branch [(0, leaf 2896), (1, leaf 2879), (2, leaf 2897), (64, leaf 2898), (192, leaf 2899)],
  branch [(0, leaf 2900), (64, leaf 2901), (128, branch [(0, leaf 2342), (1, leaf 2343)]), (129, leaf
    2902), (130, leaf 2903), (132, leaf 2904), (133, leaf 2905), (136, leaf 2906), (144, leaf 2907), (160,
    branch [(0, leaf 2342), (1, leaf 2343)]), (192, branch [(0, leaf 2344), (1, leaf 2343), (2, leaf
    2345)]), (224, branch [(0, leaf 2344), (1, leaf 2343), (2, leaf 2345)])],
  branch [(0, leaf 2908), (1, leaf 2909), (64, leaf 2910), (192, leaf 2911)],
  branch [(0, branch [(0, leaf 2346), (1, leaf 2347)]), (1, leaf 2912), (2, leaf 2913), (4, leaf 2914),
    (8, leaf 2915), (16, leaf 2916), (32, branch [(0, leaf 2346), (1, leaf 2347)]), (64, branch [(0, leaf
    2348), (1, leaf 2349), (2, leaf 2350)]), (65, leaf 2917), (66, leaf 2918), (68, leaf 2919), (72, leaf
    2920), (80, leaf 2921), (96, branch [(0, leaf 2348), (1, leaf 2349), (2, leaf 2350)]), (128, branch
    [(0, leaf 2351), (1, leaf 2347), (2, leaf 2352)]), (160, branch [(0, leaf 2351), (1, leaf 2347), (2,
    leaf 2352)]), (192, branch [(0, leaf 2353), (1, leaf 2354), (3, leaf 2355), (64, leaf 2356), (192,
    branch [(0, leaf 449), (1, leaf 450)]), (194, leaf 2357), (196, leaf 2358), (200, leaf 2359), (208,
    leaf 2360), (224, branch [(0, leaf 449), (1, leaf 450)]), (448, leaf 2361)]), (193, leaf 2922), (194,
    leaf 2923), (196, leaf 2924), (200, leaf 2925), (208, leaf 2926), (224, branch [(0, leaf 2353), (1,
    leaf 2354), (3, leaf 2355), (64, leaf 2356), (192, branch [(0, leaf 449), (1, leaf 450)]), (194, leaf
    2357), (196, leaf 2358), (200, leaf 2359), (208, leaf 2360), (224, branch [(0, leaf 449), (1, leaf
    450)]), (448, leaf 2361)])],
  branch [(0, leaf 2927), (1, leaf 2928), (3, leaf 2929), (7, leaf 2930), (15, leaf 2931), (31, leaf
    2932), (63, leaf 2933), (127, leaf 2934), (255, branch [(0, leaf 2362), (1, leaf 2363)])],
  branch [(0, leaf 2935), (1, leaf 2936), (3, leaf 2937), (7, leaf 2938), (15, leaf 2939), (31, leaf
    2940)],
  branch [(0, leaf 2941), (1, leaf 2942), (3, leaf 2943), (7, leaf 2944), (15, leaf 2945)],
  branch [(0, leaf 2946), (1, leaf 2947), (3, leaf 2948), (7, leaf 2949), (15, leaf 2950), (31, leaf
    2951), (63, leaf 2952), (127, leaf 2953), (255, branch [(0, leaf 2364), (1, leaf 2363)])],
  branch [(0, leaf 2954), (1, leaf 2955), (2, leaf 2956), (3, leaf 2957), (7, leaf 2958), (15, leaf 2959),
    (31, leaf 2960), (63, leaf 2961), (127, leaf 2962), (255, branch [(0, leaf 2365), (1, leaf 2366)])],
  branch [(0, leaf 2963), (1, leaf 2964), (3, leaf 2965), (7, leaf 2966), (15, leaf 2967), (31, leaf
    2968)],
  branch [(0, leaf 2969), (1, leaf 2970), (3, leaf 2971), (7, leaf 2972), (15, leaf 2973)],
  branch [(0, leaf 2974), (1, leaf 2975), (3, leaf 2976), (7, leaf 2977), (15, leaf 2978)],
  branch [(0, leaf 2979), (1, leaf 2980), (2, leaf 2981), (3, leaf 2982), (7, leaf 2983), (15, leaf 2984),
    (31, leaf 2940)],
  branch [(0, leaf 2985), (1, leaf 2986), (3, leaf 2987), (7, leaf 2988), (15, leaf 2945)],
  branch [(0, leaf 2989), (1, leaf 2990), (2, leaf 2991), (3, leaf 2992), (7, leaf 2993), (15, leaf 2994),
    (31, leaf 2995), (39, leaf 2996), (63, leaf 2997), (103, leaf 2998), (127, leaf 2999), (231, leaf
    3000), (255, branch [(0, leaf 2367), (1, leaf 2363)])],
  branch [(0, leaf 3000), (8, leaf 3001), (9, leaf 3002), (11, leaf 3003), (15, leaf 3004), (31, leaf
    3005)],
  branch [(0, leaf 2963), (1, leaf 2964), (3, leaf 2965), (7, leaf 2966), (15, leaf 3006)],
  branch [(0, leaf 3007), (1, leaf 3008), (2, leaf 3009), (3, leaf 3010), (7, leaf 3011), (15, leaf
    3012)],
  branch [(0, leaf 2979), (1, leaf 2980), (2, leaf 2981), (3, leaf 2982), (7, leaf 3013), (15, leaf 3014),
    (47, leaf 3015), (111, leaf 3016), (239, branch [(0, leaf 2368), (1, leaf 2369)]), (255, leaf 2940)],
  branch [(0, leaf 3017), (1, leaf 3018), (2, leaf 3019), (3, leaf 2988), (11, leaf 2945)],
  branch [(0, leaf 3020), (1, leaf 3021), (128, branch [(0, leaf 2370), (1, leaf 2371), (3, leaf 2372),
    (7, leaf 2373), (15, leaf 2374)]), (129, branch [(0, leaf 2375), (1, leaf 2376)]), (130, branch [(0,
    leaf 2377), (1, leaf 2378)]), (131, branch [(0, leaf 2379), (1, leaf 2380)]), (132, branch [(0, leaf
    2370), (1, leaf 2381)]), (133, branch [(0, leaf 2375), (1, leaf 2382)]), (134, branch [(0, leaf 2383),
    (1, leaf 2378)]), (135, branch [(0, leaf 2384), (1, leaf 2380)]), (136, leaf 3022), (137, leaf 3023),
    (144, leaf 3024), (145, leaf 3025), (160, branch [(0, leaf 2370), (1, leaf 2385)]), (161, branch [(0,
    leaf 2375), (1, leaf 2386)]), (162, branch [(0, leaf 2377), (1, leaf 2378)]), (163, branch [(0, leaf
    2379), (1, leaf 2380)]), (164, branch [(0, leaf 2370), (1, leaf 2381)]), (165, branch [(0, leaf 2375),
    (1, leaf 2382)]), (166, branch [(0, leaf 2383), (1, leaf 2378)]), (167, branch [(0, leaf 2384), (1,
    leaf 2380)]), (192, branch [(0, leaf 2370), (1, leaf 2387)]), (193, branch [(0, leaf 2375), (1, leaf
    2388)]), (194, branch [(0, leaf 2377), (1, leaf 2378)]), (195, branch [(0, leaf 2379), (1, leaf
    2380)]), (196, branch [(0, leaf 2370), (1, leaf 2381)]), (197, branch [(0, leaf 2375), (1, leaf
    2382)]), (198, branch [(0, leaf 2383), (1, leaf 2378)]), (199, branch [(0, leaf 2384), (1, leaf
    2380)]), (224, branch [(0, leaf 2370), (1, leaf 2385)]), (225, branch [(0, leaf 2375), (1, leaf
    2386)]), (226, branch [(0, leaf 2377), (1, leaf 2378)]), (227, branch [(0, leaf 2379), (1, leaf
    2380)]), (228, branch [(0, leaf 2370), (1, leaf 2381)]), (229, branch [(0, leaf 2375), (1, leaf
    2382)]), (230, branch [(0, leaf 2383), (1, leaf 2378)]), (231, branch [(0, leaf 2384), (1, leaf
    2380)])],
  branch [(0, leaf 3026), (1, leaf 3027), (3, leaf 3028), (7, leaf 3029), (15, leaf 3030), (31, leaf
    3031)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3036), (1, leaf 3037), (3, leaf 3038), (7, leaf 3039), (15, leaf 3040), (31, leaf
    3041)],
  branch [(0, leaf 3042), (1, leaf 3043), (3, leaf 3044), (7, leaf 3045), (15, leaf 3046), (31, leaf
    3047)],
  branch [(0, leaf 3048), (1, leaf 3049), (3, leaf 3050), (7, leaf 3051), (15, leaf 3052), (31, leaf
    3053)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3056), (1, leaf 3035)],
  branch [(0, leaf 3054), (1, leaf 3057), (3, leaf 3058), (7, leaf 3059), (15, leaf 3060), (31, leaf
    3047)],
  branch [(0, leaf 3061), (1, leaf 3062), (3, leaf 3063), (7, leaf 3064), (15, leaf 3065), (31, leaf
    3053)],
  branch [(0, leaf 3066), (1, leaf 3067), (3, leaf 3068), (7, leaf 3069), (15, leaf 3070), (31, leaf
    3071)],
  branch [(0, leaf 3056), (1, leaf 3035)],
  branch [(0, leaf 3066), (1, leaf 3072)],
  branch [(0, leaf 3073), (1, leaf 3074)],
  branch [(0, leaf 3075), (1, leaf 3076), (3, leaf 3028), (7, leaf 3077), (15, leaf 3078), (31, leaf
    3031)],
  branch [(0, leaf 3079), (1, leaf 3033)],
  branch [(0, leaf 3080), (1, leaf 3055)],
  branch [(0, leaf 3081), (1, leaf 3035)],
  branch [(0, leaf 3036), (1, leaf 3037), (3, leaf 3038), (7, leaf 3039), (15, leaf 3040), (31, leaf
    3041)],
  branch [(0, leaf 3048), (1, leaf 3049), (3, leaf 3050), (7, leaf 3051), (15, leaf 3052), (31, leaf
    3053)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3061), (1, leaf 3035)],
  branch [(0, leaf 3066), (1, leaf 3072)],
  branch [(0, leaf 3082), (1, leaf 3083), (2, leaf 3084)],
  branch [(0, leaf 3085), (1, leaf 3086), (2, leaf 3087), (3, leaf 3088), (7, leaf 3077), (15, leaf 3089),
    (47, leaf 3090), (111, leaf 3091), (239, branch [(0, leaf 2389), (1, leaf 2390)]), (255, leaf 3031)],
  branch [(0, leaf 3092), (1, leaf 3033), (2, leaf 3093)],
  branch [(0, leaf 3094), (1, leaf 3035), (2, leaf 3095)],
  branch [(0, leaf 3096), (1, leaf 3097), (3, leaf 3098), (7, leaf 3099), (15, leaf 3100), (31, leaf
    3101), (63, leaf 3102), (127, leaf 3103), (128, branch [(0, leaf 2391), (1, leaf 2392)]), (130, leaf
    3104), (132, leaf 3105), (136, leaf 3106), (144, leaf 3107), (160, branch [(0, leaf 2391), (1, leaf
    2392)]), (192, branch [(0, leaf 2391), (1, leaf 2392)]), (224, branch [(0, leaf 2391), (1, leaf
    2392)]), (255, leaf 3108)],
  branch [(0, leaf 3109), (1, leaf 3110)],
  branch [(0, leaf 3111), (1, leaf 3112)],
  branch [(0, leaf 3113), (1, leaf 3110)],
  branch [(0, leaf 3114), (1, leaf 3115), (3, leaf 3116), (7, leaf 3117), (15, leaf 3118)],
  branch [(0, leaf 3119), (1, leaf 3120)],
  branch [(0, leaf 3109), (1, leaf 3110)],
  branch [(0, leaf 3121), (1, leaf 3122), (3, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3110)],
  branch [(0, leaf 3125), (1, leaf 3126), (3, leaf 3127), (7, leaf 3128), (15, leaf 3129)],
  branch [(0, leaf 3130), (1, leaf 3131), (3, leaf 3132), (7, leaf 3133), (15, leaf 3134)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 640) (leaf 0))

private theorem checked640_644 (i : Nat) (hl : 640 ≤ i) (hh : i < 644) :
    checkRoot i = true :=
  checkBlock_sound (start := 640) (count := 4) rfl i hl hh
private theorem checked644_648 (i : Nat) (hl : 644 ≤ i) (hh : i < 648) :
    checkRoot i = true :=
  checkBlock_sound (start := 644) (count := 4) rfl i hl hh
private theorem checked640_648 (i : Nat) (hl : 640 ≤ i) (hh : i < 648) :
    checkRoot i = true :=
  replay_split checked640_644 checked644_648 i hl hh
private theorem checked648_652 (i : Nat) (hl : 648 ≤ i) (hh : i < 652) :
    checkRoot i = true :=
  checkBlock_sound (start := 648) (count := 4) rfl i hl hh
private theorem checked652_656 (i : Nat) (hl : 652 ≤ i) (hh : i < 656) :
    checkRoot i = true :=
  checkBlock_sound (start := 652) (count := 4) rfl i hl hh
private theorem checked648_656 (i : Nat) (hl : 648 ≤ i) (hh : i < 656) :
    checkRoot i = true :=
  replay_split checked648_652 checked652_656 i hl hh
private theorem checked640_656 (i : Nat) (hl : 640 ≤ i) (hh : i < 656) :
    checkRoot i = true :=
  replay_split checked640_648 checked648_656 i hl hh
private theorem checked656_660 (i : Nat) (hl : 656 ≤ i) (hh : i < 660) :
    checkRoot i = true :=
  checkBlock_sound (start := 656) (count := 4) rfl i hl hh
private theorem checked660_664 (i : Nat) (hl : 660 ≤ i) (hh : i < 664) :
    checkRoot i = true :=
  checkBlock_sound (start := 660) (count := 4) rfl i hl hh
private theorem checked656_664 (i : Nat) (hl : 656 ≤ i) (hh : i < 664) :
    checkRoot i = true :=
  replay_split checked656_660 checked660_664 i hl hh
private theorem checked664_668 (i : Nat) (hl : 664 ≤ i) (hh : i < 668) :
    checkRoot i = true :=
  checkBlock_sound (start := 664) (count := 4) rfl i hl hh
private theorem checked668_672 (i : Nat) (hl : 668 ≤ i) (hh : i < 672) :
    checkRoot i = true :=
  checkBlock_sound (start := 668) (count := 4) rfl i hl hh
private theorem checked664_672 (i : Nat) (hl : 664 ≤ i) (hh : i < 672) :
    checkRoot i = true :=
  replay_split checked664_668 checked668_672 i hl hh
private theorem checked656_672 (i : Nat) (hl : 656 ≤ i) (hh : i < 672) :
    checkRoot i = true :=
  replay_split checked656_664 checked664_672 i hl hh
private theorem checked640_672 (i : Nat) (hl : 640 ≤ i) (hh : i < 672) :
    checkRoot i = true :=
  replay_split checked640_656 checked656_672 i hl hh
private theorem checked672_676 (i : Nat) (hl : 672 ≤ i) (hh : i < 676) :
    checkRoot i = true :=
  checkBlock_sound (start := 672) (count := 4) rfl i hl hh
private theorem checked676_680 (i : Nat) (hl : 676 ≤ i) (hh : i < 680) :
    checkRoot i = true :=
  checkBlock_sound (start := 676) (count := 4) rfl i hl hh
private theorem checked672_680 (i : Nat) (hl : 672 ≤ i) (hh : i < 680) :
    checkRoot i = true :=
  replay_split checked672_676 checked676_680 i hl hh
private theorem checked680_684 (i : Nat) (hl : 680 ≤ i) (hh : i < 684) :
    checkRoot i = true :=
  checkBlock_sound (start := 680) (count := 4) rfl i hl hh
private theorem checked684_688 (i : Nat) (hl : 684 ≤ i) (hh : i < 688) :
    checkRoot i = true :=
  checkBlock_sound (start := 684) (count := 4) rfl i hl hh
private theorem checked680_688 (i : Nat) (hl : 680 ≤ i) (hh : i < 688) :
    checkRoot i = true :=
  replay_split checked680_684 checked684_688 i hl hh
private theorem checked672_688 (i : Nat) (hl : 672 ≤ i) (hh : i < 688) :
    checkRoot i = true :=
  replay_split checked672_680 checked680_688 i hl hh
private theorem checked688_692 (i : Nat) (hl : 688 ≤ i) (hh : i < 692) :
    checkRoot i = true :=
  checkBlock_sound (start := 688) (count := 4) rfl i hl hh
private theorem checked692_696 (i : Nat) (hl : 692 ≤ i) (hh : i < 696) :
    checkRoot i = true :=
  checkBlock_sound (start := 692) (count := 4) rfl i hl hh
private theorem checked688_696 (i : Nat) (hl : 688 ≤ i) (hh : i < 696) :
    checkRoot i = true :=
  replay_split checked688_692 checked692_696 i hl hh
private theorem checked696_700 (i : Nat) (hl : 696 ≤ i) (hh : i < 700) :
    checkRoot i = true :=
  checkBlock_sound (start := 696) (count := 4) rfl i hl hh
private theorem checked700_704 (i : Nat) (hl : 700 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  checkBlock_sound (start := 700) (count := 4) rfl i hl hh
private theorem checked696_704 (i : Nat) (hl : 696 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  replay_split checked696_700 checked700_704 i hl hh
private theorem checked688_704 (i : Nat) (hl : 688 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  replay_split checked688_696 checked696_704 i hl hh
private theorem checked672_704 (i : Nat) (hl : 672 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  replay_split checked672_688 checked688_704 i hl hh
private theorem checked640_704 (i : Nat) (hl : 640 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  replay_split checked640_672 checked672_704 i hl hh
private theorem checked704_708 (i : Nat) (hl : 704 ≤ i) (hh : i < 708) :
    checkRoot i = true :=
  checkBlock_sound (start := 704) (count := 4) rfl i hl hh
private theorem checked708_712 (i : Nat) (hl : 708 ≤ i) (hh : i < 712) :
    checkRoot i = true :=
  checkBlock_sound (start := 708) (count := 4) rfl i hl hh
private theorem checked704_712 (i : Nat) (hl : 704 ≤ i) (hh : i < 712) :
    checkRoot i = true :=
  replay_split checked704_708 checked708_712 i hl hh
private theorem checked712_716 (i : Nat) (hl : 712 ≤ i) (hh : i < 716) :
    checkRoot i = true :=
  checkBlock_sound (start := 712) (count := 4) rfl i hl hh
private theorem checked716_720 (i : Nat) (hl : 716 ≤ i) (hh : i < 720) :
    checkRoot i = true :=
  checkBlock_sound (start := 716) (count := 4) rfl i hl hh
private theorem checked712_720 (i : Nat) (hl : 712 ≤ i) (hh : i < 720) :
    checkRoot i = true :=
  replay_split checked712_716 checked716_720 i hl hh
private theorem checked704_720 (i : Nat) (hl : 704 ≤ i) (hh : i < 720) :
    checkRoot i = true :=
  replay_split checked704_712 checked712_720 i hl hh
private theorem checked720_724 (i : Nat) (hl : 720 ≤ i) (hh : i < 724) :
    checkRoot i = true :=
  checkBlock_sound (start := 720) (count := 4) rfl i hl hh
private theorem checked724_728 (i : Nat) (hl : 724 ≤ i) (hh : i < 728) :
    checkRoot i = true :=
  checkBlock_sound (start := 724) (count := 4) rfl i hl hh
private theorem checked720_728 (i : Nat) (hl : 720 ≤ i) (hh : i < 728) :
    checkRoot i = true :=
  replay_split checked720_724 checked724_728 i hl hh
private theorem checked728_732 (i : Nat) (hl : 728 ≤ i) (hh : i < 732) :
    checkRoot i = true :=
  checkBlock_sound (start := 728) (count := 4) rfl i hl hh
private theorem checked732_736 (i : Nat) (hl : 732 ≤ i) (hh : i < 736) :
    checkRoot i = true :=
  checkBlock_sound (start := 732) (count := 4) rfl i hl hh
private theorem checked728_736 (i : Nat) (hl : 728 ≤ i) (hh : i < 736) :
    checkRoot i = true :=
  replay_split checked728_732 checked732_736 i hl hh
private theorem checked720_736 (i : Nat) (hl : 720 ≤ i) (hh : i < 736) :
    checkRoot i = true :=
  replay_split checked720_728 checked728_736 i hl hh
private theorem checked704_736 (i : Nat) (hl : 704 ≤ i) (hh : i < 736) :
    checkRoot i = true :=
  replay_split checked704_720 checked720_736 i hl hh
private theorem checked736_740 (i : Nat) (hl : 736 ≤ i) (hh : i < 740) :
    checkRoot i = true :=
  checkBlock_sound (start := 736) (count := 4) rfl i hl hh
private theorem checked740_744 (i : Nat) (hl : 740 ≤ i) (hh : i < 744) :
    checkRoot i = true :=
  checkBlock_sound (start := 740) (count := 4) rfl i hl hh
private theorem checked736_744 (i : Nat) (hl : 736 ≤ i) (hh : i < 744) :
    checkRoot i = true :=
  replay_split checked736_740 checked740_744 i hl hh
private theorem checked744_748 (i : Nat) (hl : 744 ≤ i) (hh : i < 748) :
    checkRoot i = true :=
  checkBlock_sound (start := 744) (count := 4) rfl i hl hh
private theorem checked748_752 (i : Nat) (hl : 748 ≤ i) (hh : i < 752) :
    checkRoot i = true :=
  checkBlock_sound (start := 748) (count := 4) rfl i hl hh
private theorem checked744_752 (i : Nat) (hl : 744 ≤ i) (hh : i < 752) :
    checkRoot i = true :=
  replay_split checked744_748 checked748_752 i hl hh
private theorem checked736_752 (i : Nat) (hl : 736 ≤ i) (hh : i < 752) :
    checkRoot i = true :=
  replay_split checked736_744 checked744_752 i hl hh
private theorem checked752_756 (i : Nat) (hl : 752 ≤ i) (hh : i < 756) :
    checkRoot i = true :=
  checkBlock_sound (start := 752) (count := 4) rfl i hl hh
private theorem checked756_760 (i : Nat) (hl : 756 ≤ i) (hh : i < 760) :
    checkRoot i = true :=
  checkBlock_sound (start := 756) (count := 4) rfl i hl hh
private theorem checked752_760 (i : Nat) (hl : 752 ≤ i) (hh : i < 760) :
    checkRoot i = true :=
  replay_split checked752_756 checked756_760 i hl hh
private theorem checked760_764 (i : Nat) (hl : 760 ≤ i) (hh : i < 764) :
    checkRoot i = true :=
  checkBlock_sound (start := 760) (count := 4) rfl i hl hh
private theorem checked764_768 (i : Nat) (hl : 764 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  checkBlock_sound (start := 764) (count := 4) rfl i hl hh
private theorem checked760_768 (i : Nat) (hl : 760 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked760_764 checked764_768 i hl hh
private theorem checked752_768 (i : Nat) (hl : 752 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked752_760 checked760_768 i hl hh
private theorem checked736_768 (i : Nat) (hl : 736 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked736_752 checked752_768 i hl hh
private theorem checked704_768 (i : Nat) (hl : 704 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked704_736 checked736_768 i hl hh
private theorem checked640_768 (i : Nat) (hl : 640 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked640_704 checked704_768 i hl hh

theorem covered (i : Nat) (hl : 640 ≤ i)
    (hh : i < 768) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked640_768 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0640
