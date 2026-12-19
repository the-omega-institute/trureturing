/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0768.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0768

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3124), (1, leaf 3110)],
  branch [(0, leaf 3135), (1, leaf 3136)],
  branch [(0, leaf 3137), (1, leaf 3112)],
  branch [(0, leaf 3138), (1, leaf 3120)],
  branch [(0, leaf 3139), (1, leaf 3110)],
  branch [(0, leaf 3114), (1, leaf 3115), (3, leaf 3116), (7, leaf 3117), (15, leaf 3118)],
  branch [(0, leaf 3119), (1, leaf 3120)],
  branch [(0, leaf 3109), (1, leaf 3110)],
  branch [(0, leaf 3082), (1, leaf 3140), (2, leaf 3141)],
  branch [(0, leaf 3142), (1, leaf 3112), (2, leaf 3143)],
  branch [(0, leaf 3144), (1, leaf 3110), (2, leaf 3145)],
  branch [(0, leaf 3146), (1, leaf 3147), (3, leaf 3148), (128, branch [(0, leaf 2393), (1, leaf 2394)]),
    (130, leaf 3149), (132, leaf 3150), (136, leaf 3151), (144, leaf 3152), (160, branch [(0, leaf 2393),
    (1, leaf 2394)]), (192, branch [(0, leaf 2393), (1, leaf 2394)]), (224, branch [(0, leaf 2393), (1,
    leaf 2394)])],
  branch [(0, leaf 3153), (1, leaf 3154), (3, leaf 3155), (7, leaf 3156), (15, leaf 3157), (31, leaf
    3158)],
  branch [(0, leaf 3159), (1, leaf 3160), (2, leaf 3161)],
  branch [(0, leaf 3162), (1, leaf 3163), (3, leaf 3038), (7, leaf 3164), (15, leaf 3165), (31, leaf
    3166)],
  branch [(0, leaf 3042), (1, leaf 3043), (3, leaf 3167), (7, leaf 3045), (15, leaf 3168), (31, leaf
    3169)],
  branch [(0, leaf 3170), (1, leaf 3171)],
  branch [(0, leaf 3172), (1, leaf 3173), (3, leaf 3167), (7, leaf 3164), (15, leaf 3174), (31, leaf
    3158)],
  branch [(0, leaf 3159), (1, leaf 3160), (2, leaf 3161)],
  branch [(0, leaf 3080), (1, leaf 3175)],
  branch [(0, leaf 3153), (1, leaf 3154), (3, leaf 3155), (7, leaf 3156), (15, leaf 3176), (31, leaf
    3158)],
  branch [(0, leaf 3159), (1, leaf 3160), (2, leaf 3161)],
  branch [(0, leaf 3177), (1, leaf 3178), (2, leaf 3179)],
  branch [(0, leaf 3180), (1, leaf 3171), (2, leaf 3181)],
  branch [(0, leaf 3182), (1, leaf 3183), (3, leaf 3184), (4, leaf 3185), (7, leaf 3186), (15, leaf 3187),
    (47, leaf 3188), (111, leaf 3189), (239, branch [(0, leaf 2395), (1, leaf 2396)]), (255, leaf 3158)],
  branch [(0, leaf 3159), (1, leaf 3160), (2, leaf 3161)],
  branch [(0, leaf 3190), (1, leaf 3175), (2, leaf 3191)],
  branch [(0, leaf 3192), (1, leaf 3193), (3, leaf 3194), (128, branch [(0, leaf 2397), (1, leaf 2398)]),
    (130, leaf 3195), (132, leaf 3196), (136, leaf 3197), (144, leaf 3198), (160, branch [(0, leaf 2397),
    (1, leaf 2398)]), (192, branch [(0, leaf 2397), (1, leaf 2398)]), (224, branch [(0, leaf 2397), (1,
    leaf 2398)])],
  branch [(0, leaf 3075), (1, leaf 3199)],
  branch [(0, leaf 3200), (1, leaf 3201)],
  branch [(0, leaf 3081), (1, leaf 3202)],
  branch [(0, leaf 3036), (1, leaf 3037), (3, leaf 3203), (7, leaf 3039), (15, leaf 3204)],
  branch [(0, leaf 3205), (1, leaf 3201)],
  branch [(0, leaf 3206), (1, leaf 3202)],
  branch [(0, leaf 3207), (1, leaf 3202)],
  branch [(0, leaf 3208), (1, leaf 3209)],
  branch [(0, leaf 3073), (1, leaf 3210)],
  branch [(0, leaf 3075), (1, leaf 3199)],
  branch [(0, leaf 3211), (1, leaf 3201)],
  branch [(0, leaf 3081), (1, leaf 3202)],
  branch [(0, leaf 3085), (1, leaf 3199), (2, leaf 3212)],
  branch [(0, leaf 3200), (1, leaf 3201)],
  branch [(0, leaf 3213), (1, leaf 3202), (2, leaf 3214)],
  branch [(0, leaf 3036), (1, leaf 3037), (3, leaf 3215), (7, leaf 3039), (15, leaf 3204)],
  branch [(0, leaf 3082), (1, leaf 3216), (2, leaf 3084)],
  branch [(0, leaf 3217), (1, leaf 3210), (2, leaf 3218)],
  branch [(0, leaf 3085), (1, leaf 3199), (2, leaf 3212)],
  branch [(0, leaf 3219), (1, leaf 3201), (2, leaf 3220)],
  branch [(0, leaf 3213), (1, leaf 3202), (2, leaf 3214)],
  branch [(0, leaf 3096), (1, leaf 3221), (3, leaf 3222), (128, branch [(0, leaf 2399), (1, leaf 2400)]),
    (130, leaf 3223), (132, leaf 3224), (136, leaf 3225), (144, leaf 3226), (160, branch [(0, leaf 2399),
    (1, leaf 2400)]), (192, branch [(0, leaf 2399), (1, leaf 2400)]), (224, branch [(0, leaf 2399), (1,
    leaf 2400)])],
  branch [(0, leaf 3227), (1, leaf 2975), (3, leaf 2976), (7, leaf 2977), (15, leaf 2978)],
  branch [(0, leaf 3228), (1, leaf 3229), (2, leaf 3230), (3, leaf 3231), (7, leaf 3011), (15, leaf 3232),
    (31, leaf 3233)],
  branch [(0, leaf 3234), (1, leaf 3235), (2, leaf 3236), (3, leaf 3237), (5, leaf 3238), (6, leaf 3239),
    (7, leaf 3240), (32, leaf 3241), (35, leaf 3242), (37, leaf 3243), (38, leaf 3244), (39, leaf 3245),
    (71, leaf 3246), (99, leaf 3247), (101, leaf 3248), (102, leaf 3249), (103, leaf 3250), (167, leaf
    3251), (199, leaf 3252), (227, leaf 3253), (229, leaf 3254), (230, leaf 3255), (231, branch [(0, leaf
    2401), (1, leaf 2402), (2, leaf 2403), (3, leaf 2404), (7, leaf 2405), (39, leaf 2406), (103, leaf
    2407), (231, leaf 2408), (487, branch [(0, leaf 451), (1, leaf 452)]), (495, leaf 2409), (503, leaf
    2410)]), (239, branch [(0, leaf 2411), (1, leaf 2412), (3, leaf 2413)]), (247, branch [(0, leaf 2414),
    (1, leaf 2415), (3, leaf 2416)]), (255, branch [(0, leaf 2411), (1, leaf 2417)])],
  branch [(0, leaf 3256), (1, leaf 3008), (3, leaf 3010), (4, leaf 3257), (7, leaf 3011), (15, leaf
    3012)],
  branch [(0, leaf 3258), (1, leaf 3259), (3, leaf 3260), (5, leaf 3261), (7, leaf 3014), (32, leaf 3262),
    (39, leaf 3015), (103, leaf 3021), (160, leaf 3263), (231, branch [(0, leaf 2418), (1, leaf 2419), (3,
    leaf 2420)]), (239, branch [(0, leaf 2418), (1, leaf 2421)]), (247, leaf 3264)],
  branch [(0, leaf 3265), (1, leaf 3018), (2, leaf 3019), (3, leaf 3266), (11, leaf 2945)],
  branch [(0, leaf 3267), (2, leaf 3268), (128, branch [(0, leaf 2422), (1, leaf 2423), (3, leaf 2424),
    (7, leaf 2425), (15, leaf 2374)]), (129, branch [(0, leaf 2375), (1, leaf 2376)]), (130, branch [(0,
    leaf 2426), (1, leaf 2378)]), (131, branch [(0, leaf 2379), (1, leaf 2380)]), (132, branch [(0, leaf
    2427), (1, leaf 2381)]), (133, branch [(0, leaf 2375), (1, leaf 2382)]), (134, branch [(0, leaf 2428),
    (1, leaf 2378)]), (135, branch [(0, leaf 2429), (1, leaf 2380)]), (136, leaf 3022), (137, leaf 3269),
    (144, leaf 3024), (145, leaf 3270), (160, branch [(0, leaf 2422), (1, leaf 2385)]), (161, branch [(0,
    leaf 2375), (1, leaf 2386)]), (162, branch [(0, leaf 2426), (1, leaf 2378)]), (163, branch [(0, leaf
    2379), (1, leaf 2380)]), (164, branch [(0, leaf 2427), (1, leaf 2381)]), (165, branch [(0, leaf 2375),
    (1, leaf 2382)]), (166, branch [(0, leaf 2428), (1, leaf 2378)]), (167, branch [(0, leaf 2429), (1,
    leaf 2380)]), (192, branch [(0, leaf 2422), (1, leaf 2387)]), (193, branch [(0, leaf 2375), (1, leaf
    2388)]), (194, branch [(0, leaf 2426), (1, leaf 2378)]), (195, branch [(0, leaf 2379), (1, leaf
    2380)]), (196, branch [(0, leaf 2427), (1, leaf 2381)]), (197, branch [(0, leaf 2375), (1, leaf
    2382)]), (198, branch [(0, leaf 2428), (1, leaf 2378)]), (199, branch [(0, leaf 2429), (1, leaf
    2380)]), (224, branch [(0, leaf 2422), (1, leaf 2385)]), (225, branch [(0, leaf 2375), (1, leaf
    2386)]), (226, branch [(0, leaf 2426), (1, leaf 2378)]), (227, branch [(0, leaf 2379), (1, leaf
    2380)]), (228, branch [(0, leaf 2427), (1, leaf 2381)]), (229, branch [(0, leaf 2375), (1, leaf
    2382)]), (230, branch [(0, leaf 2428), (1, leaf 2378)]), (231, branch [(0, leaf 2429), (1, leaf
    2380)])],
  branch [(0, leaf 3073), (1, leaf 3074)],
  branch [(0, leaf 3271), (1, leaf 3272), (3, leaf 3273), (7, leaf 3274), (15, leaf 3275), (31, leaf
    3031)],
  branch [(0, leaf 3276), (1, leaf 3033)],
  branch [(0, leaf 3277), (1, leaf 3055)],
  branch [(0, leaf 3278), (1, leaf 3035)],
  branch [(0, leaf 3279), (1, leaf 3280), (2, leaf 3093), (3, leaf 3281), (7, leaf 3282), (15, leaf 3283),
    (31, leaf 3041)],
  branch [(0, leaf 3284), (1, leaf 3285), (3, leaf 3286), (7, leaf 3287), (15, leaf 3288), (31, leaf
    3053), (32, leaf 3289), (96, leaf 3290), (224, leaf 3291)],
  branch [(0, leaf 3292), (1, leaf 3055), (2, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3083), (2, leaf 3084)],
  branch [(0, leaf 3295), (1, leaf 3086), (3, leaf 3296), (7, leaf 3274), (15, leaf 3089), (32, leaf
    3297), (47, leaf 3090), (96, leaf 3298), (111, leaf 3299), (224, leaf 3300), (239, branch [(0, leaf
    2389), (1, leaf 2390)]), (255, leaf 3031)],
  branch [(0, leaf 3279), (1, leaf 3033), (2, leaf 3093)],
  branch [(0, leaf 3284), (1, leaf 3035), (32, leaf 3289), (96, leaf 3290), (224, leaf 3291)],
  branch [(0, leaf 3301), (32, leaf 3302), (96, leaf 3303), (128, branch [(0, leaf 2430), (1, leaf
    2392)]), (129, leaf 3097), (130, leaf 3104), (131, leaf 3098), (132, leaf 3105), (135, leaf 3099),
    (136, leaf 3106), (143, leaf 3100), (144, leaf 3107), (159, leaf 3101), (160, branch [(0, leaf 2431),
    (1, leaf 2392)]), (191, leaf 3102), (192, branch [(0, leaf 2430), (1, leaf 2392)]), (224, branch [(0,
    leaf 2432), (1, leaf 2392), (2, leaf 2433)]), (255, leaf 3108)],
  branch [(0, leaf 3135), (1, leaf 3136)],
  branch [(0, leaf 3304), (1, leaf 3112)],
  branch [(0, leaf 3305), (1, leaf 3120)],
  branch [(0, leaf 3306), (1, leaf 3110)],
  branch [(0, leaf 3307), (1, leaf 3308), (3, leaf 3309), (7, leaf 3310), (15, leaf 3118)],
  branch [(0, leaf 3311), (1, leaf 3120), (2, leaf 3312)],
  branch [(0, leaf 3313), (1, leaf 3110)],
  branch [(0, leaf 3294), (1, leaf 3140), (2, leaf 3141)],
  branch [(0, leaf 3314), (1, leaf 3112), (2, leaf 3143)],
  branch [(0, leaf 3315), (1, leaf 3110), (2, leaf 3145)],
  branch [(0, leaf 3316), (1, leaf 3317), (3, leaf 3148), (128, branch [(0, leaf 2434), (1, leaf 2394)]),
    (130, leaf 3149), (132, leaf 3150), (136, leaf 3151), (144, leaf 3152), (160, branch [(0, leaf 2434),
    (1, leaf 2394)]), (192, branch [(0, leaf 2434), (1, leaf 2394)]), (224, branch [(0, leaf 2434), (1,
    leaf 2394)])],
  branch [(0, leaf 3177), (1, leaf 3318), (2, leaf 3319)],
  branch [(0, leaf 3177), (1, leaf 3318), (2, leaf 3319)],
  branch [(0, leaf 3320), (1, leaf 3321), (3, leaf 3322), (64, leaf 3323), (192, branch [(0, leaf 2435),
    (1, leaf 2436)]), (194, leaf 3324), (196, leaf 3325), (200, leaf 3326), (208, leaf 3327), (224, branch
    [(0, leaf 2435), (1, leaf 2436)])],
  branch [(0, leaf 3328), (64, leaf 3329), (128, branch [(0, leaf 2437), (1, leaf 2436)]), (129, leaf
    3321), (130, leaf 3324), (131, leaf 3322), (132, leaf 3325), (136, leaf 3326), (144, leaf 3327), (160,
    branch [(0, leaf 2437), (1, leaf 2436)]), (192, branch [(0, leaf 2438), (1, leaf 2436), (2, leaf
    2439)]), (224, branch [(0, leaf 2438), (1, leaf 2436), (2, leaf 2439)])],
  branch [(0, leaf 3330), (1, leaf 3331)],
  branch [(0, leaf 3332), (1, leaf 3178), (32, leaf 3333), (96, leaf 3334), (224, leaf 3335)],
  branch [(0, leaf 3336), (1, leaf 3331), (64, leaf 3337), (192, leaf 3338)],
  branch [(0, leaf 3339), (32, leaf 3340), (64, leaf 3341), (96, leaf 3342), (160, leaf 3343), (192,
    branch [(0, leaf 2440), (1, leaf 2441)]), (193, branch [(0, leaf 2442), (1, leaf 2443)]), (194, branch
    [(0, leaf 2444), (1, leaf 2445)]), (195, branch [(0, leaf 2446), (1, leaf 2447)]), (196, branch [(0,
    leaf 2448), (1, leaf 2449)]), (197, branch [(0, leaf 2442), (1, leaf 2450)]), (198, branch [(0, leaf
    2451), (1, leaf 2445)]), (199, branch [(0, leaf 2452), (1, leaf 2447)]), (200, branch [(0, leaf 2453),
    (1, leaf 2454)]), (201, branch [(0, leaf 2442), (1, leaf 2455)]), (202, branch [(0, leaf 2444), (1,
    leaf 2445)]), (203, branch [(0, leaf 2446), (1, leaf 2447)]), (204, branch [(0, leaf 2448), (1, leaf
    2449)]), (205, branch [(0, leaf 2442), (1, leaf 2450)]), (206, branch [(0, leaf 2456), (1, leaf
    2445)]), (207, branch [(0, leaf 2457), (1, leaf 2447)]), (208, leaf 3344), (209, leaf 3345), (211,
    leaf 3346), (224, branch [(0, leaf 2458), (1, leaf 2459), (2, leaf 2460)]), (225, branch [(0, leaf
    2442), (1, leaf 2461)]), (226, branch [(0, leaf 2444), (1, leaf 2445)]), (227, branch [(0, leaf 2446),
    (1, leaf 2447)]), (228, branch [(0, leaf 2448), (1, leaf 2449)]), (229, branch [(0, leaf 2442), (1,
    leaf 2450)]), (230, branch [(0, leaf 2451), (1, leaf 2445)]), (231, branch [(0, leaf 2452), (1, leaf
    2447)]), (232, branch [(0, leaf 2453), (1, leaf 2454)]), (233, branch [(0, leaf 2442), (1, leaf
    2455)]), (234, branch [(0, leaf 2444), (1, leaf 2445)]), (235, branch [(0, leaf 2446), (1, leaf
    2447)]), (236, branch [(0, leaf 2448), (1, leaf 2449)]), (237, branch [(0, leaf 2442), (1, leaf
    2450)]), (238, branch [(0, leaf 2456), (1, leaf 2445)]), (239, branch [(0, leaf 2462), (64, leaf
    2463)])],
  branch [(0, leaf 3347), (1, leaf 3348), (3, leaf 3349), (7, leaf 3350), (39, leaf 3351), (103, leaf
    3352), (231, leaf 3353)],
  branch [(0, leaf 3354), (64, leaf 3342), (128, branch [(0, leaf 2464), (1, leaf 2465)]), (129, leaf
    3355), (130, leaf 3356), (131, leaf 3194), (132, leaf 3357), (136, leaf 3358), (144, leaf 3344), (160,
    branch [(0, leaf 2464), (1, leaf 2465)]), (192, branch [(0, leaf 2458), (1, leaf 2465), (2, leaf
    2460)]), (224, branch [(0, leaf 2458), (1, leaf 2465), (2, leaf 2460)])],
  branch [(0, leaf 3073), (1, leaf 3359)],
  branch [(0, leaf 3294), (1, leaf 3216), (2, leaf 3084)],
  branch [(0, leaf 3360), (1, leaf 3359), (64, leaf 3361), (192, leaf 3362)],
  branch [(0, leaf 3297), (1, leaf 3363), (64, leaf 3298), (192, leaf 3300)],
  branch [(0, leaf 3364), (1, leaf 3365), (3, leaf 3366), (64, leaf 3367), (192, branch [(0, leaf 2466),
    (1, leaf 2467)]), (194, leaf 3368), (196, leaf 3369), (200, leaf 3370), (208, leaf 3371), (224, branch
    [(0, leaf 2466), (1, leaf 2467)])],
  branch [(0, leaf 3289), (1, leaf 3372), (64, leaf 3290), (192, leaf 3291)],
  branch [(0, leaf 3373), (64, leaf 3374), (128, branch [(0, leaf 2431), (1, leaf 2468)]), (129, leaf
    3375), (130, leaf 3376), (131, leaf 3222), (132, leaf 3369), (136, leaf 3377), (144, leaf 3378), (160,
    branch [(0, leaf 2431), (1, leaf 2468)]), (192, branch [(0, leaf 2432), (1, leaf 2468), (2, leaf
    2469)]), (224, branch [(0, leaf 2432), (1, leaf 2468), (2, leaf 2469)])],
  branch [(0, leaf 3333), (1, leaf 3379), (64, leaf 3334), (192, leaf 3335)],
  branch [(0, branch [(0, leaf 2470), (1, leaf 2471)]), (1, leaf 3380), (2, leaf 3381), (4, leaf 3382),
    (8, leaf 3383), (16, leaf 3384), (32, branch [(0, leaf 2470), (1, leaf 2471)]), (64, branch [(0, leaf
    2472), (1, leaf 2473), (2, leaf 2474)]), (65, leaf 3385), (66, leaf 3386), (68, leaf 3387), (72, leaf
    3388), (80, leaf 3389), (96, branch [(0, leaf 2472), (1, leaf 2473), (2, leaf 2474)]), (128, branch
    [(0, leaf 2475), (1, leaf 2471), (2, leaf 2476)]), (160, branch [(0, leaf 2475), (1, leaf 2471), (2,
    leaf 2476)]), (192, branch [(0, leaf 2477), (1, leaf 2478), (3, leaf 2479), (64, leaf 2480), (192,
    branch [(0, leaf 453), (1, leaf 454)]), (194, leaf 2481), (196, leaf 2482), (200, leaf 2483), (208,
    leaf 2484), (224, branch [(0, leaf 453), (1, leaf 454)]), (448, leaf 2485)]), (193, leaf 3390), (194,
    leaf 3391), (196, leaf 3392), (200, leaf 3393), (208, leaf 3394), (224, branch [(0, leaf 2477), (1,
    leaf 2478), (3, leaf 2479), (64, leaf 2480), (192, branch [(0, leaf 453), (1, leaf 454)]), (194, leaf
    2481), (196, leaf 2482), (200, leaf 2483), (208, leaf 2484), (224, branch [(0, leaf 453), (1, leaf
    454)]), (448, leaf 2485)])],
  branch [(0, leaf 3395), (1, leaf 3396), (3, leaf 3397), (7, leaf 3398), (15, leaf 3399), (31, leaf
    3400)],
  branch [(0, leaf 3401), (1, leaf 3402)],
  branch [(0, leaf 3403), (1, leaf 3404)],
  branch [(0, leaf 3405), (1, leaf 3406), (3, leaf 3407), (7, leaf 3408), (15, leaf 3409), (31, leaf
    3400)],
  branch [(0, leaf 3410), (1, leaf 3411), (3, leaf 3412), (7, leaf 3413), (15, leaf 3414), (31, leaf
    3415), (32, leaf 3416), (96, leaf 3417), (224, leaf 3418)],
  branch [(0, leaf 3418), (1, leaf 3419)],
  branch [(0, leaf 3420), (1, leaf 3421), (2, leaf 3422)],
  branch [(0, leaf 3423), (1, leaf 3424), (3, leaf 3425), (7, leaf 3413), (15, leaf 3426), (32, leaf
    3427), (47, leaf 3428), (96, leaf 3429), (111, leaf 3430), (224, leaf 3431), (239, branch [(0, leaf
    2486), (1, leaf 2487)]), (255, leaf 3400)],
  branch [(0, leaf 3410), (1, leaf 3402), (32, leaf 3416), (96, leaf 3417), (224, leaf 3418)],
  branch [(0, leaf 3432), (32, leaf 3433), (96, leaf 3434), (128, branch [(0, leaf 2488), (1, leaf
    2489)]), (129, leaf 3435), (130, leaf 3436), (131, leaf 3437), (132, leaf 3438), (136, leaf 3439),
    (144, leaf 3440), (160, branch [(0, leaf 2490), (1, leaf 2489)]), (192, branch [(0, leaf 2488), (1,
    leaf 2489)]), (224, branch [(0, leaf 2491), (1, leaf 2489), (2, leaf 2492)])],
  branch [(0, leaf 3441), (1, leaf 3442), (2, leaf 3443)],
  branch [(0, leaf 3444), (1, leaf 3445)],
  branch [(0, leaf 3405), (1, leaf 3446)],
  branch [(0, leaf 3447), (1, leaf 3448)],
  branch [(0, leaf 3441), (1, leaf 3442), (2, leaf 3443)],
  branch [(0, leaf 3449), (1, leaf 3448), (4, leaf 3450)],
  branch [(0, leaf 3451), (1, leaf 3442)],
  branch [(0, leaf 3452), (1, leaf 3453)],
  branch [(0, leaf 3420), (1, leaf 3454), (2, leaf 3422)],
  branch [(0, leaf 3455), (1, leaf 3446), (4, leaf 3456)],
  branch [(0, leaf 3441), (1, leaf 3442), (2, leaf 3443)],
  branch [(0, leaf 3457), (1, leaf 3458), (3, leaf 3459), (7, leaf 3460), (128, branch [(0, leaf 2493),
    (1, leaf 2494)]), (130, leaf 3461), (132, leaf 3462), (136, leaf 3463), (144, leaf 3464), (160, branch
    [(0, leaf 2493), (1, leaf 2494)]), (192, branch [(0, leaf 2493), (1, leaf 2494)]), (224, branch [(0,
    leaf 2493), (1, leaf 2494)])],
  branch [(0, leaf 3420), (1, leaf 3465), (2, leaf 3422)],
  branch [(0, leaf 3405), (1, leaf 3466)],
  branch [(0, leaf 3447), (1, leaf 3467)],
  branch [(0, leaf 3420), (1, leaf 3465), (2, leaf 3422)],
  branch [(0, leaf 3468), (1, leaf 3469), (3, leaf 3470), (64, leaf 3471), (192, branch [(0, leaf 2495),
    (1, leaf 2496)]), (194, leaf 3472), (196, leaf 3473), (200, leaf 3474), (208, leaf 3475), (224, branch
    [(0, leaf 2495), (1, leaf 2496)])],
  branch [(0, leaf 3433), (64, leaf 3434), (128, branch [(0, leaf 2490), (1, leaf 2496)]), (129, leaf
    3469), (130, leaf 3472), (131, leaf 3470), (132, leaf 3473), (136, leaf 3474), (144, leaf 3475), (160,
    branch [(0, leaf 2490), (1, leaf 2496)]), (192, branch [(0, leaf 2491), (1, leaf 2496), (2, leaf
    2497)]), (224, branch [(0, leaf 2491), (1, leaf 2496), (2, leaf 2497)])]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 768) (leaf 0))

private theorem checked768_772 (i : Nat) (hl : 768 ≤ i) (hh : i < 772) :
    checkRoot i = true :=
  checkBlock_sound (start := 768) (count := 4) rfl i hl hh
private theorem checked772_776 (i : Nat) (hl : 772 ≤ i) (hh : i < 776) :
    checkRoot i = true :=
  checkBlock_sound (start := 772) (count := 4) rfl i hl hh
private theorem checked768_776 (i : Nat) (hl : 768 ≤ i) (hh : i < 776) :
    checkRoot i = true :=
  replay_split checked768_772 checked772_776 i hl hh
private theorem checked776_780 (i : Nat) (hl : 776 ≤ i) (hh : i < 780) :
    checkRoot i = true :=
  checkBlock_sound (start := 776) (count := 4) rfl i hl hh
private theorem checked780_784 (i : Nat) (hl : 780 ≤ i) (hh : i < 784) :
    checkRoot i = true :=
  checkBlock_sound (start := 780) (count := 4) rfl i hl hh
private theorem checked776_784 (i : Nat) (hl : 776 ≤ i) (hh : i < 784) :
    checkRoot i = true :=
  replay_split checked776_780 checked780_784 i hl hh
private theorem checked768_784 (i : Nat) (hl : 768 ≤ i) (hh : i < 784) :
    checkRoot i = true :=
  replay_split checked768_776 checked776_784 i hl hh
private theorem checked784_788 (i : Nat) (hl : 784 ≤ i) (hh : i < 788) :
    checkRoot i = true :=
  checkBlock_sound (start := 784) (count := 4) rfl i hl hh
private theorem checked788_792 (i : Nat) (hl : 788 ≤ i) (hh : i < 792) :
    checkRoot i = true :=
  checkBlock_sound (start := 788) (count := 4) rfl i hl hh
private theorem checked784_792 (i : Nat) (hl : 784 ≤ i) (hh : i < 792) :
    checkRoot i = true :=
  replay_split checked784_788 checked788_792 i hl hh
private theorem checked792_796 (i : Nat) (hl : 792 ≤ i) (hh : i < 796) :
    checkRoot i = true :=
  checkBlock_sound (start := 792) (count := 4) rfl i hl hh
private theorem checked796_800 (i : Nat) (hl : 796 ≤ i) (hh : i < 800) :
    checkRoot i = true :=
  checkBlock_sound (start := 796) (count := 4) rfl i hl hh
private theorem checked792_800 (i : Nat) (hl : 792 ≤ i) (hh : i < 800) :
    checkRoot i = true :=
  replay_split checked792_796 checked796_800 i hl hh
private theorem checked784_800 (i : Nat) (hl : 784 ≤ i) (hh : i < 800) :
    checkRoot i = true :=
  replay_split checked784_792 checked792_800 i hl hh
private theorem checked768_800 (i : Nat) (hl : 768 ≤ i) (hh : i < 800) :
    checkRoot i = true :=
  replay_split checked768_784 checked784_800 i hl hh
private theorem checked800_804 (i : Nat) (hl : 800 ≤ i) (hh : i < 804) :
    checkRoot i = true :=
  checkBlock_sound (start := 800) (count := 4) rfl i hl hh
private theorem checked804_808 (i : Nat) (hl : 804 ≤ i) (hh : i < 808) :
    checkRoot i = true :=
  checkBlock_sound (start := 804) (count := 4) rfl i hl hh
private theorem checked800_808 (i : Nat) (hl : 800 ≤ i) (hh : i < 808) :
    checkRoot i = true :=
  replay_split checked800_804 checked804_808 i hl hh
private theorem checked808_812 (i : Nat) (hl : 808 ≤ i) (hh : i < 812) :
    checkRoot i = true :=
  checkBlock_sound (start := 808) (count := 4) rfl i hl hh
private theorem checked812_816 (i : Nat) (hl : 812 ≤ i) (hh : i < 816) :
    checkRoot i = true :=
  checkBlock_sound (start := 812) (count := 4) rfl i hl hh
private theorem checked808_816 (i : Nat) (hl : 808 ≤ i) (hh : i < 816) :
    checkRoot i = true :=
  replay_split checked808_812 checked812_816 i hl hh
private theorem checked800_816 (i : Nat) (hl : 800 ≤ i) (hh : i < 816) :
    checkRoot i = true :=
  replay_split checked800_808 checked808_816 i hl hh
private theorem checked816_820 (i : Nat) (hl : 816 ≤ i) (hh : i < 820) :
    checkRoot i = true :=
  checkBlock_sound (start := 816) (count := 4) rfl i hl hh
private theorem checked820_824 (i : Nat) (hl : 820 ≤ i) (hh : i < 824) :
    checkRoot i = true :=
  checkBlock_sound (start := 820) (count := 4) rfl i hl hh
private theorem checked816_824 (i : Nat) (hl : 816 ≤ i) (hh : i < 824) :
    checkRoot i = true :=
  replay_split checked816_820 checked820_824 i hl hh
private theorem checked824_828 (i : Nat) (hl : 824 ≤ i) (hh : i < 828) :
    checkRoot i = true :=
  checkBlock_sound (start := 824) (count := 4) rfl i hl hh
private theorem checked828_832 (i : Nat) (hl : 828 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  checkBlock_sound (start := 828) (count := 4) rfl i hl hh
private theorem checked824_832 (i : Nat) (hl : 824 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  replay_split checked824_828 checked828_832 i hl hh
private theorem checked816_832 (i : Nat) (hl : 816 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  replay_split checked816_824 checked824_832 i hl hh
private theorem checked800_832 (i : Nat) (hl : 800 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  replay_split checked800_816 checked816_832 i hl hh
private theorem checked768_832 (i : Nat) (hl : 768 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  replay_split checked768_800 checked800_832 i hl hh
private theorem checked832_836 (i : Nat) (hl : 832 ≤ i) (hh : i < 836) :
    checkRoot i = true :=
  checkBlock_sound (start := 832) (count := 4) rfl i hl hh
private theorem checked836_840 (i : Nat) (hl : 836 ≤ i) (hh : i < 840) :
    checkRoot i = true :=
  checkBlock_sound (start := 836) (count := 4) rfl i hl hh
private theorem checked832_840 (i : Nat) (hl : 832 ≤ i) (hh : i < 840) :
    checkRoot i = true :=
  replay_split checked832_836 checked836_840 i hl hh
private theorem checked840_844 (i : Nat) (hl : 840 ≤ i) (hh : i < 844) :
    checkRoot i = true :=
  checkBlock_sound (start := 840) (count := 4) rfl i hl hh
private theorem checked844_848 (i : Nat) (hl : 844 ≤ i) (hh : i < 848) :
    checkRoot i = true :=
  checkBlock_sound (start := 844) (count := 4) rfl i hl hh
private theorem checked840_848 (i : Nat) (hl : 840 ≤ i) (hh : i < 848) :
    checkRoot i = true :=
  replay_split checked840_844 checked844_848 i hl hh
private theorem checked832_848 (i : Nat) (hl : 832 ≤ i) (hh : i < 848) :
    checkRoot i = true :=
  replay_split checked832_840 checked840_848 i hl hh
private theorem checked848_852 (i : Nat) (hl : 848 ≤ i) (hh : i < 852) :
    checkRoot i = true :=
  checkBlock_sound (start := 848) (count := 4) rfl i hl hh
private theorem checked852_856 (i : Nat) (hl : 852 ≤ i) (hh : i < 856) :
    checkRoot i = true :=
  checkBlock_sound (start := 852) (count := 4) rfl i hl hh
private theorem checked848_856 (i : Nat) (hl : 848 ≤ i) (hh : i < 856) :
    checkRoot i = true :=
  replay_split checked848_852 checked852_856 i hl hh
private theorem checked856_860 (i : Nat) (hl : 856 ≤ i) (hh : i < 860) :
    checkRoot i = true :=
  checkBlock_sound (start := 856) (count := 4) rfl i hl hh
private theorem checked860_864 (i : Nat) (hl : 860 ≤ i) (hh : i < 864) :
    checkRoot i = true :=
  checkBlock_sound (start := 860) (count := 4) rfl i hl hh
private theorem checked856_864 (i : Nat) (hl : 856 ≤ i) (hh : i < 864) :
    checkRoot i = true :=
  replay_split checked856_860 checked860_864 i hl hh
private theorem checked848_864 (i : Nat) (hl : 848 ≤ i) (hh : i < 864) :
    checkRoot i = true :=
  replay_split checked848_856 checked856_864 i hl hh
private theorem checked832_864 (i : Nat) (hl : 832 ≤ i) (hh : i < 864) :
    checkRoot i = true :=
  replay_split checked832_848 checked848_864 i hl hh
private theorem checked864_868 (i : Nat) (hl : 864 ≤ i) (hh : i < 868) :
    checkRoot i = true :=
  checkBlock_sound (start := 864) (count := 4) rfl i hl hh
private theorem checked868_872 (i : Nat) (hl : 868 ≤ i) (hh : i < 872) :
    checkRoot i = true :=
  checkBlock_sound (start := 868) (count := 4) rfl i hl hh
private theorem checked864_872 (i : Nat) (hl : 864 ≤ i) (hh : i < 872) :
    checkRoot i = true :=
  replay_split checked864_868 checked868_872 i hl hh
private theorem checked872_876 (i : Nat) (hl : 872 ≤ i) (hh : i < 876) :
    checkRoot i = true :=
  checkBlock_sound (start := 872) (count := 4) rfl i hl hh
private theorem checked876_880 (i : Nat) (hl : 876 ≤ i) (hh : i < 880) :
    checkRoot i = true :=
  checkBlock_sound (start := 876) (count := 4) rfl i hl hh
private theorem checked872_880 (i : Nat) (hl : 872 ≤ i) (hh : i < 880) :
    checkRoot i = true :=
  replay_split checked872_876 checked876_880 i hl hh
private theorem checked864_880 (i : Nat) (hl : 864 ≤ i) (hh : i < 880) :
    checkRoot i = true :=
  replay_split checked864_872 checked872_880 i hl hh
private theorem checked880_884 (i : Nat) (hl : 880 ≤ i) (hh : i < 884) :
    checkRoot i = true :=
  checkBlock_sound (start := 880) (count := 4) rfl i hl hh
private theorem checked884_888 (i : Nat) (hl : 884 ≤ i) (hh : i < 888) :
    checkRoot i = true :=
  checkBlock_sound (start := 884) (count := 4) rfl i hl hh
private theorem checked880_888 (i : Nat) (hl : 880 ≤ i) (hh : i < 888) :
    checkRoot i = true :=
  replay_split checked880_884 checked884_888 i hl hh
private theorem checked888_892 (i : Nat) (hl : 888 ≤ i) (hh : i < 892) :
    checkRoot i = true :=
  checkBlock_sound (start := 888) (count := 4) rfl i hl hh
private theorem checked892_896 (i : Nat) (hl : 892 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  checkBlock_sound (start := 892) (count := 4) rfl i hl hh
private theorem checked888_896 (i : Nat) (hl : 888 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked888_892 checked892_896 i hl hh
private theorem checked880_896 (i : Nat) (hl : 880 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked880_888 checked888_896 i hl hh
private theorem checked864_896 (i : Nat) (hl : 864 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked864_880 checked880_896 i hl hh
private theorem checked832_896 (i : Nat) (hl : 832 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked832_864 checked864_896 i hl hh
private theorem checked768_896 (i : Nat) (hl : 768 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked768_832 checked832_896 i hl hh

theorem covered (i : Nat) (hl : 768 ≤ i)
    (hh : i < 896) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked768_896 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0768
