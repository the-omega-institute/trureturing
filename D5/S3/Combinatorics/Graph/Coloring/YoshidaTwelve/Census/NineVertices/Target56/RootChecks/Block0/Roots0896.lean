/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0896
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0896.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0896

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3476), (1, leaf 3477), (32, leaf 3478), (160, leaf 3479)],
  branch [(0, leaf 3480), (32, leaf 3481), (64, leaf 3482), (96, branch [(0, leaf 2498), (1, leaf 2499),
    (2, leaf 2500)]), (97, branch [(0, leaf 2501), (1, leaf 2502)]), (98, branch [(0, leaf 2503), (1, leaf
    2504)]), (99, branch [(0, leaf 2501), (1, leaf 2505)]), (100, branch [(0, leaf 2506), (1, leaf
    2507)]), (101, branch [(0, leaf 2501), (1, leaf 2508)]), (102, branch [(0, leaf 2503), (1, leaf
    2509)]), (103, branch [(0, leaf 2501), (1, leaf 2505)]), (104, branch [(0, leaf 2510), (1, leaf
    2511)]), (105, branch [(0, leaf 2501), (1, leaf 2512)]), (106, branch [(0, leaf 2503), (1, leaf
    2513)]), (107, branch [(0, leaf 2501), (1, leaf 2505)]), (108, branch [(0, leaf 2506), (1, leaf
    2514)]), (109, branch [(0, leaf 2501), (1, leaf 2508)]), (110, branch [(0, leaf 2503), (1, leaf
    2509)]), (111, branch [(0, leaf 2501), (1, leaf 2505)]), (112, leaf 3483), (128, leaf 3484), (160,
    branch [(0, leaf 2515), (1, leaf 2516), (2, leaf 2517)]), (161, branch [(0, leaf 2518), (1, leaf
    2502)]), (162, branch [(0, leaf 2519), (1, leaf 2520)]), (163, branch [(0, leaf 2518), (1, leaf
    2505)]), (164, branch [(0, leaf 2521), (1, leaf 2522)]), (165, branch [(0, leaf 2518), (1, leaf
    2508)]), (166, branch [(0, leaf 2519), (1, leaf 2509)]), (167, branch [(0, leaf 2518), (1, leaf
    2505)]), (168, branch [(0, leaf 2523), (1, leaf 2524)]), (169, branch [(0, leaf 2518), (1, leaf
    2512)]), (170, branch [(0, leaf 2519), (1, leaf 2513)]), (171, branch [(0, leaf 2518), (1, leaf
    2505)]), (172, branch [(0, leaf 2521), (1, leaf 2514)]), (173, branch [(0, leaf 2518), (1, leaf
    2508)]), (174, branch [(0, leaf 2519), (1, leaf 2509)]), (175, branch [(0, leaf 2518), (1, leaf
    2505)]), (176, leaf 3485), (192, branch [(0, leaf 2525), (1, leaf 2526), (2, leaf 2527)]), (193,
    branch [(0, leaf 2528), (1, leaf 2529)]), (194, branch [(0, leaf 2530), (1, leaf 2531)]), (195, branch
    [(0, leaf 2528), (1, leaf 2505)]), (196, branch [(0, leaf 2532), (1, leaf 2533)]), (197, branch [(0,
    leaf 2528), (1, leaf 2508)]), (198, branch [(0, leaf 2530), (1, leaf 2509)]), (199, branch [(0, leaf
    2528), (1, leaf 2505)]), (200, branch [(0, leaf 2534), (1, leaf 2535)]), (201, branch [(0, leaf 2528),
    (1, leaf 2512)]), (202, branch [(0, leaf 2530), (1, leaf 2513)]), (203, branch [(0, leaf 2528), (1,
    leaf 2505)]), (204, branch [(0, leaf 2532), (1, leaf 2514)]), (205, branch [(0, leaf 2528), (1, leaf
    2508)]), (206, branch [(0, leaf 2530), (1, leaf 2509)]), (207, branch [(0, leaf 2528), (1, leaf
    2505)]), (208, leaf 3486), (224, branch [(0, leaf 2536), (1, leaf 2537), (3, leaf 2538), (32, leaf
    2539), (96, leaf 2540), (224, branch [(0, leaf 455), (1, leaf 456)]), (226, leaf 2541), (228, leaf
    2542), (232, leaf 2543), (240, leaf 2544), (480, leaf 2545)]), (225, branch [(0, leaf 2546), (32, leaf
    2547), (33, leaf 2502)]), (226, branch [(0, leaf 2548), (32, leaf 2549), (33, leaf 2550), (35, leaf
    2551)]), (227, branch [(0, leaf 2552), (32, leaf 2553)]), (228, branch [(0, leaf 2554), (32, leaf
    2555), (33, leaf 2556), (35, leaf 2557)]), (229, branch [(0, leaf 2546), (32, leaf 2558)]), (230,
    branch [(0, leaf 2548), (32, leaf 2559)]), (231, branch [(0, leaf 2560), (32, leaf 2553)]), (232,
    branch [(0, leaf 2561), (32, leaf 2562), (33, leaf 2563), (35, leaf 2564)]), (233, branch [(0, leaf
    2546), (32, leaf 2565)]), (234, branch [(0, leaf 2548), (32, leaf 2566)]), (235, branch [(0, leaf
    2552), (32, leaf 2553)]), (236, branch [(0, leaf 2554), (32, leaf 2567)]), (237, branch [(0, leaf
    2546), (32, leaf 2558)]), (238, branch [(0, leaf 2548), (32, leaf 2559)]), (239, branch [(0, leaf
    2568), (32, leaf 2553), (64, leaf 2569)]), (240, leaf 3487)],
  branch [(0, leaf 3488), (32, leaf 3489), (64, leaf 3490), (96, branch [(0, leaf 2570), (1, leaf 2571)]),
    (97, leaf 3491), (98, leaf 3492), (99, leaf 3437), (100, leaf 3493), (104, leaf 3494), (112, leaf
    3495), (160, leaf 3496), (192, leaf 3497), (224, branch [(0, leaf 2572), (1, leaf 2571), (2, leaf
    2573)])],
  branch [(0, leaf 3482), (32, leaf 3481), (96, branch [(0, leaf 2498), (1, leaf 2574), (2, leaf 2500)]),
    (97, leaf 3498), (98, leaf 3499), (100, leaf 3500), (104, leaf 3501), (112, leaf 3483), (128, branch
    [(0, leaf 2575), (1, leaf 2576)]), (129, leaf 3502), (130, leaf 3503), (132, leaf 3504), (136, leaf
    3505), (144, leaf 3486), (160, branch [(0, leaf 2515), (1, leaf 2577), (2, leaf 2517)]), (161, leaf
    3506), (162, leaf 3507), (164, leaf 3508), (168, leaf 3509), (176, leaf 3485), (192, branch [(0, leaf
    2525), (1, leaf 2576), (2, leaf 2527)]), (224, branch [(0, leaf 2536), (1, leaf 2578), (3, leaf 2579),
    (32, leaf 2539), (96, leaf 2540), (224, branch [(0, leaf 455), (1, leaf 457)]), (226, leaf 2580),
    (228, leaf 2581), (232, leaf 2582), (240, leaf 2544), (480, leaf 2545)]), (225, leaf 3510), (226, leaf
    3511), (228, leaf 3512), (232, leaf 3513), (240, leaf 3487)],
  branch [(0, leaf 3514), (1, leaf 3515), (32, leaf 3516), (160, leaf 3517)],
  branch [(0, leaf 3518), (1, leaf 3519)],
  branch [(0, leaf 3520), (128, branch [(0, leaf 2583), (1, leaf 2584), (2, leaf 2585)]), (129, leaf
    3521), (130, leaf 3522), (131, leaf 3523), (132, leaf 3524), (135, leaf 3460), (136, leaf 3525), (144,
    leaf 3526), (160, branch [(0, leaf 2586), (1, leaf 2584), (2, leaf 2585)]), (192, branch [(0, leaf
    2583), (1, leaf 2584), (2, leaf 2585)]), (224, branch [(0, leaf 2587), (1, leaf 2584), (32, leaf
    2588), (96, leaf 2589), (224, leaf 2590)])],
  branch [(0, branch [(0, leaf 2591), (1, leaf 2592), (2, leaf 2517)]), (1, leaf 3527), (2, leaf 3528),
    (4, leaf 3529), (8, leaf 3530), (16, leaf 3485), (32, branch [(0, leaf 2593), (1, leaf 2592), (2, leaf
    2517)]), (64, branch [(0, leaf 2594), (1, leaf 2595), (2, leaf 2500)]), (65, leaf 3531), (66, leaf
    3532), (68, leaf 3533), (72, leaf 3534), (80, leaf 3483), (96, branch [(0, leaf 2596), (1, leaf 2595),
    (32, leaf 2597), (96, leaf 2598), (224, leaf 2599)]), (128, branch [(0, leaf 2591), (1, leaf 2592),
    (2, leaf 2517)]), (160, branch [(0, leaf 2600), (1, leaf 2592), (32, leaf 2601), (96, leaf 2602),
    (224, leaf 2603)]), (192, branch [(0, leaf 2604), (1, leaf 2605), (3, leaf 2606), (64, leaf 2607),
    (192, branch [(0, leaf 458), (1, leaf 459)]), (194, leaf 2608), (196, leaf 2609), (200, leaf 2610),
    (208, leaf 2544), (224, branch [(0, leaf 458), (1, leaf 459)]), (448, leaf 2545)]), (193, leaf 3535),
    (194, leaf 3536), (196, leaf 3537), (200, leaf 3538), (208, leaf 3487), (224, branch [(0, leaf 2611),
    (32, leaf 2612), (64, leaf 2613), (96, leaf 2614), (160, leaf 2615), (192, branch [(0, leaf 460), (1,
    leaf 459)]), (193, leaf 2605), (194, leaf 2608), (195, leaf 2606), (196, leaf 2609), (200, leaf 2610),
    (208, leaf 2544), (224, branch [(0, leaf 461), (1, leaf 459), (2, leaf 462)]), (448, leaf 2545)])],
  branch [(0, leaf 3539), (1, leaf 3540), (3, leaf 3541), (32, leaf 3542), (96, leaf 3543), (224, branch
    [(0, leaf 2495), (1, leaf 2616)]), (226, leaf 3544), (228, leaf 3545), (232, leaf 3546), (240, leaf
    3547)],
  branch [(0, leaf 3539), (1, leaf 3540), (3, leaf 3541), (32, leaf 3548), (160, branch [(0, leaf 2617),
    (1, leaf 2616)]), (162, leaf 3544), (164, leaf 3545), (168, leaf 3546), (176, leaf 3547), (224, branch
    [(0, leaf 2617), (1, leaf 2616)])],
  branch [(0, leaf 3549), (1, leaf 3550)],
  branch [(0, leaf 3551), (128, branch [(0, leaf 2618), (1, leaf 2616), (2, leaf 2619)]), (129, leaf
    3540), (130, leaf 3544), (131, leaf 3541), (132, leaf 3545), (136, leaf 3546), (144, leaf 3547), (160,
    branch [(0, leaf 2620), (1, leaf 2616), (2, leaf 2619)]), (192, branch [(0, leaf 2618), (1, leaf
    2616), (2, leaf 2619)]), (224, branch [(0, leaf 2621), (1, leaf 2616), (32, leaf 2622), (96, leaf
    2623), (224, leaf 2624)])],
  branch [(0, branch [(0, leaf 2625), (1, leaf 2626), (3, leaf 2627), (32, leaf 2628), (96, leaf 2629),
    (224, branch [(0, leaf 463), (1, leaf 464)]), (226, leaf 2630), (228, leaf 2631), (232, leaf 2632),
    (240, leaf 2633), (480, leaf 2634)]), (1, leaf 3552), (2, leaf 3553), (3, leaf 3554), (4, leaf 3555),
    (8, leaf 3556), (16, leaf 3557), (32, branch [(0, leaf 2635), (1, leaf 2636), (3, leaf 2627), (32,
    leaf 2637), (96, leaf 2638), (224, branch [(0, leaf 465), (1, leaf 466)]), (226, leaf 2639), (228,
    leaf 2640), (232, leaf 2641), (240, leaf 2642), (480, leaf 2643)]), (64, branch [(0, leaf 2644), (1,
    leaf 2626), (3, leaf 2627), (32, leaf 2645), (96, leaf 2646), (224, branch [(0, leaf 467), (1, leaf
    464)]), (226, leaf 2630), (228, leaf 2631), (232, leaf 2632), (240, leaf 2633), (480, leaf 2634)]),
    (96, branch [(0, leaf 2647), (32, leaf 2648), (64, leaf 2649), (96, branch [(0, leaf 468), (1, leaf
    469)]), (97, leaf 2650), (98, leaf 2651), (99, leaf 2627), (100, leaf 2652), (104, leaf 2653), (112,
    leaf 2654), (160, leaf 2655), (192, leaf 2656), (224, branch [(0, leaf 470), (1, leaf 469), (2, leaf
    471)]), (352, leaf 2657)]), (128, branch [(0, leaf 2625), (1, leaf 2626), (3, leaf 2627), (32, leaf
    2628), (96, leaf 2629), (224, branch [(0, leaf 463), (1, leaf 464)]), (226, leaf 2630), (228, leaf
    2631), (232, leaf 2632), (240, leaf 2633), (480, leaf 2634)]), (160, branch [(0, leaf 2658), (32, leaf
    2659), (64, leaf 2660), (96, leaf 2661), (160, branch [(0, leaf 472), (1, leaf 466)]), (161, leaf
    2636), (162, leaf 2639), (163, leaf 2627), (164, leaf 2640), (168, leaf 2641), (176, leaf 2642), (192,
    leaf 2662), (224, branch [(0, leaf 473), (1, leaf 466), (2, leaf 474)]), (416, leaf 2643)]), (192,
    branch [(0, leaf 2663), (32, leaf 2664), (64, leaf 2665), (96, leaf 2666), (160, leaf 2667), (192,
    branch [(0, leaf 475), (1, leaf 464)]), (193, leaf 2626), (194, leaf 2630), (195, leaf 2627), (196,
    leaf 2631), (200, leaf 2632), (208, leaf 2633), (224, branch [(0, leaf 476), (1, leaf 464), (2, leaf
    477)]), (448, leaf 2634)]), (224, branch [(0, branch [(0, leaf 478), (1, leaf 479)]), (1, leaf 2668),
    (2, leaf 2669), (4, leaf 2670), (8, leaf 2671), (16, leaf 2672), (32, branch [(0, leaf 480), (1, leaf
    481)]), (33, leaf 2673), (34, leaf 2674), (36, leaf 2675), (40, leaf 2676), (48, leaf 2677), (64,
    branch [(0, leaf 482), (1, leaf 479)]), (96, branch [(0, leaf 483), (1, leaf 484), (2, leaf 485)]),
    (97, leaf 2678), (98, leaf 2679), (100, leaf 2680), (104, leaf 2681), (112, leaf 2682), (128, branch
    [(0, leaf 478), (1, leaf 479)]), (160, branch [(0, leaf 486), (1, leaf 481), (2, leaf 487)]), (192,
    branch [(0, leaf 488), (1, leaf 479), (2, leaf 489)]), (224, branch [(0, leaf 490), (1, leaf 491), (3,
    leaf 492), (32, leaf 493), (96, leaf 494), (224, branch [(0, leaf 15), (1, leaf 16)]), (226, leaf
    495), (228, leaf 496), (232, leaf 497), (240, leaf 498), (480, leaf 499), (736, leaf 500)]), (225,
    leaf 2683), (226, leaf 2684), (228, leaf 2685), (232, leaf 2686), (240, leaf 2687), (256, leaf 2688),
    (288, leaf 2689), (352, leaf 2690), (480, leaf 2691)])],
  branch [(0, leaf 3558), (1, leaf 3559), (3, leaf 3560)],
  branch [(0, leaf 3561), (1, leaf 3562), (3, leaf 3563), (7, leaf 3564), (15, leaf 3565)],
  branch [(0, leaf 3566), (1, leaf 3567), (3, leaf 3568)],
  branch [(0, leaf 3566), (1, leaf 3567), (3, leaf 3569), (7, leaf 3570), (15, leaf 3571)],
  branch [(0, leaf 3572), (1, leaf 3573), (3, leaf 3574), (7, leaf 3575), (15, leaf 3576)],
  branch [(0, leaf 3577), (1, leaf 3578), (3, leaf 3579)],
  branch [(0, leaf 3561), (1, leaf 3562), (3, leaf 3563), (7, leaf 3564), (15, leaf 3565)],
  branch [(0, leaf 3566), (1, leaf 3580)],
  branch [(0, leaf 3581), (1, leaf 3582), (3, leaf 3583)],
  branch [(0, leaf 3584), (1, leaf 3585), (3, leaf 3586), (7, leaf 3587), (15, leaf 3576)],
  branch [(0, leaf 3577), (1, leaf 3588)],
  branch [(0, leaf 3561), (1, leaf 3562), (3, leaf 3563), (7, leaf 3564), (15, leaf 3565)],
  branch [(0, leaf 3589), (1, leaf 3590)],
  branch [(0, leaf 3591), (1, leaf 3592), (3, leaf 3593), (7, leaf 3594), (15, leaf 3576)],
  branch [(0, leaf 3577), (1, leaf 3588)],
  branch [(0, leaf 3595), (1, leaf 3596)],
  branch [(0, leaf 3597), (1, leaf 3598), (2, leaf 3599), (3, leaf 3600), (7, leaf 3601), (23, leaf 3602),
    (55, leaf 3603), (119, leaf 3604), (247, branch [(0, leaf 2692), (1, leaf 2693)]), (255, leaf 3576)],
  branch [(0, leaf 3605), (128, branch [(0, leaf 2694), (1, leaf 2695)]), (129, leaf 3606), (130, leaf
    3607), (131, leaf 3608), (132, leaf 3609), (135, leaf 3610), (136, leaf 3611), (143, leaf 3612), (144,
    leaf 3613), (159, leaf 3614), (160, leaf 3615), (191, leaf 3616), (192, leaf 3617), (255, leaf 3618)],
  branch [(0, leaf 3619), (1, leaf 3620), (3, leaf 3621), (7, leaf 3622), (15, leaf 3623)],
  branch [(0, leaf 3624), (1, leaf 3625), (3, leaf 3626)],
  branch [(0, leaf 3627), (1, leaf 3628), (3, leaf 3629), (7, leaf 3630), (15, leaf 3623)],
  branch [(0, leaf 3624), (1, leaf 3625), (3, leaf 3631), (7, leaf 3632), (15, leaf 3633)],
  branch [(0, leaf 3634), (1, leaf 3635), (3, leaf 3636), (7, leaf 3637), (15, leaf 3638)],
  branch [(0, leaf 3639), (1, leaf 3640), (3, leaf 3641)],
  branch [(0, leaf 3642), (1, leaf 3643), (3, leaf 3644)],
  branch [(0, leaf 3645), (1, leaf 3646), (3, leaf 3626)],
  branch [(0, leaf 3647), (1, leaf 3648), (3, leaf 3649), (7, leaf 3650), (15, leaf 3651)],
  branch [(0, leaf 3652), (1, leaf 3653), (3, leaf 3654), (7, leaf 3655), (15, leaf 3656)],
  branch [(0, leaf 3619), (1, leaf 3620), (3, leaf 3621), (7, leaf 3622), (15, leaf 3623)],
  branch [(0, leaf 3627), (1, leaf 3657)],
  branch [(0, leaf 3647), (1, leaf 3648), (3, leaf 3649), (7, leaf 3650), (15, leaf 3651)],
  branch [(0, leaf 3619), (1, leaf 3620), (3, leaf 3621), (7, leaf 3622), (15, leaf 3623)],
  branch [(0, leaf 3624), (1, leaf 3625), (3, leaf 3658)],
  branch [(0, leaf 3647), (1, leaf 3648), (3, leaf 3649), (7, leaf 3650), (15, leaf 3651)],
  branch [(0, leaf 3652), (1, leaf 3653), (3, leaf 3654), (7, leaf 3655), (15, leaf 3656)],
  branch [(0, leaf 3659), (1, leaf 3660), (3, leaf 3644)],
  branch [(0, leaf 3661), (1, leaf 3662), (3, leaf 3663)],
  branch [(0, leaf 3664), (1, leaf 3665), (3, leaf 3666), (7, leaf 3667), (15, leaf 3638)],
  branch [(0, leaf 3639), (1, leaf 3668)],
  branch [(0, leaf 3642), (1, leaf 3669)],
  branch [(0, leaf 3670), (1, leaf 3657)],
  branch [(0, leaf 3634), (1, leaf 3635), (3, leaf 3636), (7, leaf 3637), (15, leaf 3638)],
  branch [(0, leaf 3639), (1, leaf 3640), (3, leaf 3671)],
  branch [(0, leaf 3645), (1, leaf 3646), (3, leaf 3658)],
  branch [(0, leaf 3647), (1, leaf 3648), (3, leaf 3649), (7, leaf 3650), (15, leaf 3651)],
  branch [(0, leaf 3619), (1, leaf 3620), (3, leaf 3621), (7, leaf 3622), (15, leaf 3623)],
  branch [(0, leaf 3634), (1, leaf 3635), (3, leaf 3636), (7, leaf 3637), (15, leaf 3638)],
  branch [(0, leaf 3639), (1, leaf 3640), (3, leaf 3641)],
  branch [(0, leaf 3642), (1, leaf 3643), (3, leaf 3644)],
  branch [(0, leaf 3652), (1, leaf 3653), (3, leaf 3654), (7, leaf 3655), (15, leaf 3656)],
  branch [(0, leaf 3647), (1, leaf 3648), (3, leaf 3649), (7, leaf 3650), (15, leaf 3651)],
  branch [(0, leaf 3672), (1, leaf 3673)],
  branch [(0, leaf 3661), (1, leaf 3662), (3, leaf 3674)],
  branch [(0, leaf 3675), (1, leaf 3676), (3, leaf 3677), (7, leaf 3678), (15, leaf 3638)],
  branch [(0, leaf 3639), (1, leaf 3668)],
  branch [(0, leaf 3679), (1, leaf 3657)],
  branch [(0, leaf 3661), (1, leaf 3662), (3, leaf 3663)],
  branch [(0, leaf 3664), (1, leaf 3665), (3, leaf 3666), (7, leaf 3667), (15, leaf 3638)],
  branch [(0, leaf 3642), (1, leaf 3669)],
  branch [(0, leaf 3634), (1, leaf 3635), (3, leaf 3636), (7, leaf 3637), (15, leaf 3638)],
  branch [(0, leaf 3639), (1, leaf 3640), (3, leaf 3671)],
  branch [(0, leaf 3680), (1, leaf 3681)],
  branch [(0, leaf 3672), (1, leaf 3673)],
  branch [(0, leaf 3661), (1, leaf 3662), (3, leaf 3674)],
  branch [(0, leaf 3682), (1, leaf 3683), (2, leaf 3684), (3, leaf 3685), (7, leaf 3686), (23, leaf 3687),
    (55, leaf 3688), (119, leaf 3689), (247, branch [(0, leaf 2696), (1, leaf 2697)]), (255, leaf 3638)],
  branch [(0, leaf 3690), (128, branch [(0, leaf 2698), (1, leaf 2699)]), (129, leaf 3691), (130, leaf
    3692), (131, leaf 3693), (132, leaf 3694), (135, leaf 3695), (136, leaf 3696), (143, leaf 3697), (144,
    leaf 3698), (159, leaf 3699), (160, leaf 3700), (191, leaf 3701), (192, leaf 3702), (255, leaf 3703)],
  branch [(0, leaf 3704), (1, leaf 3705), (3, leaf 3706), (7, leaf 3707)],
  branch [(0, leaf 3708), (1, leaf 3709), (3, leaf 3710)],
  branch [(0, leaf 3711), (1, leaf 3712), (3, leaf 3713)],
  branch [(0, leaf 3714), (1, leaf 3715), (3, leaf 3716), (7, leaf 3717)],
  branch [(0, leaf 3718), (1, leaf 3719), (3, leaf 3720)],
  branch [(0, leaf 3708), (1, leaf 3721), (3, leaf 3710)],
  branch [(0, leaf 3704), (1, leaf 3705), (3, leaf 3706), (7, leaf 3707)],
  branch [(0, leaf 3708), (1, leaf 3722)],
  branch [(0, leaf 3704), (1, leaf 3705), (3, leaf 3706), (7, leaf 3707)],
  branch [(0, leaf 3708), (1, leaf 3709), (3, leaf 3710)],
  branch [(0, leaf 3711), (1, leaf 3712), (3, leaf 3713)],
  branch [(0, leaf 3714), (1, leaf 3715), (3, leaf 3716), (7, leaf 3723)],
  branch [(0, leaf 3724), (1, leaf 3725), (3, leaf 3726)],
  branch [(0, leaf 3718), (1, leaf 3727)],
  branch [(0, leaf 3708), (1, leaf 3722)],
  branch [(0, leaf 3704), (1, leaf 3705), (3, leaf 3706), (7, leaf 3707)],
  branch [(0, leaf 3718), (1, leaf 3719), (3, leaf 3720)],
  branch [(0, leaf 3708), (1, leaf 3721), (3, leaf 3710)],
  branch [(0, leaf 3704), (1, leaf 3705), (3, leaf 3706), (7, leaf 3707)],
  branch [(0, leaf 3708), (1, leaf 3722)],
  branch [(0, leaf 3728), (1, leaf 3729)],
  branch [(0, leaf 3718), (1, leaf 3727)],
  branch [(0, leaf 3724), (1, leaf 3725), (3, leaf 3726)],
  branch [(0, leaf 3718), (1, leaf 3727)],
  branch [(0, leaf 3708), (1, leaf 3722)],
  branch [(0, leaf 3704), (1, leaf 3705), (3, leaf 3706), (7, leaf 3707)],
  branch [(0, leaf 3730), (1, leaf 3731)],
  branch [(0, leaf 3728), (1, leaf 3729)],
  branch [(0, leaf 3718), (1, leaf 3727)],
  branch [(0, leaf 3732), (128, leaf 3733), (129, leaf 3734), (131, leaf 3735), (135, leaf 3736), (143,
    leaf 3737), (159, leaf 3738), (191, leaf 3739), (255, leaf 3740)],
  branch [(0, leaf 3741), (1, leaf 3742), (3, leaf 3743), (7, leaf 3744), (15, leaf 3745), (31, leaf
    3746), (63, leaf 3747), (127, leaf 3748), (255, branch [(0, leaf 2700), (1, leaf 2701)])],
  branch [(0, leaf 3748), (128, leaf 3749), (129, leaf 3750), (131, leaf 3751), (135, leaf 3752)],
  branch [(0, leaf 3753), (1, leaf 3754), (3, leaf 3755), (7, leaf 3756), (15, leaf 3757), (31, leaf
    3758), (63, leaf 3759), (127, leaf 3760), (255, branch [(0, leaf 2702), (1, leaf 2703)])],
  branch [(0, leaf 3760), (128, leaf 3753), (129, leaf 3754), (131, leaf 3755), (135, leaf 3756), (143,
    leaf 3761), (159, leaf 3758), (191, leaf 3762), (255, branch [(0, leaf 2702), (1, leaf 2703)])],
  branch [(0, leaf 3763), (1, leaf 3764), (3, leaf 3765), (7, leaf 3766), (15, leaf 3767)],
  branch [(0, leaf 3768), (1, leaf 3769), (3, leaf 3770), (7, leaf 3771), (15, leaf 3772), (31, leaf
    3773), (63, leaf 3774), (127, leaf 3775), (255, branch [(0, leaf 2704), (1, leaf 2705)])],
  branch [(0, leaf 3776), (1, leaf 3777), (3, leaf 3778), (7, leaf 3779)],
  branch [(0, leaf 3780), (1, leaf 3781), (3, leaf 3782), (7, leaf 3783), (15, leaf 3784)],
  branch [(0, leaf 3785), (1, leaf 3786), (3, leaf 3787), (7, leaf 3788)],
  branch [(0, leaf 3789), (1, leaf 3790), (3, leaf 3791), (7, leaf 3792), (15, leaf 3784)],
  branch [(0, leaf 3749), (1, leaf 3750), (3, leaf 3751), (7, leaf 3752)],
  branch [(0, leaf 3753), (1, leaf 3754), (3, leaf 3755), (7, leaf 3756), (15, leaf 3793), (31, leaf
    3758), (63, leaf 3794), (127, leaf 3760), (255, branch [(0, leaf 2702), (1, leaf 2703)])],
  branch [(0, leaf 3760), (128, leaf 3753), (129, leaf 3754), (131, leaf 3755), (135, leaf 3756), (143,
    leaf 3757), (159, leaf 3758), (191, leaf 3759), (255, branch [(0, leaf 2702), (1, leaf 2703)])],
  branch [(0, leaf 3795), (1, leaf 3796), (3, leaf 3797), (7, leaf 3798), (15, leaf 3799)],
  branch [(0, leaf 3800), (1, leaf 3801), (3, leaf 3802), (7, leaf 3803)],
  branch [(0, leaf 3804), (1, leaf 3805), (3, leaf 3806), (7, leaf 3779)],
  branch [(0, leaf 3807), (1, leaf 3808), (3, leaf 3809), (7, leaf 3810), (15, leaf 3784)],
  branch [(0, leaf 3780), (1, leaf 3781), (3, leaf 3782), (7, leaf 3783), (15, leaf 3784)],
  branch [(0, leaf 3785), (1, leaf 3786), (3, leaf 3787), (7, leaf 3788)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 896) (leaf 0))

private theorem checked896_900 (i : Nat) (hl : 896 ≤ i) (hh : i < 900) :
    checkRoot i = true :=
  checkBlock_sound (start := 896) (count := 4) rfl i hl hh
private theorem checked900_904 (i : Nat) (hl : 900 ≤ i) (hh : i < 904) :
    checkRoot i = true :=
  checkBlock_sound (start := 900) (count := 4) rfl i hl hh
private theorem checked896_904 (i : Nat) (hl : 896 ≤ i) (hh : i < 904) :
    checkRoot i = true :=
  replay_split checked896_900 checked900_904 i hl hh
private theorem checked904_908 (i : Nat) (hl : 904 ≤ i) (hh : i < 908) :
    checkRoot i = true :=
  checkBlock_sound (start := 904) (count := 4) rfl i hl hh
private theorem checked908_912 (i : Nat) (hl : 908 ≤ i) (hh : i < 912) :
    checkRoot i = true :=
  checkBlock_sound (start := 908) (count := 4) rfl i hl hh
private theorem checked904_912 (i : Nat) (hl : 904 ≤ i) (hh : i < 912) :
    checkRoot i = true :=
  replay_split checked904_908 checked908_912 i hl hh
private theorem checked896_912 (i : Nat) (hl : 896 ≤ i) (hh : i < 912) :
    checkRoot i = true :=
  replay_split checked896_904 checked904_912 i hl hh
private theorem checked912_916 (i : Nat) (hl : 912 ≤ i) (hh : i < 916) :
    checkRoot i = true :=
  checkBlock_sound (start := 912) (count := 4) rfl i hl hh
private theorem checked916_920 (i : Nat) (hl : 916 ≤ i) (hh : i < 920) :
    checkRoot i = true :=
  checkBlock_sound (start := 916) (count := 4) rfl i hl hh
private theorem checked912_920 (i : Nat) (hl : 912 ≤ i) (hh : i < 920) :
    checkRoot i = true :=
  replay_split checked912_916 checked916_920 i hl hh
private theorem checked920_924 (i : Nat) (hl : 920 ≤ i) (hh : i < 924) :
    checkRoot i = true :=
  checkBlock_sound (start := 920) (count := 4) rfl i hl hh
private theorem checked924_928 (i : Nat) (hl : 924 ≤ i) (hh : i < 928) :
    checkRoot i = true :=
  checkBlock_sound (start := 924) (count := 4) rfl i hl hh
private theorem checked920_928 (i : Nat) (hl : 920 ≤ i) (hh : i < 928) :
    checkRoot i = true :=
  replay_split checked920_924 checked924_928 i hl hh
private theorem checked912_928 (i : Nat) (hl : 912 ≤ i) (hh : i < 928) :
    checkRoot i = true :=
  replay_split checked912_920 checked920_928 i hl hh
private theorem checked896_928 (i : Nat) (hl : 896 ≤ i) (hh : i < 928) :
    checkRoot i = true :=
  replay_split checked896_912 checked912_928 i hl hh
private theorem checked928_932 (i : Nat) (hl : 928 ≤ i) (hh : i < 932) :
    checkRoot i = true :=
  checkBlock_sound (start := 928) (count := 4) rfl i hl hh
private theorem checked932_936 (i : Nat) (hl : 932 ≤ i) (hh : i < 936) :
    checkRoot i = true :=
  checkBlock_sound (start := 932) (count := 4) rfl i hl hh
private theorem checked928_936 (i : Nat) (hl : 928 ≤ i) (hh : i < 936) :
    checkRoot i = true :=
  replay_split checked928_932 checked932_936 i hl hh
private theorem checked936_940 (i : Nat) (hl : 936 ≤ i) (hh : i < 940) :
    checkRoot i = true :=
  checkBlock_sound (start := 936) (count := 4) rfl i hl hh
private theorem checked940_944 (i : Nat) (hl : 940 ≤ i) (hh : i < 944) :
    checkRoot i = true :=
  checkBlock_sound (start := 940) (count := 4) rfl i hl hh
private theorem checked936_944 (i : Nat) (hl : 936 ≤ i) (hh : i < 944) :
    checkRoot i = true :=
  replay_split checked936_940 checked940_944 i hl hh
private theorem checked928_944 (i : Nat) (hl : 928 ≤ i) (hh : i < 944) :
    checkRoot i = true :=
  replay_split checked928_936 checked936_944 i hl hh
private theorem checked944_948 (i : Nat) (hl : 944 ≤ i) (hh : i < 948) :
    checkRoot i = true :=
  checkBlock_sound (start := 944) (count := 4) rfl i hl hh
private theorem checked948_952 (i : Nat) (hl : 948 ≤ i) (hh : i < 952) :
    checkRoot i = true :=
  checkBlock_sound (start := 948) (count := 4) rfl i hl hh
private theorem checked944_952 (i : Nat) (hl : 944 ≤ i) (hh : i < 952) :
    checkRoot i = true :=
  replay_split checked944_948 checked948_952 i hl hh
private theorem checked952_956 (i : Nat) (hl : 952 ≤ i) (hh : i < 956) :
    checkRoot i = true :=
  checkBlock_sound (start := 952) (count := 4) rfl i hl hh
private theorem checked956_960 (i : Nat) (hl : 956 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  checkBlock_sound (start := 956) (count := 4) rfl i hl hh
private theorem checked952_960 (i : Nat) (hl : 952 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  replay_split checked952_956 checked956_960 i hl hh
private theorem checked944_960 (i : Nat) (hl : 944 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  replay_split checked944_952 checked952_960 i hl hh
private theorem checked928_960 (i : Nat) (hl : 928 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  replay_split checked928_944 checked944_960 i hl hh
private theorem checked896_960 (i : Nat) (hl : 896 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  replay_split checked896_928 checked928_960 i hl hh
private theorem checked960_964 (i : Nat) (hl : 960 ≤ i) (hh : i < 964) :
    checkRoot i = true :=
  checkBlock_sound (start := 960) (count := 4) rfl i hl hh
private theorem checked964_968 (i : Nat) (hl : 964 ≤ i) (hh : i < 968) :
    checkRoot i = true :=
  checkBlock_sound (start := 964) (count := 4) rfl i hl hh
private theorem checked960_968 (i : Nat) (hl : 960 ≤ i) (hh : i < 968) :
    checkRoot i = true :=
  replay_split checked960_964 checked964_968 i hl hh
private theorem checked968_972 (i : Nat) (hl : 968 ≤ i) (hh : i < 972) :
    checkRoot i = true :=
  checkBlock_sound (start := 968) (count := 4) rfl i hl hh
private theorem checked972_976 (i : Nat) (hl : 972 ≤ i) (hh : i < 976) :
    checkRoot i = true :=
  checkBlock_sound (start := 972) (count := 4) rfl i hl hh
private theorem checked968_976 (i : Nat) (hl : 968 ≤ i) (hh : i < 976) :
    checkRoot i = true :=
  replay_split checked968_972 checked972_976 i hl hh
private theorem checked960_976 (i : Nat) (hl : 960 ≤ i) (hh : i < 976) :
    checkRoot i = true :=
  replay_split checked960_968 checked968_976 i hl hh
private theorem checked976_980 (i : Nat) (hl : 976 ≤ i) (hh : i < 980) :
    checkRoot i = true :=
  checkBlock_sound (start := 976) (count := 4) rfl i hl hh
private theorem checked980_984 (i : Nat) (hl : 980 ≤ i) (hh : i < 984) :
    checkRoot i = true :=
  checkBlock_sound (start := 980) (count := 4) rfl i hl hh
private theorem checked976_984 (i : Nat) (hl : 976 ≤ i) (hh : i < 984) :
    checkRoot i = true :=
  replay_split checked976_980 checked980_984 i hl hh
private theorem checked984_988 (i : Nat) (hl : 984 ≤ i) (hh : i < 988) :
    checkRoot i = true :=
  checkBlock_sound (start := 984) (count := 4) rfl i hl hh
private theorem checked988_992 (i : Nat) (hl : 988 ≤ i) (hh : i < 992) :
    checkRoot i = true :=
  checkBlock_sound (start := 988) (count := 4) rfl i hl hh
private theorem checked984_992 (i : Nat) (hl : 984 ≤ i) (hh : i < 992) :
    checkRoot i = true :=
  replay_split checked984_988 checked988_992 i hl hh
private theorem checked976_992 (i : Nat) (hl : 976 ≤ i) (hh : i < 992) :
    checkRoot i = true :=
  replay_split checked976_984 checked984_992 i hl hh
private theorem checked960_992 (i : Nat) (hl : 960 ≤ i) (hh : i < 992) :
    checkRoot i = true :=
  replay_split checked960_976 checked976_992 i hl hh
private theorem checked992_996 (i : Nat) (hl : 992 ≤ i) (hh : i < 996) :
    checkRoot i = true :=
  checkBlock_sound (start := 992) (count := 4) rfl i hl hh
private theorem checked996_1000 (i : Nat) (hl : 996 ≤ i) (hh : i < 1000) :
    checkRoot i = true :=
  checkBlock_sound (start := 996) (count := 4) rfl i hl hh
private theorem checked992_1000 (i : Nat) (hl : 992 ≤ i) (hh : i < 1000) :
    checkRoot i = true :=
  replay_split checked992_996 checked996_1000 i hl hh
private theorem checked1000_1004 (i : Nat) (hl : 1000 ≤ i) (hh : i < 1004) :
    checkRoot i = true :=
  checkBlock_sound (start := 1000) (count := 4) rfl i hl hh
private theorem checked1004_1008 (i : Nat) (hl : 1004 ≤ i) (hh : i < 1008) :
    checkRoot i = true :=
  checkBlock_sound (start := 1004) (count := 4) rfl i hl hh
private theorem checked1000_1008 (i : Nat) (hl : 1000 ≤ i) (hh : i < 1008) :
    checkRoot i = true :=
  replay_split checked1000_1004 checked1004_1008 i hl hh
private theorem checked992_1008 (i : Nat) (hl : 992 ≤ i) (hh : i < 1008) :
    checkRoot i = true :=
  replay_split checked992_1000 checked1000_1008 i hl hh
private theorem checked1008_1012 (i : Nat) (hl : 1008 ≤ i) (hh : i < 1012) :
    checkRoot i = true :=
  checkBlock_sound (start := 1008) (count := 4) rfl i hl hh
private theorem checked1012_1016 (i : Nat) (hl : 1012 ≤ i) (hh : i < 1016) :
    checkRoot i = true :=
  checkBlock_sound (start := 1012) (count := 4) rfl i hl hh
private theorem checked1008_1016 (i : Nat) (hl : 1008 ≤ i) (hh : i < 1016) :
    checkRoot i = true :=
  replay_split checked1008_1012 checked1012_1016 i hl hh
private theorem checked1016_1020 (i : Nat) (hl : 1016 ≤ i) (hh : i < 1020) :
    checkRoot i = true :=
  checkBlock_sound (start := 1016) (count := 4) rfl i hl hh
private theorem checked1020_1024 (i : Nat) (hl : 1020 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  checkBlock_sound (start := 1020) (count := 4) rfl i hl hh
private theorem checked1016_1024 (i : Nat) (hl : 1016 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked1016_1020 checked1020_1024 i hl hh
private theorem checked1008_1024 (i : Nat) (hl : 1008 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked1008_1016 checked1016_1024 i hl hh
private theorem checked992_1024 (i : Nat) (hl : 992 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked992_1008 checked1008_1024 i hl hh
private theorem checked960_1024 (i : Nat) (hl : 960 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked960_992 checked992_1024 i hl hh
private theorem checked896_1024 (i : Nat) (hl : 896 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked896_960 checked960_1024 i hl hh

theorem covered (i : Nat) (hl : 896 ≤ i)
    (hh : i < 1024) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked896_1024 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0896
