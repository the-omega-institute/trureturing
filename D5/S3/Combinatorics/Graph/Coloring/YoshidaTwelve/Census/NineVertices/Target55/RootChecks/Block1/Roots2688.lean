/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2688
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2688.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2688

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3563), (1, leaf 3564)],
  branch [(0, leaf 3559), (1, leaf 3560)],
  branch [(0, leaf 3559), (1, leaf 3560)],
  branch [(0, leaf 3569), (1, leaf 3506)],
  branch [(0, leaf 3567), (1, leaf 3506)],
  branch [(0, leaf 3568), (1, leaf 3506)],
  branch [(0, leaf 3561), (1, leaf 3562)],
  branch [(0, leaf 3563), (1, leaf 3564)],
  branch [(0, leaf 3559), (1, leaf 3560)],
  branch [(0, leaf 3570), (128, leaf 3571)],
  branch [(0, leaf 3414), (1, leaf 3415)],
  branch [(0, leaf 3380), (1, leaf 3381)],
  branch [(0, leaf 3416), (1, leaf 3417), (3, leaf 3418), (7, leaf 3572), (15, leaf 3386)],
  branch [(0, leaf 3387), (1, leaf 3388)],
  branch [(0, leaf 3420), (1, leaf 3421)],
  branch [(0, leaf 3399), (1, leaf 3400), (3, leaf 3401), (7, leaf 3573), (15, leaf 3403)],
  branch [(0, leaf 3393), (1, leaf 3394), (3, leaf 3395), (7, leaf 3396), (15, leaf 3397)],
  branch [(0, leaf 3404), (1, leaf 3405)],
  branch [(0, leaf 3398), (1, leaf 3388)],
  branch [(0, leaf 3422), (1, leaf 3423)],
  branch [(0, leaf 3420), (1, leaf 3421)],
  branch [(0, leaf 3387), (1, leaf 3388)],
  branch [(0, leaf 3448), (1, leaf 3449)],
  branch [(0, leaf 3433), (1, leaf 3434)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3441), (1, leaf 3442)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3441), (1, leaf 3442)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3445), (1, leaf 3446)],
  branch [(0, leaf 3450), (1, leaf 3451)],
  branch [(0, leaf 3433), (1, leaf 3434)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3452), (128, leaf 3453), (129, leaf 3454), (131, leaf 3455)],
  branch [(0, leaf 3574), (1, leaf 3575)],
  branch [(0, leaf 3576), (1, leaf 3577)],
  branch [(0, leaf 3578), (1, leaf 3579), (3, leaf 3580), (7, leaf 3581), (15, leaf 3582)],
  branch [(0, leaf 3583), (1, leaf 3584)],
  branch [(0, leaf 3585), (1, leaf 3586)],
  branch [(0, leaf 3587), (1, leaf 3588)],
  branch [(0, leaf 3576), (1, leaf 3577)],
  branch [(0, leaf 3589), (1, leaf 3590), (3, leaf 3591), (7, leaf 3592), (15, leaf 3582)],
  branch [(0, leaf 3583), (1, leaf 3584)],
  branch [(0, leaf 3585), (1, leaf 3586)],
  branch [(0, leaf 3587), (1, leaf 3588)],
  branch [(0, leaf 3593), (1, leaf 3594)],
  branch [(0, leaf 3574), (1, leaf 3575)],
  branch [(0, leaf 3576), (1, leaf 3577)],
  branch [(0, leaf 3587), (1, leaf 3588)],
  branch [(0, leaf 3487), (1, leaf 3488)],
  branch [(0, leaf 3461), (1, leaf 3462)],
  branch [(0, leaf 3467), (1, leaf 3468)],
  branch [(0, leaf 3469), (1, leaf 3470), (3, leaf 3471), (7, leaf 3472), (15, leaf 3473)],
  branch [(0, leaf 3479), (1, leaf 3480)],
  branch [(0, leaf 3494), (1, leaf 3495)],
  branch [(0, leaf 3461), (1, leaf 3462)],
  branch [(0, leaf 3496), (1, leaf 3497), (2, leaf 3498), (3, leaf 3499), (7, leaf 3500), (15, leaf 3460)],
  branch [(0, leaf 3467), (1, leaf 3468)],
  branch [(0, leaf 3501), (128, leaf 3502), (129, leaf 3503), (131, leaf 3504)],
  branch [(0, leaf 3595), (1, leaf 3596)],
  branch [(0, leaf 3597), (1, leaf 3598)],
  branch [(0, leaf 3599), (1, leaf 3600)],
  branch [(0, leaf 3597), (1, leaf 3598)],
  branch [(0, leaf 3601), (1, leaf 3602)],
  branch [(0, leaf 3603), (1, leaf 3604)],
  branch [(0, leaf 3601), (1, leaf 3602)],
  branch [(0, leaf 3605), (1, leaf 3606)],
  branch [(0, leaf 3607), (1, leaf 3608)],
  branch [(0, leaf 3595), (1, leaf 3596)],
  branch [(0, leaf 3599), (1, leaf 3600)],
  branch [(0, leaf 3603), (1, leaf 3604)],
  branch [(0, leaf 3519), (1, leaf 3506)],
  branch [(0, leaf 3505), (1, leaf 3506)],
  branch [(0, leaf 3511), (1, leaf 3512)],
  branch [(0, leaf 3511), (1, leaf 3512)],
  branch [(0, leaf 3509), (1, leaf 3510)],
  branch [(0, leaf 3520), (1, leaf 3506)],
  branch [(0, leaf 3505), (1, leaf 3506)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3509), (1, leaf 3510)],
  branch [(0, leaf 3521), (128, leaf 3522), (129, leaf 3506)],
  branch [(0, leaf 3609), (1, leaf 3506)],
  branch [(0, leaf 3559), (1, leaf 3610)],
  branch [(0, leaf 3533), (1, leaf 3506)],
  branch [(0, leaf 3609), (1, leaf 3506)],
  branch [(0, leaf 3559), (1, leaf 3610)],
  branch [(0, leaf 3611), (128, leaf 3612)],
  branch [(0, leaf 3525), (1, leaf 3526)],
  branch [(0, leaf 3533), (1, leaf 3526)],
  branch [(0, leaf 3525), (1, leaf 3526)],
  branch [(0, leaf 3523), (1, leaf 3524)],
  branch [(0, leaf 3414), (1, leaf 3415)],
  branch [(0, leaf 3422), (1, leaf 3423)],
  branch [(0, leaf 3414), (1, leaf 3415)],
  branch [(0, leaf 3387), (1, leaf 3536)],
  branch [(0, leaf 3448), (1, leaf 3506)],
  branch [(0, leaf 3450), (1, leaf 3506)],
  branch [(0, leaf 3448), (1, leaf 3506)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3569), (1, leaf 3506)],
  branch [(0, leaf 3613), (2, leaf 3614)],
  branch [(0, leaf 3570), (128, leaf 3571)],
  branch [(0, leaf 3533), (1, leaf 3506)],
  branch [(0, leaf 3615), (1, leaf 3616)],
  branch [(0, leaf 3617), (1, leaf 3618)],
  branch [(0, leaf 3615), (1, leaf 3616)],
  branch [(0, leaf 3619), (1, leaf 3620)],
  branch [(0, leaf 3621), (1, leaf 3622)],
  branch [(0, leaf 3621), (1, leaf 3622)],
  branch [(0, leaf 3621), (1, leaf 3622)],
  branch [(0, leaf 3615), (1, leaf 3616)],
  branch [(0, leaf 3619), (1, leaf 3620)],
  branch [(0, leaf 3619), (1, leaf 3620)],
  branch [(0, leaf 3621), (1, leaf 3622)],
  branch [(0, leaf 3623), (1, leaf 3624)],
  branch [(0, leaf 3621), (1, leaf 3622)],
  branch [(0, leaf 3619), (1, leaf 3620)],
  branch [(0, leaf 3621), (1, leaf 3622)],
  branch [(0, leaf 3623), (1, leaf 3624)],
  branch [(0, leaf 3621), (1, leaf 3622)],
  branch [(0, leaf 3623), (1, leaf 3625)],
  branch [(0, leaf 3621), (1, leaf 3622)],
  branch [(0, leaf 3626), (1, leaf 3627)],
  branch [(0, leaf 3628), (1, leaf 3629)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2688) (leaf 0))

private theorem checked2688_2692 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2692) :
    checkRoot i = true :=
  checkBlock_sound (start := 2688) (count := 4) rfl i hl hh
private theorem checked2692_2696 (i : Nat) (hl : 2692 ≤ i) (hh : i < 2696) :
    checkRoot i = true :=
  checkBlock_sound (start := 2692) (count := 4) rfl i hl hh
private theorem checked2688_2696 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2696) :
    checkRoot i = true :=
  replay_split checked2688_2692 checked2692_2696 i hl hh
private theorem checked2696_2700 (i : Nat) (hl : 2696 ≤ i) (hh : i < 2700) :
    checkRoot i = true :=
  checkBlock_sound (start := 2696) (count := 4) rfl i hl hh
private theorem checked2700_2704 (i : Nat) (hl : 2700 ≤ i) (hh : i < 2704) :
    checkRoot i = true :=
  checkBlock_sound (start := 2700) (count := 4) rfl i hl hh
private theorem checked2696_2704 (i : Nat) (hl : 2696 ≤ i) (hh : i < 2704) :
    checkRoot i = true :=
  replay_split checked2696_2700 checked2700_2704 i hl hh
private theorem checked2688_2704 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2704) :
    checkRoot i = true :=
  replay_split checked2688_2696 checked2696_2704 i hl hh
private theorem checked2704_2708 (i : Nat) (hl : 2704 ≤ i) (hh : i < 2708) :
    checkRoot i = true :=
  checkBlock_sound (start := 2704) (count := 4) rfl i hl hh
private theorem checked2708_2712 (i : Nat) (hl : 2708 ≤ i) (hh : i < 2712) :
    checkRoot i = true :=
  checkBlock_sound (start := 2708) (count := 4) rfl i hl hh
private theorem checked2704_2712 (i : Nat) (hl : 2704 ≤ i) (hh : i < 2712) :
    checkRoot i = true :=
  replay_split checked2704_2708 checked2708_2712 i hl hh
private theorem checked2712_2716 (i : Nat) (hl : 2712 ≤ i) (hh : i < 2716) :
    checkRoot i = true :=
  checkBlock_sound (start := 2712) (count := 4) rfl i hl hh
private theorem checked2716_2720 (i : Nat) (hl : 2716 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  checkBlock_sound (start := 2716) (count := 4) rfl i hl hh
private theorem checked2712_2720 (i : Nat) (hl : 2712 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  replay_split checked2712_2716 checked2716_2720 i hl hh
private theorem checked2704_2720 (i : Nat) (hl : 2704 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  replay_split checked2704_2712 checked2712_2720 i hl hh
private theorem checked2688_2720 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  replay_split checked2688_2704 checked2704_2720 i hl hh
private theorem checked2720_2724 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2724) :
    checkRoot i = true :=
  checkBlock_sound (start := 2720) (count := 4) rfl i hl hh
private theorem checked2724_2728 (i : Nat) (hl : 2724 ≤ i) (hh : i < 2728) :
    checkRoot i = true :=
  checkBlock_sound (start := 2724) (count := 4) rfl i hl hh
private theorem checked2720_2728 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2728) :
    checkRoot i = true :=
  replay_split checked2720_2724 checked2724_2728 i hl hh
private theorem checked2728_2732 (i : Nat) (hl : 2728 ≤ i) (hh : i < 2732) :
    checkRoot i = true :=
  checkBlock_sound (start := 2728) (count := 4) rfl i hl hh
private theorem checked2732_2736 (i : Nat) (hl : 2732 ≤ i) (hh : i < 2736) :
    checkRoot i = true :=
  checkBlock_sound (start := 2732) (count := 4) rfl i hl hh
private theorem checked2728_2736 (i : Nat) (hl : 2728 ≤ i) (hh : i < 2736) :
    checkRoot i = true :=
  replay_split checked2728_2732 checked2732_2736 i hl hh
private theorem checked2720_2736 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2736) :
    checkRoot i = true :=
  replay_split checked2720_2728 checked2728_2736 i hl hh
private theorem checked2736_2740 (i : Nat) (hl : 2736 ≤ i) (hh : i < 2740) :
    checkRoot i = true :=
  checkBlock_sound (start := 2736) (count := 4) rfl i hl hh
private theorem checked2740_2744 (i : Nat) (hl : 2740 ≤ i) (hh : i < 2744) :
    checkRoot i = true :=
  checkBlock_sound (start := 2740) (count := 4) rfl i hl hh
private theorem checked2736_2744 (i : Nat) (hl : 2736 ≤ i) (hh : i < 2744) :
    checkRoot i = true :=
  replay_split checked2736_2740 checked2740_2744 i hl hh
private theorem checked2744_2748 (i : Nat) (hl : 2744 ≤ i) (hh : i < 2748) :
    checkRoot i = true :=
  checkBlock_sound (start := 2744) (count := 4) rfl i hl hh
private theorem checked2748_2752 (i : Nat) (hl : 2748 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  checkBlock_sound (start := 2748) (count := 4) rfl i hl hh
private theorem checked2744_2752 (i : Nat) (hl : 2744 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2744_2748 checked2748_2752 i hl hh
private theorem checked2736_2752 (i : Nat) (hl : 2736 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2736_2744 checked2744_2752 i hl hh
private theorem checked2720_2752 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2720_2736 checked2736_2752 i hl hh
private theorem checked2688_2752 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2688_2720 checked2720_2752 i hl hh
private theorem checked2752_2756 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2756) :
    checkRoot i = true :=
  checkBlock_sound (start := 2752) (count := 4) rfl i hl hh
private theorem checked2756_2760 (i : Nat) (hl : 2756 ≤ i) (hh : i < 2760) :
    checkRoot i = true :=
  checkBlock_sound (start := 2756) (count := 4) rfl i hl hh
private theorem checked2752_2760 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2760) :
    checkRoot i = true :=
  replay_split checked2752_2756 checked2756_2760 i hl hh
private theorem checked2760_2764 (i : Nat) (hl : 2760 ≤ i) (hh : i < 2764) :
    checkRoot i = true :=
  checkBlock_sound (start := 2760) (count := 4) rfl i hl hh
private theorem checked2764_2768 (i : Nat) (hl : 2764 ≤ i) (hh : i < 2768) :
    checkRoot i = true :=
  checkBlock_sound (start := 2764) (count := 4) rfl i hl hh
private theorem checked2760_2768 (i : Nat) (hl : 2760 ≤ i) (hh : i < 2768) :
    checkRoot i = true :=
  replay_split checked2760_2764 checked2764_2768 i hl hh
private theorem checked2752_2768 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2768) :
    checkRoot i = true :=
  replay_split checked2752_2760 checked2760_2768 i hl hh
private theorem checked2768_2772 (i : Nat) (hl : 2768 ≤ i) (hh : i < 2772) :
    checkRoot i = true :=
  checkBlock_sound (start := 2768) (count := 4) rfl i hl hh
private theorem checked2772_2776 (i : Nat) (hl : 2772 ≤ i) (hh : i < 2776) :
    checkRoot i = true :=
  checkBlock_sound (start := 2772) (count := 4) rfl i hl hh
private theorem checked2768_2776 (i : Nat) (hl : 2768 ≤ i) (hh : i < 2776) :
    checkRoot i = true :=
  replay_split checked2768_2772 checked2772_2776 i hl hh
private theorem checked2776_2780 (i : Nat) (hl : 2776 ≤ i) (hh : i < 2780) :
    checkRoot i = true :=
  checkBlock_sound (start := 2776) (count := 4) rfl i hl hh
private theorem checked2780_2784 (i : Nat) (hl : 2780 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  checkBlock_sound (start := 2780) (count := 4) rfl i hl hh
private theorem checked2776_2784 (i : Nat) (hl : 2776 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  replay_split checked2776_2780 checked2780_2784 i hl hh
private theorem checked2768_2784 (i : Nat) (hl : 2768 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  replay_split checked2768_2776 checked2776_2784 i hl hh
private theorem checked2752_2784 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  replay_split checked2752_2768 checked2768_2784 i hl hh
private theorem checked2784_2788 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2788) :
    checkRoot i = true :=
  checkBlock_sound (start := 2784) (count := 4) rfl i hl hh
private theorem checked2788_2792 (i : Nat) (hl : 2788 ≤ i) (hh : i < 2792) :
    checkRoot i = true :=
  checkBlock_sound (start := 2788) (count := 4) rfl i hl hh
private theorem checked2784_2792 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2792) :
    checkRoot i = true :=
  replay_split checked2784_2788 checked2788_2792 i hl hh
private theorem checked2792_2796 (i : Nat) (hl : 2792 ≤ i) (hh : i < 2796) :
    checkRoot i = true :=
  checkBlock_sound (start := 2792) (count := 4) rfl i hl hh
private theorem checked2796_2800 (i : Nat) (hl : 2796 ≤ i) (hh : i < 2800) :
    checkRoot i = true :=
  checkBlock_sound (start := 2796) (count := 4) rfl i hl hh
private theorem checked2792_2800 (i : Nat) (hl : 2792 ≤ i) (hh : i < 2800) :
    checkRoot i = true :=
  replay_split checked2792_2796 checked2796_2800 i hl hh
private theorem checked2784_2800 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2800) :
    checkRoot i = true :=
  replay_split checked2784_2792 checked2792_2800 i hl hh
private theorem checked2800_2804 (i : Nat) (hl : 2800 ≤ i) (hh : i < 2804) :
    checkRoot i = true :=
  checkBlock_sound (start := 2800) (count := 4) rfl i hl hh
private theorem checked2804_2808 (i : Nat) (hl : 2804 ≤ i) (hh : i < 2808) :
    checkRoot i = true :=
  checkBlock_sound (start := 2804) (count := 4) rfl i hl hh
private theorem checked2800_2808 (i : Nat) (hl : 2800 ≤ i) (hh : i < 2808) :
    checkRoot i = true :=
  replay_split checked2800_2804 checked2804_2808 i hl hh
private theorem checked2808_2812 (i : Nat) (hl : 2808 ≤ i) (hh : i < 2812) :
    checkRoot i = true :=
  checkBlock_sound (start := 2808) (count := 4) rfl i hl hh
private theorem checked2812_2816 (i : Nat) (hl : 2812 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  checkBlock_sound (start := 2812) (count := 4) rfl i hl hh
private theorem checked2808_2816 (i : Nat) (hl : 2808 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2808_2812 checked2812_2816 i hl hh
private theorem checked2800_2816 (i : Nat) (hl : 2800 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2800_2808 checked2808_2816 i hl hh
private theorem checked2784_2816 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2784_2800 checked2800_2816 i hl hh
private theorem checked2752_2816 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2752_2784 checked2784_2816 i hl hh
private theorem checked2688_2816 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2688_2752 checked2752_2816 i hl hh

theorem covered (i : Nat) (hl : 2688 ≤ i)
    (hh : i < 2816) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2688_2816 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2688
