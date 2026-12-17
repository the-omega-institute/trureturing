/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2560
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2560.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2560

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3461), (1, leaf 3462)],
  branch [(0, leaf 3463), (1, leaf 3464), (3, leaf 3465), (7, leaf 3466), (15, leaf 3460)],
  branch [(0, leaf 3467), (1, leaf 3468)],
  branch [(0, leaf 3456), (1, leaf 3457), (3, leaf 3458), (7, leaf 3459), (15, leaf 3460)],
  branch [(0, leaf 3469), (1, leaf 3470), (3, leaf 3471), (7, leaf 3472), (15, leaf 3473)],
  branch [(0, leaf 3474), (1, leaf 3475), (3, leaf 3476), (7, leaf 3477), (15, leaf 3478)],
  branch [(0, leaf 3479), (1, leaf 3480)],
  branch [(0, leaf 3481), (1, leaf 3482)],
  branch [(0, leaf 3479), (1, leaf 3483), (3, leaf 3484), (7, leaf 3485), (15, leaf 3486)],
  branch [(0, leaf 3487), (1, leaf 3488)],
  branch [(0, leaf 3461), (1, leaf 3462)],
  branch [(0, leaf 3489), (1, leaf 3490), (3, leaf 3491), (7, leaf 3492), (15, leaf 3460)],
  branch [(0, leaf 3467), (1, leaf 3468)],
  branch [(0, leaf 3493), (1, leaf 3482)],
  branch [(0, leaf 3456), (1, leaf 3457), (3, leaf 3458), (7, leaf 3459), (15, leaf 3460)],
  branch [(0, leaf 3467), (1, leaf 3468)],
  branch [(0, leaf 3493), (1, leaf 3482)],
  branch [(0, leaf 3469), (1, leaf 3470), (3, leaf 3471), (7, leaf 3472), (15, leaf 3473)],
  branch [(0, leaf 3479), (1, leaf 3480)],
  branch [(0, leaf 3494), (1, leaf 3495)],
  branch [(0, leaf 3461), (1, leaf 3462)],
  branch [(0, leaf 3496), (1, leaf 3497), (2, leaf 3498), (3, leaf 3499), (7, leaf 3500), (15, leaf 3460)],
  branch [(0, leaf 3467), (1, leaf 3468)],
  branch [(0, leaf 3501), (128, leaf 3502), (129, leaf 3503), (131, leaf 3504)],
  branch [(0, leaf 3505), (1, leaf 3506)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3509), (1, leaf 3510)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3511), (1, leaf 3512)],
  branch [(0, leaf 3509), (1, leaf 3510)],
  branch [(0, leaf 3513), (1, leaf 3514)],
  branch [(0, leaf 3511), (1, leaf 3512)],
  branch [(0, leaf 3509), (1, leaf 3510)],
  branch [(0, leaf 3513), (1, leaf 3514)],
  branch [(0, leaf 3509), (1, leaf 3515)],
  branch [(0, leaf 3516), (1, leaf 3517)],
  branch [(0, leaf 3509), (1, leaf 3518)],
  branch [(0, leaf 3519), (1, leaf 3506)],
  branch [(0, leaf 3505), (1, leaf 3506)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3511), (1, leaf 3512)],
  branch [(0, leaf 3509), (1, leaf 3510)],
  branch [(0, leaf 3513), (1, leaf 3514)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3511), (1, leaf 3512)],
  branch [(0, leaf 3509), (1, leaf 3510)],
  branch [(0, leaf 3513), (1, leaf 3514)],
  branch [(0, leaf 3511), (1, leaf 3512)],
  branch [(0, leaf 3509), (1, leaf 3510)],
  branch [(0, leaf 3520), (1, leaf 3506)],
  branch [(0, leaf 3505), (1, leaf 3506)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3509), (1, leaf 3510)],
  branch [(0, leaf 3521), (128, leaf 3522), (129, leaf 3506)],
  branch [(0, leaf 3523), (1, leaf 3524)],
  branch [(0, leaf 3525), (1, leaf 3526)],
  branch [(0, leaf 3527), (1, leaf 3528)],
  branch [(0, leaf 3529), (1, leaf 3530)],
  branch [(0, leaf 3531), (1, leaf 3532)],
  branch [(0, leaf 3523), (1, leaf 3524)],
  branch [(0, leaf 3527), (1, leaf 3528)],
  branch [(0, leaf 3529), (1, leaf 3530)],
  branch [(0, leaf 3523), (1, leaf 3524)],
  branch [(0, leaf 3523), (1, leaf 3524)],
  branch [(0, leaf 3523), (1, leaf 3524)],
  branch [(0, leaf 3523), (1, leaf 3524)],
  branch [(0, leaf 3533), (1, leaf 3526)],
  branch [(0, leaf 3525), (1, leaf 3526)],
  branch [(0, leaf 3527), (1, leaf 3528)],
  branch [(0, leaf 3529), (1, leaf 3530)],
  branch [(0, leaf 3531), (1, leaf 3532)],
  branch [(0, leaf 3523), (1, leaf 3524)],
  branch [(0, leaf 3534), (128, leaf 3535)],
  branch [(0, leaf 3387), (1, leaf 3536)],
  branch [(0, leaf 3537), (1, leaf 3538), (3, leaf 3539), (7, leaf 3540), (15, leaf 3397)],
  branch [(0, leaf 3414), (1, leaf 3415)],
  branch [(0, leaf 3380), (1, leaf 3541)],
  branch [(0, leaf 3416), (1, leaf 3417), (3, leaf 3418), (7, leaf 3419), (15, leaf 3542)],
  branch [(0, leaf 3420), (1, leaf 3421)],
  branch [(0, leaf 3387), (1, leaf 3536)],
  branch [(0, leaf 3543), (1, leaf 3544), (3, leaf 3545), (7, leaf 3385), (15, leaf 3542)],
  branch [(0, leaf 3387), (1, leaf 3536)],
  branch [(0, leaf 3537), (1, leaf 3538), (3, leaf 3539), (7, leaf 3540), (15, leaf 3397)],
  branch [(0, leaf 3422), (1, leaf 3423)],
  branch [(0, leaf 3414), (1, leaf 3415)],
  branch [(0, leaf 3380), (1, leaf 3541)],
  branch [(0, leaf 3546), (1, leaf 3547), (2, leaf 3426), (3, leaf 3548), (7, leaf 3549), (15, leaf 3542)],
  branch [(0, leaf 3420), (1, leaf 3421)],
  branch [(0, leaf 3387), (1, leaf 3536)],
  branch [(0, leaf 3429), (128, leaf 3430), (129, leaf 3550), (131, leaf 3504)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3553), (1, leaf 3554)],
  branch [(0, leaf 3448), (1, leaf 3506)],
  branch [(0, leaf 3433), (1, leaf 3506)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3441), (1, leaf 3442)],
  branch [(0, leaf 3555), (1, leaf 3556)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3433), (1, leaf 3506)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3441), (1, leaf 3442)],
  branch [(0, leaf 3555), (1, leaf 3556)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3553), (1, leaf 3554)],
  branch [(0, leaf 3450), (1, leaf 3506)],
  branch [(0, leaf 3448), (1, leaf 3506)],
  branch [(0, leaf 3433), (1, leaf 3506)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3441), (1, leaf 3442)],
  branch [(0, leaf 3555), (1, leaf 3556)],
  branch [(0, leaf 3551), (1, leaf 3552)],
  branch [(0, leaf 3557), (128, leaf 3558)],
  branch [(0, leaf 3559), (1, leaf 3560)],
  branch [(0, leaf 3561), (1, leaf 3562)],
  branch [(0, leaf 3563), (1, leaf 3564)],
  branch [(0, leaf 3563), (1, leaf 3564)],
  branch [(0, leaf 3559), (1, leaf 3560)],
  branch [(0, leaf 3565), (1, leaf 3566)],
  branch [(0, leaf 3559), (1, leaf 3560)],
  branch [(0, leaf 3567), (1, leaf 3506)],
  branch [(0, leaf 3568), (1, leaf 3506)],
  branch [(0, leaf 3561), (1, leaf 3562)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2560) (leaf 0))

private theorem checked2560_2564 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2564) :
    checkRoot i = true :=
  checkBlock_sound (start := 2560) (count := 4) rfl i hl hh
private theorem checked2564_2568 (i : Nat) (hl : 2564 ≤ i) (hh : i < 2568) :
    checkRoot i = true :=
  checkBlock_sound (start := 2564) (count := 4) rfl i hl hh
private theorem checked2560_2568 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2568) :
    checkRoot i = true :=
  replay_split checked2560_2564 checked2564_2568 i hl hh
private theorem checked2568_2572 (i : Nat) (hl : 2568 ≤ i) (hh : i < 2572) :
    checkRoot i = true :=
  checkBlock_sound (start := 2568) (count := 4) rfl i hl hh
private theorem checked2572_2576 (i : Nat) (hl : 2572 ≤ i) (hh : i < 2576) :
    checkRoot i = true :=
  checkBlock_sound (start := 2572) (count := 4) rfl i hl hh
private theorem checked2568_2576 (i : Nat) (hl : 2568 ≤ i) (hh : i < 2576) :
    checkRoot i = true :=
  replay_split checked2568_2572 checked2572_2576 i hl hh
private theorem checked2560_2576 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2576) :
    checkRoot i = true :=
  replay_split checked2560_2568 checked2568_2576 i hl hh
private theorem checked2576_2580 (i : Nat) (hl : 2576 ≤ i) (hh : i < 2580) :
    checkRoot i = true :=
  checkBlock_sound (start := 2576) (count := 4) rfl i hl hh
private theorem checked2580_2584 (i : Nat) (hl : 2580 ≤ i) (hh : i < 2584) :
    checkRoot i = true :=
  checkBlock_sound (start := 2580) (count := 4) rfl i hl hh
private theorem checked2576_2584 (i : Nat) (hl : 2576 ≤ i) (hh : i < 2584) :
    checkRoot i = true :=
  replay_split checked2576_2580 checked2580_2584 i hl hh
private theorem checked2584_2588 (i : Nat) (hl : 2584 ≤ i) (hh : i < 2588) :
    checkRoot i = true :=
  checkBlock_sound (start := 2584) (count := 4) rfl i hl hh
private theorem checked2588_2592 (i : Nat) (hl : 2588 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  checkBlock_sound (start := 2588) (count := 4) rfl i hl hh
private theorem checked2584_2592 (i : Nat) (hl : 2584 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  replay_split checked2584_2588 checked2588_2592 i hl hh
private theorem checked2576_2592 (i : Nat) (hl : 2576 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  replay_split checked2576_2584 checked2584_2592 i hl hh
private theorem checked2560_2592 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  replay_split checked2560_2576 checked2576_2592 i hl hh
private theorem checked2592_2596 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2596) :
    checkRoot i = true :=
  checkBlock_sound (start := 2592) (count := 4) rfl i hl hh
private theorem checked2596_2600 (i : Nat) (hl : 2596 ≤ i) (hh : i < 2600) :
    checkRoot i = true :=
  checkBlock_sound (start := 2596) (count := 4) rfl i hl hh
private theorem checked2592_2600 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2600) :
    checkRoot i = true :=
  replay_split checked2592_2596 checked2596_2600 i hl hh
private theorem checked2600_2604 (i : Nat) (hl : 2600 ≤ i) (hh : i < 2604) :
    checkRoot i = true :=
  checkBlock_sound (start := 2600) (count := 4) rfl i hl hh
private theorem checked2604_2608 (i : Nat) (hl : 2604 ≤ i) (hh : i < 2608) :
    checkRoot i = true :=
  checkBlock_sound (start := 2604) (count := 4) rfl i hl hh
private theorem checked2600_2608 (i : Nat) (hl : 2600 ≤ i) (hh : i < 2608) :
    checkRoot i = true :=
  replay_split checked2600_2604 checked2604_2608 i hl hh
private theorem checked2592_2608 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2608) :
    checkRoot i = true :=
  replay_split checked2592_2600 checked2600_2608 i hl hh
private theorem checked2608_2612 (i : Nat) (hl : 2608 ≤ i) (hh : i < 2612) :
    checkRoot i = true :=
  checkBlock_sound (start := 2608) (count := 4) rfl i hl hh
private theorem checked2612_2616 (i : Nat) (hl : 2612 ≤ i) (hh : i < 2616) :
    checkRoot i = true :=
  checkBlock_sound (start := 2612) (count := 4) rfl i hl hh
private theorem checked2608_2616 (i : Nat) (hl : 2608 ≤ i) (hh : i < 2616) :
    checkRoot i = true :=
  replay_split checked2608_2612 checked2612_2616 i hl hh
private theorem checked2616_2620 (i : Nat) (hl : 2616 ≤ i) (hh : i < 2620) :
    checkRoot i = true :=
  checkBlock_sound (start := 2616) (count := 4) rfl i hl hh
private theorem checked2620_2624 (i : Nat) (hl : 2620 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  checkBlock_sound (start := 2620) (count := 4) rfl i hl hh
private theorem checked2616_2624 (i : Nat) (hl : 2616 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2616_2620 checked2620_2624 i hl hh
private theorem checked2608_2624 (i : Nat) (hl : 2608 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2608_2616 checked2616_2624 i hl hh
private theorem checked2592_2624 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2592_2608 checked2608_2624 i hl hh
private theorem checked2560_2624 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2560_2592 checked2592_2624 i hl hh
private theorem checked2624_2628 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2628) :
    checkRoot i = true :=
  checkBlock_sound (start := 2624) (count := 4) rfl i hl hh
private theorem checked2628_2632 (i : Nat) (hl : 2628 ≤ i) (hh : i < 2632) :
    checkRoot i = true :=
  checkBlock_sound (start := 2628) (count := 4) rfl i hl hh
private theorem checked2624_2632 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2632) :
    checkRoot i = true :=
  replay_split checked2624_2628 checked2628_2632 i hl hh
private theorem checked2632_2636 (i : Nat) (hl : 2632 ≤ i) (hh : i < 2636) :
    checkRoot i = true :=
  checkBlock_sound (start := 2632) (count := 4) rfl i hl hh
private theorem checked2636_2640 (i : Nat) (hl : 2636 ≤ i) (hh : i < 2640) :
    checkRoot i = true :=
  checkBlock_sound (start := 2636) (count := 4) rfl i hl hh
private theorem checked2632_2640 (i : Nat) (hl : 2632 ≤ i) (hh : i < 2640) :
    checkRoot i = true :=
  replay_split checked2632_2636 checked2636_2640 i hl hh
private theorem checked2624_2640 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2640) :
    checkRoot i = true :=
  replay_split checked2624_2632 checked2632_2640 i hl hh
private theorem checked2640_2644 (i : Nat) (hl : 2640 ≤ i) (hh : i < 2644) :
    checkRoot i = true :=
  checkBlock_sound (start := 2640) (count := 4) rfl i hl hh
private theorem checked2644_2648 (i : Nat) (hl : 2644 ≤ i) (hh : i < 2648) :
    checkRoot i = true :=
  checkBlock_sound (start := 2644) (count := 4) rfl i hl hh
private theorem checked2640_2648 (i : Nat) (hl : 2640 ≤ i) (hh : i < 2648) :
    checkRoot i = true :=
  replay_split checked2640_2644 checked2644_2648 i hl hh
private theorem checked2648_2652 (i : Nat) (hl : 2648 ≤ i) (hh : i < 2652) :
    checkRoot i = true :=
  checkBlock_sound (start := 2648) (count := 4) rfl i hl hh
private theorem checked2652_2656 (i : Nat) (hl : 2652 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  checkBlock_sound (start := 2652) (count := 4) rfl i hl hh
private theorem checked2648_2656 (i : Nat) (hl : 2648 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  replay_split checked2648_2652 checked2652_2656 i hl hh
private theorem checked2640_2656 (i : Nat) (hl : 2640 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  replay_split checked2640_2648 checked2648_2656 i hl hh
private theorem checked2624_2656 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  replay_split checked2624_2640 checked2640_2656 i hl hh
private theorem checked2656_2660 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2660) :
    checkRoot i = true :=
  checkBlock_sound (start := 2656) (count := 4) rfl i hl hh
private theorem checked2660_2664 (i : Nat) (hl : 2660 ≤ i) (hh : i < 2664) :
    checkRoot i = true :=
  checkBlock_sound (start := 2660) (count := 4) rfl i hl hh
private theorem checked2656_2664 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2664) :
    checkRoot i = true :=
  replay_split checked2656_2660 checked2660_2664 i hl hh
private theorem checked2664_2668 (i : Nat) (hl : 2664 ≤ i) (hh : i < 2668) :
    checkRoot i = true :=
  checkBlock_sound (start := 2664) (count := 4) rfl i hl hh
private theorem checked2668_2672 (i : Nat) (hl : 2668 ≤ i) (hh : i < 2672) :
    checkRoot i = true :=
  checkBlock_sound (start := 2668) (count := 4) rfl i hl hh
private theorem checked2664_2672 (i : Nat) (hl : 2664 ≤ i) (hh : i < 2672) :
    checkRoot i = true :=
  replay_split checked2664_2668 checked2668_2672 i hl hh
private theorem checked2656_2672 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2672) :
    checkRoot i = true :=
  replay_split checked2656_2664 checked2664_2672 i hl hh
private theorem checked2672_2676 (i : Nat) (hl : 2672 ≤ i) (hh : i < 2676) :
    checkRoot i = true :=
  checkBlock_sound (start := 2672) (count := 4) rfl i hl hh
private theorem checked2676_2680 (i : Nat) (hl : 2676 ≤ i) (hh : i < 2680) :
    checkRoot i = true :=
  checkBlock_sound (start := 2676) (count := 4) rfl i hl hh
private theorem checked2672_2680 (i : Nat) (hl : 2672 ≤ i) (hh : i < 2680) :
    checkRoot i = true :=
  replay_split checked2672_2676 checked2676_2680 i hl hh
private theorem checked2680_2684 (i : Nat) (hl : 2680 ≤ i) (hh : i < 2684) :
    checkRoot i = true :=
  checkBlock_sound (start := 2680) (count := 4) rfl i hl hh
private theorem checked2684_2688 (i : Nat) (hl : 2684 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  checkBlock_sound (start := 2684) (count := 4) rfl i hl hh
private theorem checked2680_2688 (i : Nat) (hl : 2680 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2680_2684 checked2684_2688 i hl hh
private theorem checked2672_2688 (i : Nat) (hl : 2672 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2672_2680 checked2680_2688 i hl hh
private theorem checked2656_2688 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2656_2672 checked2672_2688 i hl hh
private theorem checked2624_2688 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2624_2656 checked2656_2688 i hl hh
private theorem checked2560_2688 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2560_2624 checked2624_2688 i hl hh

theorem covered (i : Nat) (hl : 2560 ≤ i)
    (hh : i < 2688) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2560_2688 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2560
