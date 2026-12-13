/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2560
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2560.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2560

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3844), (1, leaf 3845), (3, leaf 3846), (7, leaf 3847), (15, leaf 3841)],
  branch [(0, leaf 3848), (1, leaf 3849)],
  branch [(0, leaf 3837), (1, leaf 3838), (3, leaf 3839), (7, leaf 3840), (15, leaf 3841)],
  branch [(0, leaf 3850), (1, leaf 3851), (3, leaf 3852), (7, leaf 3853), (15, leaf 3854)],
  branch [(0, leaf 3855), (1, leaf 3856), (3, leaf 3857), (7, leaf 3858), (15, leaf 3859)],
  branch [(0, leaf 3860), (1, leaf 3861)],
  branch [(0, leaf 3862), (1, leaf 3863)],
  branch [(0, leaf 3860), (1, leaf 3864), (3, leaf 3865), (7, leaf 3866), (15, leaf 3867)],
  branch [(0, leaf 3868), (1, leaf 3869)],
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3870), (1, leaf 3871), (3, leaf 3872), (7, leaf 3873), (15, leaf 3841)],
  branch [(0, leaf 3848), (1, leaf 3849)],
  branch [(0, leaf 3874), (1, leaf 3863)],
  branch [(0, leaf 3837), (1, leaf 3838), (3, leaf 3839), (7, leaf 3840), (15, leaf 3841)],
  branch [(0, leaf 3848), (1, leaf 3849)],
  branch [(0, leaf 3875), (1, leaf 3863)],
  branch [(0, leaf 3850), (1, leaf 3851), (3, leaf 3852), (7, leaf 3853), (15, leaf 3854)],
  branch [(0, leaf 3860), (1, leaf 3861)],
  branch [(0, leaf 3876), (1, leaf 3877)],
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3878), (1, leaf 3879), (2, leaf 3880), (3, leaf 3881), (7, leaf 3882), (15, leaf 3841)],
  branch [(0, leaf 3848), (1, leaf 3849)],
  branch [(0, leaf 3883), (128, leaf 3884), (129, leaf 3885), (131, leaf 3886)],
  branch [(0, leaf 3887), (1, leaf 3888)],
  branch [(0, leaf 3889), (1, leaf 3890)],
  branch [(0, leaf 3891), (1, leaf 3892)],
  branch [(0, leaf 3889), (1, leaf 3890)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3891), (1, leaf 3892)],
  branch [(0, leaf 3895), (1, leaf 3896)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3891), (1, leaf 3892)],
  branch [(0, leaf 3895), (1, leaf 3896)],
  branch [(0, leaf 3891), (1, leaf 3897)],
  branch [(0, leaf 3898), (1, leaf 3899)],
  branch [(0, leaf 3891), (1, leaf 3900)],
  branch [(0, leaf 3901), (1, leaf 3888)],
  branch [(0, leaf 3887), (1, leaf 3888)],
  branch [(0, leaf 3889), (1, leaf 3890)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3891), (1, leaf 3892)],
  branch [(0, leaf 3895), (1, leaf 3896)],
  branch [(0, leaf 3889), (1, leaf 3890)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3891), (1, leaf 3892)],
  branch [(0, leaf 3895), (1, leaf 3896)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3891), (1, leaf 3892)],
  branch [(0, leaf 3902), (1, leaf 3888)],
  branch [(0, leaf 3887), (1, leaf 3888)],
  branch [(0, leaf 3889), (1, leaf 3890)],
  branch [(0, leaf 3891), (1, leaf 3892)],
  branch [(0, leaf 3903), (128, leaf 3904), (129, leaf 3888)],
  branch [(0, leaf 3905), (1, leaf 3906)],
  branch [(0, leaf 3907), (1, leaf 3908)],
  branch [(0, leaf 3909), (1, leaf 3910)],
  branch [(0, leaf 3911), (1, leaf 3912)],
  branch [(0, leaf 3913), (1, leaf 3914)],
  branch [(0, leaf 3905), (1, leaf 3906)],
  branch [(0, leaf 3915), (1, leaf 3910)],
  branch [(0, leaf 3911), (1, leaf 3912)],
  branch [(0, leaf 3905), (1, leaf 3906)],
  branch [(0, leaf 3916), (1, leaf 3906)],
  branch [(0, leaf 3917), (1, leaf 3906)],
  branch [(0, leaf 3918), (1, leaf 3906)],
  branch [(0, leaf 3919), (1, leaf 3908)],
  branch [(0, leaf 3907), (1, leaf 3908)],
  branch [(0, leaf 3909), (1, leaf 3910)],
  branch [(0, leaf 3911), (1, leaf 3912)],
  branch [(0, leaf 3913), (1, leaf 3914)],
  branch [(0, leaf 3905), (1, leaf 3906)],
  branch [(0, leaf 3920), (128, leaf 3921), (129, leaf 3908)],
  branch [(0, leaf 3922), (1, leaf 3923)],
  branch [(0, leaf 3924), (1, leaf 3925), (3, leaf 3926), (7, leaf 3927), (15, leaf 3928)],
  branch [(0, leaf 3929), (1, leaf 3930)],
  branch [(0, leaf 3931), (1, leaf 3932)],
  branch [(0, leaf 3933), (1, leaf 3934), (3, leaf 3935), (7, leaf 3936), (15, leaf 3758)],
  branch [(0, leaf 3937), (1, leaf 3795)],
  branch [(0, leaf 3922), (1, leaf 3923)],
  branch [(0, leaf 3938), (1, leaf 3939), (3, leaf 3940), (7, leaf 3941), (15, leaf 3758)],
  branch [(0, leaf 3922), (1, leaf 3923)],
  branch [(0, leaf 3924), (1, leaf 3925), (3, leaf 3926), (7, leaf 3927), (15, leaf 3928)],
  branch [(0, leaf 3942), (1, leaf 3943)],
  branch [(0, leaf 3929), (1, leaf 3930)],
  branch [(0, leaf 3931), (1, leaf 3932)],
  branch [(0, leaf 3799), (1, leaf 3800), (2, leaf 3944), (3, leaf 3802), (7, leaf 3945), (15, leaf 3758)],
  branch [(0, leaf 3937), (1, leaf 3795)],
  branch [(0, leaf 3922), (1, leaf 3923)],
  branch [(0, leaf 3946), (128, leaf 3947), (129, leaf 3948), (131, leaf 3949)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 3951), (1, leaf 3827)],
  branch [(0, leaf 3952), (1, leaf 3888)],
  branch [(0, leaf 3953), (1, leaf 3888)],
  branch [(0, leaf 3954), (1, leaf 3811)],
  branch [(0, leaf 3955), (1, leaf 3818)],
  branch [(0, leaf 3956), (1, leaf 3813)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 3953), (1, leaf 3888)],
  branch [(0, leaf 3954), (1, leaf 3811)],
  branch [(0, leaf 3955), (1, leaf 3818)],
  branch [(0, leaf 3956), (1, leaf 3813)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 3954), (1, leaf 3811)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 3951), (1, leaf 3827)],
  branch [(0, leaf 3957), (1, leaf 3888)],
  branch [(0, leaf 3952), (1, leaf 3888)],
  branch [(0, leaf 3953), (1, leaf 3888)],
  branch [(0, leaf 3954), (1, leaf 3811)],
  branch [(0, leaf 3955), (1, leaf 3818)],
  branch [(0, leaf 3956), (1, leaf 3813)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 3958), (128, leaf 3836), (129, leaf 3888)],
  branch [(0, leaf 3959), (1, leaf 3896)],
  branch [(0, leaf 3960), (1, leaf 3961)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3959), (1, leaf 3896)],
  branch [(0, leaf 3891), (1, leaf 3962)],
  branch [(0, leaf 3959), (1, leaf 3896)],
  branch [(0, leaf 3901), (1, leaf 3888)],
  branch [(0, leaf 3887), (1, leaf 3888)],
  branch [(0, leaf 3963), (1, leaf 3961)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2560 ≤ i)
    (hh : i < 2688) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2560_2688 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2560
