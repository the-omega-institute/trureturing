/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2688
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2688.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2688

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3959), (1, leaf 3896)],
  branch [(0, leaf 3959), (1, leaf 3896)],
  branch [(0, leaf 3964), (1, leaf 3888)],
  branch [(0, leaf 3901), (1, leaf 3888)],
  branch [(0, leaf 3887), (1, leaf 3888)],
  branch [(0, leaf 3963), (1, leaf 3961)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3959), (1, leaf 3896)],
  branch [(0, leaf 3965), (128, leaf 3966), (129, leaf 3888)],
  branch [(0, leaf 3967), (1, leaf 3788)],
  branch [(0, leaf 3968), (1, leaf 3969)],
  branch [(0, leaf 3970), (1, leaf 3971), (3, leaf 3972), (7, leaf 3973), (15, leaf 3758)],
  branch [(0, leaf 3974), (1, leaf 3760)],
  branch [(0, leaf 3975), (1, leaf 3795)],
  branch [(0, leaf 3976), (1, leaf 3977), (3, leaf 3978), (7, leaf 3979), (15, leaf 3776)],
  branch [(0, leaf 3980), (1, leaf 3981), (3, leaf 3982), (7, leaf 3983), (15, leaf 3770)],
  branch [(0, leaf 3984), (1, leaf 3778)],
  branch [(0, leaf 3985), (1, leaf 3760)],
  branch [(0, leaf 3986), (1, leaf 3798)],
  branch [(0, leaf 3975), (1, leaf 3795)],
  branch [(0, leaf 3974), (1, leaf 3760)],
  branch [(0, leaf 3987), (1, leaf 3831)],
  branch [(0, leaf 3988), (1, leaf 3809)],
  branch [(0, leaf 3989), (1, leaf 3811)],
  branch [(0, leaf 3990), (1, leaf 3818)],
  branch [(0, leaf 3991), (1, leaf 3813)],
  branch [(0, leaf 3992), (1, leaf 3815)],
  branch [(0, leaf 3991), (1, leaf 3813)],
  branch [(0, leaf 3821), (1, leaf 3818)],
  branch [(0, leaf 3991), (1, leaf 3813)],
  branch [(0, leaf 3826), (1, leaf 3827)],
  branch [(0, leaf 3993), (1, leaf 3831)],
  branch [(0, leaf 3988), (1, leaf 3809)],
  branch [(0, leaf 3989), (1, leaf 3811)],
  branch [(0, leaf 3991), (1, leaf 3813)],
  branch [(0, leaf 3992), (1, leaf 3815)],
  branch [(0, leaf 3994), (128, leaf 3836), (129, leaf 3831)],
  branch [(0, leaf 3995), (1, leaf 3996)],
  branch [(0, leaf 3997), (1, leaf 3998)],
  branch [(0, leaf 3999), (1, leaf 4000), (3, leaf 4001), (7, leaf 4002), (15, leaf 4003)],
  branch [(0, leaf 4004), (1, leaf 4005)],
  branch [(0, leaf 4006), (1, leaf 4007)],
  branch [(0, leaf 4008), (1, leaf 4009)],
  branch [(0, leaf 3997), (1, leaf 3998)],
  branch [(0, leaf 4010), (1, leaf 4011), (3, leaf 4012), (7, leaf 4013), (15, leaf 4003)],
  branch [(0, leaf 4004), (1, leaf 4005)],
  branch [(0, leaf 4006), (1, leaf 4007)],
  branch [(0, leaf 4008), (1, leaf 4009)],
  branch [(0, leaf 4014), (1, leaf 4015)],
  branch [(0, leaf 3995), (1, leaf 3996)],
  branch [(0, leaf 3997), (1, leaf 3998)],
  branch [(0, leaf 4008), (1, leaf 4009)],
  branch [(0, leaf 3868), (1, leaf 4016)],
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3848), (1, leaf 3849)],
  branch [(0, leaf 3850), (1, leaf 3851), (3, leaf 3852), (7, leaf 3853), (15, leaf 3854)],
  branch [(0, leaf 3860), (1, leaf 3861)],
  branch [(0, leaf 4017), (1, leaf 4018)],
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3878), (1, leaf 3879), (2, leaf 3880), (3, leaf 3881), (7, leaf 4019), (15, leaf 3841)],
  branch [(0, leaf 3848), (1, leaf 3849)],
  branch [(0, leaf 4020), (128, leaf 3884), (129, leaf 3885), (131, leaf 4021)],
  branch [(0, leaf 4022), (1, leaf 3888)],
  branch [(0, leaf 4023), (1, leaf 4024)],
  branch [(0, leaf 4025), (1, leaf 3888)],
  branch [(0, leaf 4023), (1, leaf 4024)],
  branch [(0, leaf 4026), (1, leaf 4027)],
  branch [(0, leaf 4028), (1, leaf 4029)],
  branch [(0, leaf 4026), (1, leaf 4027)],
  branch [(0, leaf 4030), (1, leaf 4031)],
  branch [(0, leaf 4032), (1, leaf 3888)],
  branch [(0, leaf 4022), (1, leaf 3888)],
  branch [(0, leaf 4025), (1, leaf 3888)],
  branch [(0, leaf 4028), (1, leaf 4029)],
  branch [(0, leaf 3901), (1, leaf 3888)],
  branch [(0, leaf 3887), (1, leaf 3888)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3893), (1, leaf 3894)],
  branch [(0, leaf 3891), (1, leaf 3892)],
  branch [(0, leaf 3902), (1, leaf 3888)],
  branch [(0, leaf 3887), (1, leaf 3888)],
  branch [(0, leaf 3889), (1, leaf 3890)],
  branch [(0, leaf 3891), (1, leaf 3892)],
  branch [(0, leaf 3903), (128, leaf 3904), (129, leaf 3888)],
  branch [(0, leaf 4033), (1, leaf 4034)],
  branch [(0, leaf 4035), (1, leaf 4036)],
  branch [(0, leaf 3957), (1, leaf 4034)],
  branch [(0, leaf 4033), (1, leaf 4034)],
  branch [(0, leaf 4035), (1, leaf 4036)],
  branch [(0, leaf 4037), (128, leaf 4038), (129, leaf 4034)],
  branch [(0, leaf 4039), (1, leaf 3908)],
  branch [(0, leaf 4040), (1, leaf 3908)],
  branch [(0, leaf 4039), (1, leaf 3908)],
  branch [(0, leaf 4041), (1, leaf 3906)],
  branch [(0, leaf 3929), (1, leaf 3930)],
  branch [(0, leaf 3942), (1, leaf 3943)],
  branch [(0, leaf 3929), (1, leaf 3930)],
  branch [(0, leaf 3922), (1, leaf 3923)],
  branch [(0, leaf 3952), (1, leaf 3888)],
  branch [(0, leaf 3957), (1, leaf 3888)],
  branch [(0, leaf 3952), (1, leaf 3888)],
  branch [(0, leaf 3950), (1, leaf 3815)],
  branch [(0, leaf 4042), (1, leaf 3888)],
  branch [(0, leaf 4043), (2, leaf 4044)],
  branch [(0, leaf 4045), (128, leaf 3966), (129, leaf 3888)],
  branch [(0, leaf 3957), (1, leaf 4034)],
  branch [(0, leaf 4046), (1, leaf 4047)],
  branch [(0, leaf 4048), (1, leaf 4049)],
  branch [(0, leaf 4050), (1, leaf 4047)],
  branch [(0, leaf 4051), (1, leaf 4052)],
  branch [(0, leaf 4053), (1, leaf 4054)],
  branch [(0, leaf 4055), (1, leaf 4054)],
  branch [(0, leaf 4056), (1, leaf 4054)],
  branch [(0, leaf 4046), (1, leaf 4047)],
  branch [(0, leaf 4057), (1, leaf 4052)],
  branch [(0, leaf 4058), (1, leaf 4052)],
  branch [(0, leaf 4056), (1, leaf 4054)],
  branch [(0, leaf 4059), (1, leaf 4060)],
  branch [(0, leaf 4061), (1, leaf 4054)],
  branch [(0, leaf 4058), (1, leaf 4052)],
  branch [(0, leaf 4056), (1, leaf 4054)],
  branch [(0, leaf 4059), (1, leaf 4060)],
  branch [(0, leaf 4061), (1, leaf 4054)],
  branch [(0, leaf 4059), (1, leaf 4062)],
  branch [(0, leaf 4061), (1, leaf 4054)],
  branch [(0, leaf 4063), (1, leaf 4064)],
  branch [(0, leaf 4065), (1, leaf 4066)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2688 ≤ i)
    (hh : i < 2816) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2688_2816 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2688
