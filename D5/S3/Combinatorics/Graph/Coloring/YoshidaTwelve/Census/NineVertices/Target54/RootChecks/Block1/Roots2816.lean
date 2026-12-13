/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2816
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2816.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2816

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4067), (1, leaf 4049)],
  branch [(0, leaf 4050), (1, leaf 4047)],
  branch [(0, leaf 4051), (1, leaf 4052)],
  branch [(0, leaf 4053), (1, leaf 4054)],
  branch [(0, leaf 4048), (1, leaf 4049)],
  branch [(0, leaf 4050), (1, leaf 4047)],
  branch [(0, leaf 4051), (1, leaf 4052)],
  branch [(0, leaf 4053), (1, leaf 4054)],
  branch [(0, leaf 4046), (1, leaf 4047)],
  branch [(0, leaf 4057), (1, leaf 4052)],
  branch [(0, leaf 4055), (1, leaf 4054)],
  branch [(0, leaf 4058), (1, leaf 4052)],
  branch [(0, leaf 4056), (1, leaf 4054)],
  branch [(0, leaf 4059), (1, leaf 4060)],
  branch [(0, leaf 4061), (1, leaf 4054)],
  branch [(0, leaf 4068), (1, leaf 4066)],
  branch [(0, leaf 4065), (1, leaf 4066)],
  branch [(0, leaf 4067), (1, leaf 4049)],
  branch [(0, leaf 4050), (1, leaf 4047)],
  branch [(0, leaf 4051), (1, leaf 4052)],
  branch [(0, leaf 4053), (1, leaf 4054)],
  branch [(0, leaf 4069), (128, leaf 4070), (129, leaf 4066)],
  branch [(0, leaf 4071), (1, leaf 4072), (3, leaf 4073)],
  branch [(0, leaf 4074), (1, leaf 4075)],
  branch [(0, leaf 4076), (1, leaf 4077)],
  branch [(0, leaf 4078), (1, leaf 4077)],
  branch [(0, leaf 4071), (1, leaf 4072), (3, leaf 4073)],
  branch [(0, leaf 4079), (1, leaf 4080)],
  branch [(0, leaf 4079), (1, leaf 4080)],
  branch [(0, leaf 4071), (1, leaf 4081), (3, leaf 4073)],
  branch [(0, leaf 4082), (1, leaf 4083)],
  branch [(0, leaf 4084), (1, leaf 4085)],
  branch [(0, leaf 4086), (1, leaf 4087)],
  branch [(0, leaf 4076), (1, leaf 4077)],
  branch [(0, leaf 4078), (1, leaf 4077)],
  branch [(0, leaf 4071), (1, leaf 4072), (3, leaf 4073)],
  branch [(0, leaf 4079), (1, leaf 4080)],
  branch [(0, leaf 4088), (1, leaf 4089)],
  branch [(0, leaf 4086), (1, leaf 4087)],
  branch [(0, leaf 4076), (1, leaf 4077)],
  branch [(0, leaf 4090), (128, leaf 4091), (129, leaf 4092), (131, leaf 4093)],
  branch [(0, leaf 4094), (1, leaf 4095)],
  branch [(0, leaf 4096), (1, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4096), (1, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4098), (1, leaf 4106)],
  branch [(0, leaf 4107), (1, leaf 4108)],
  branch [(0, leaf 4094), (1, leaf 4095)],
  branch [(0, leaf 4096), (1, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4094), (1, leaf 4095)],
  branch [(0, leaf 4096), (1, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4096), (1, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4109), (1, leaf 4110)],
  branch [(0, leaf 4107), (1, leaf 4108)],
  branch [(0, leaf 4094), (1, leaf 4095)],
  branch [(0, leaf 4096), (1, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4111), (128, leaf 4112), (129, leaf 4110)],
  branch [(0, leaf 4113), (1, leaf 4114)],
  branch [(0, leaf 4115), (1, leaf 4116)],
  branch [(0, leaf 4117), (1, leaf 4118)],
  branch [(0, leaf 4119), (1, leaf 4116)],
  branch [(0, leaf 4120), (1, leaf 4121)],
  branch [(0, leaf 4122), (1, leaf 4123)],
  branch [(0, leaf 4117), (1, leaf 4124)],
  branch [(0, leaf 4125), (1, leaf 4126)],
  branch [(0, leaf 4127), (1, leaf 4114)],
  branch [(0, leaf 4115), (1, leaf 4116)],
  branch [(0, leaf 4117), (1, leaf 4118)],
  branch [(0, leaf 4113), (1, leaf 4114)],
  branch [(0, leaf 4115), (1, leaf 4116)],
  branch [(0, leaf 4117), (1, leaf 4118)],
  branch [(0, leaf 4128), (1, leaf 4126)],
  branch [(0, leaf 4125), (1, leaf 4126)],
  branch [(0, leaf 4127), (1, leaf 4114)],
  branch [(0, leaf 4115), (1, leaf 4116)],
  branch [(0, leaf 4117), (1, leaf 4118)],
  branch [(0, leaf 4129), (128, leaf 4130), (129, leaf 4126)],
  branch [(0, leaf 4131), (1, leaf 4132)],
  branch [(0, leaf 4133), (1, leaf 4052)],
  branch [(0, leaf 4131), (1, leaf 4134)],
  branch [(0, leaf 4133), (1, leaf 4052)],
  branch [(0, leaf 4135), (1, leaf 4054)],
  branch [(0, leaf 4133), (1, leaf 4052)],
  branch [(0, leaf 4136), (1, leaf 4060)],
  branch [(0, leaf 4137), (1, leaf 4138)],
  branch [(0, leaf 4139), (1, leaf 4138)],
  branch [(0, leaf 4131), (1, leaf 4132)],
  branch [(0, leaf 4133), (1, leaf 4052)],
  branch [(0, leaf 4131), (1, leaf 4132)],
  branch [(0, leaf 4133), (1, leaf 4052)],
  branch [(0, leaf 4140), (1, leaf 4138)],
  branch [(0, leaf 4137), (1, leaf 4138)],
  branch [(0, leaf 4139), (1, leaf 4138)],
  branch [(0, leaf 4131), (1, leaf 4132)],
  branch [(0, leaf 4133), (1, leaf 4052)],
  branch [(0, leaf 4141), (128, leaf 4070), (129, leaf 4138)],
  branch [(0, leaf 4142), (1, leaf 4066)],
  branch [(0, leaf 4143), (1, leaf 4047)],
  branch [(0, leaf 4144), (1, leaf 4054)],
  branch [(0, leaf 4145), (1, leaf 4049)],
  branch [(0, leaf 4143), (1, leaf 4047)],
  branch [(0, leaf 4146), (1, leaf 4052)],
  branch [(0, leaf 4144), (1, leaf 4054)],
  branch [(0, leaf 4143), (1, leaf 4047)],
  branch [(0, leaf 4146), (1, leaf 4052)],
  branch [(0, leaf 4146), (1, leaf 4052)],
  branch [(0, leaf 4144), (1, leaf 4054)],
  branch [(0, leaf 4059), (1, leaf 4060)],
  branch [(0, leaf 4144), (1, leaf 4054)],
  branch [(0, leaf 4147), (1, leaf 4066)],
  branch [(0, leaf 4142), (1, leaf 4066)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2816) (leaf 0))

private theorem checked2816_2820 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2820) :
    checkRoot i = true :=
  checkBlock_sound (start := 2816) (count := 4) rfl i hl hh
private theorem checked2820_2824 (i : Nat) (hl : 2820 ≤ i) (hh : i < 2824) :
    checkRoot i = true :=
  checkBlock_sound (start := 2820) (count := 4) rfl i hl hh
private theorem checked2816_2824 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2824) :
    checkRoot i = true :=
  replay_split checked2816_2820 checked2820_2824 i hl hh
private theorem checked2824_2828 (i : Nat) (hl : 2824 ≤ i) (hh : i < 2828) :
    checkRoot i = true :=
  checkBlock_sound (start := 2824) (count := 4) rfl i hl hh
private theorem checked2828_2832 (i : Nat) (hl : 2828 ≤ i) (hh : i < 2832) :
    checkRoot i = true :=
  checkBlock_sound (start := 2828) (count := 4) rfl i hl hh
private theorem checked2824_2832 (i : Nat) (hl : 2824 ≤ i) (hh : i < 2832) :
    checkRoot i = true :=
  replay_split checked2824_2828 checked2828_2832 i hl hh
private theorem checked2816_2832 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2832) :
    checkRoot i = true :=
  replay_split checked2816_2824 checked2824_2832 i hl hh
private theorem checked2832_2836 (i : Nat) (hl : 2832 ≤ i) (hh : i < 2836) :
    checkRoot i = true :=
  checkBlock_sound (start := 2832) (count := 4) rfl i hl hh
private theorem checked2836_2840 (i : Nat) (hl : 2836 ≤ i) (hh : i < 2840) :
    checkRoot i = true :=
  checkBlock_sound (start := 2836) (count := 4) rfl i hl hh
private theorem checked2832_2840 (i : Nat) (hl : 2832 ≤ i) (hh : i < 2840) :
    checkRoot i = true :=
  replay_split checked2832_2836 checked2836_2840 i hl hh
private theorem checked2840_2844 (i : Nat) (hl : 2840 ≤ i) (hh : i < 2844) :
    checkRoot i = true :=
  checkBlock_sound (start := 2840) (count := 4) rfl i hl hh
private theorem checked2844_2848 (i : Nat) (hl : 2844 ≤ i) (hh : i < 2848) :
    checkRoot i = true :=
  checkBlock_sound (start := 2844) (count := 4) rfl i hl hh
private theorem checked2840_2848 (i : Nat) (hl : 2840 ≤ i) (hh : i < 2848) :
    checkRoot i = true :=
  replay_split checked2840_2844 checked2844_2848 i hl hh
private theorem checked2832_2848 (i : Nat) (hl : 2832 ≤ i) (hh : i < 2848) :
    checkRoot i = true :=
  replay_split checked2832_2840 checked2840_2848 i hl hh
private theorem checked2816_2848 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2848) :
    checkRoot i = true :=
  replay_split checked2816_2832 checked2832_2848 i hl hh
private theorem checked2848_2852 (i : Nat) (hl : 2848 ≤ i) (hh : i < 2852) :
    checkRoot i = true :=
  checkBlock_sound (start := 2848) (count := 4) rfl i hl hh
private theorem checked2852_2856 (i : Nat) (hl : 2852 ≤ i) (hh : i < 2856) :
    checkRoot i = true :=
  checkBlock_sound (start := 2852) (count := 4) rfl i hl hh
private theorem checked2848_2856 (i : Nat) (hl : 2848 ≤ i) (hh : i < 2856) :
    checkRoot i = true :=
  replay_split checked2848_2852 checked2852_2856 i hl hh
private theorem checked2856_2860 (i : Nat) (hl : 2856 ≤ i) (hh : i < 2860) :
    checkRoot i = true :=
  checkBlock_sound (start := 2856) (count := 4) rfl i hl hh
private theorem checked2860_2864 (i : Nat) (hl : 2860 ≤ i) (hh : i < 2864) :
    checkRoot i = true :=
  checkBlock_sound (start := 2860) (count := 4) rfl i hl hh
private theorem checked2856_2864 (i : Nat) (hl : 2856 ≤ i) (hh : i < 2864) :
    checkRoot i = true :=
  replay_split checked2856_2860 checked2860_2864 i hl hh
private theorem checked2848_2864 (i : Nat) (hl : 2848 ≤ i) (hh : i < 2864) :
    checkRoot i = true :=
  replay_split checked2848_2856 checked2856_2864 i hl hh
private theorem checked2864_2868 (i : Nat) (hl : 2864 ≤ i) (hh : i < 2868) :
    checkRoot i = true :=
  checkBlock_sound (start := 2864) (count := 4) rfl i hl hh
private theorem checked2868_2872 (i : Nat) (hl : 2868 ≤ i) (hh : i < 2872) :
    checkRoot i = true :=
  checkBlock_sound (start := 2868) (count := 4) rfl i hl hh
private theorem checked2864_2872 (i : Nat) (hl : 2864 ≤ i) (hh : i < 2872) :
    checkRoot i = true :=
  replay_split checked2864_2868 checked2868_2872 i hl hh
private theorem checked2872_2876 (i : Nat) (hl : 2872 ≤ i) (hh : i < 2876) :
    checkRoot i = true :=
  checkBlock_sound (start := 2872) (count := 4) rfl i hl hh
private theorem checked2876_2880 (i : Nat) (hl : 2876 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  checkBlock_sound (start := 2876) (count := 4) rfl i hl hh
private theorem checked2872_2880 (i : Nat) (hl : 2872 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  replay_split checked2872_2876 checked2876_2880 i hl hh
private theorem checked2864_2880 (i : Nat) (hl : 2864 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  replay_split checked2864_2872 checked2872_2880 i hl hh
private theorem checked2848_2880 (i : Nat) (hl : 2848 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  replay_split checked2848_2864 checked2864_2880 i hl hh
private theorem checked2816_2880 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  replay_split checked2816_2848 checked2848_2880 i hl hh
private theorem checked2880_2884 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2884) :
    checkRoot i = true :=
  checkBlock_sound (start := 2880) (count := 4) rfl i hl hh
private theorem checked2884_2888 (i : Nat) (hl : 2884 ≤ i) (hh : i < 2888) :
    checkRoot i = true :=
  checkBlock_sound (start := 2884) (count := 4) rfl i hl hh
private theorem checked2880_2888 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2888) :
    checkRoot i = true :=
  replay_split checked2880_2884 checked2884_2888 i hl hh
private theorem checked2888_2892 (i : Nat) (hl : 2888 ≤ i) (hh : i < 2892) :
    checkRoot i = true :=
  checkBlock_sound (start := 2888) (count := 4) rfl i hl hh
private theorem checked2892_2896 (i : Nat) (hl : 2892 ≤ i) (hh : i < 2896) :
    checkRoot i = true :=
  checkBlock_sound (start := 2892) (count := 4) rfl i hl hh
private theorem checked2888_2896 (i : Nat) (hl : 2888 ≤ i) (hh : i < 2896) :
    checkRoot i = true :=
  replay_split checked2888_2892 checked2892_2896 i hl hh
private theorem checked2880_2896 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2896) :
    checkRoot i = true :=
  replay_split checked2880_2888 checked2888_2896 i hl hh
private theorem checked2896_2900 (i : Nat) (hl : 2896 ≤ i) (hh : i < 2900) :
    checkRoot i = true :=
  checkBlock_sound (start := 2896) (count := 4) rfl i hl hh
private theorem checked2900_2904 (i : Nat) (hl : 2900 ≤ i) (hh : i < 2904) :
    checkRoot i = true :=
  checkBlock_sound (start := 2900) (count := 4) rfl i hl hh
private theorem checked2896_2904 (i : Nat) (hl : 2896 ≤ i) (hh : i < 2904) :
    checkRoot i = true :=
  replay_split checked2896_2900 checked2900_2904 i hl hh
private theorem checked2904_2908 (i : Nat) (hl : 2904 ≤ i) (hh : i < 2908) :
    checkRoot i = true :=
  checkBlock_sound (start := 2904) (count := 4) rfl i hl hh
private theorem checked2908_2912 (i : Nat) (hl : 2908 ≤ i) (hh : i < 2912) :
    checkRoot i = true :=
  checkBlock_sound (start := 2908) (count := 4) rfl i hl hh
private theorem checked2904_2912 (i : Nat) (hl : 2904 ≤ i) (hh : i < 2912) :
    checkRoot i = true :=
  replay_split checked2904_2908 checked2908_2912 i hl hh
private theorem checked2896_2912 (i : Nat) (hl : 2896 ≤ i) (hh : i < 2912) :
    checkRoot i = true :=
  replay_split checked2896_2904 checked2904_2912 i hl hh
private theorem checked2880_2912 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2912) :
    checkRoot i = true :=
  replay_split checked2880_2896 checked2896_2912 i hl hh
private theorem checked2912_2916 (i : Nat) (hl : 2912 ≤ i) (hh : i < 2916) :
    checkRoot i = true :=
  checkBlock_sound (start := 2912) (count := 4) rfl i hl hh
private theorem checked2916_2920 (i : Nat) (hl : 2916 ≤ i) (hh : i < 2920) :
    checkRoot i = true :=
  checkBlock_sound (start := 2916) (count := 4) rfl i hl hh
private theorem checked2912_2920 (i : Nat) (hl : 2912 ≤ i) (hh : i < 2920) :
    checkRoot i = true :=
  replay_split checked2912_2916 checked2916_2920 i hl hh
private theorem checked2920_2924 (i : Nat) (hl : 2920 ≤ i) (hh : i < 2924) :
    checkRoot i = true :=
  checkBlock_sound (start := 2920) (count := 4) rfl i hl hh
private theorem checked2924_2928 (i : Nat) (hl : 2924 ≤ i) (hh : i < 2928) :
    checkRoot i = true :=
  checkBlock_sound (start := 2924) (count := 4) rfl i hl hh
private theorem checked2920_2928 (i : Nat) (hl : 2920 ≤ i) (hh : i < 2928) :
    checkRoot i = true :=
  replay_split checked2920_2924 checked2924_2928 i hl hh
private theorem checked2912_2928 (i : Nat) (hl : 2912 ≤ i) (hh : i < 2928) :
    checkRoot i = true :=
  replay_split checked2912_2920 checked2920_2928 i hl hh
private theorem checked2928_2932 (i : Nat) (hl : 2928 ≤ i) (hh : i < 2932) :
    checkRoot i = true :=
  checkBlock_sound (start := 2928) (count := 4) rfl i hl hh
private theorem checked2932_2936 (i : Nat) (hl : 2932 ≤ i) (hh : i < 2936) :
    checkRoot i = true :=
  checkBlock_sound (start := 2932) (count := 4) rfl i hl hh
private theorem checked2928_2936 (i : Nat) (hl : 2928 ≤ i) (hh : i < 2936) :
    checkRoot i = true :=
  replay_split checked2928_2932 checked2932_2936 i hl hh
private theorem checked2936_2940 (i : Nat) (hl : 2936 ≤ i) (hh : i < 2940) :
    checkRoot i = true :=
  checkBlock_sound (start := 2936) (count := 4) rfl i hl hh
private theorem checked2940_2944 (i : Nat) (hl : 2940 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  checkBlock_sound (start := 2940) (count := 4) rfl i hl hh
private theorem checked2936_2944 (i : Nat) (hl : 2936 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2936_2940 checked2940_2944 i hl hh
private theorem checked2928_2944 (i : Nat) (hl : 2928 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2928_2936 checked2936_2944 i hl hh
private theorem checked2912_2944 (i : Nat) (hl : 2912 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2912_2928 checked2928_2944 i hl hh
private theorem checked2880_2944 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2880_2912 checked2912_2944 i hl hh
private theorem checked2816_2944 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2816_2880 checked2880_2944 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2816 ≤ i)
    (hh : i < 2944) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2816_2944 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2816
