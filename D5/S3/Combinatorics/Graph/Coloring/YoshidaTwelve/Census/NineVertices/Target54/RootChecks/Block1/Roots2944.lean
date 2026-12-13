/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2944
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2944.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2944

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4145), (1, leaf 4049)],
  branch [(0, leaf 4143), (1, leaf 4047)],
  branch [(0, leaf 4146), (1, leaf 4052)],
  branch [(0, leaf 4144), (1, leaf 4054)],
  branch [(0, leaf 4148), (128, leaf 4070), (129, leaf 4066)],
  branch [(0, leaf 4149), (1, leaf 4085)],
  branch [(0, leaf 4150), (1, leaf 4151)],
  branch [(0, leaf 4152), (1, leaf 4077)],
  branch [(0, leaf 4152), (1, leaf 4077)],
  branch [(0, leaf 4153), (1, leaf 4080)],
  branch [(0, leaf 4150), (1, leaf 4089)],
  branch [(0, leaf 4152), (1, leaf 4077)],
  branch [(0, leaf 4107), (1, leaf 4108)],
  branch [(0, leaf 4094), (1, leaf 4095)],
  branch [(0, leaf 4096), (1, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4094), (1, leaf 4095)],
  branch [(0, leaf 4096), (1, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4109), (1, leaf 4110)],
  branch [(0, leaf 4107), (1, leaf 4108)],
  branch [(0, leaf 4094), (1, leaf 4095)],
  branch [(0, leaf 4096), (1, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4099)],
  branch [(0, leaf 4111), (128, leaf 4112), (129, leaf 4110)],
  branch [(0, leaf 4154), (1, leaf 4155)],
  branch [(0, leaf 4156), (1, leaf 4155)],
  branch [(0, leaf 4154), (1, leaf 4155)],
  branch [(0, leaf 4157), (128, leaf 4158), (129, leaf 4155)],
  branch [(0, leaf 4159), (1, leaf 4126)],
  branch [(0, leaf 4160), (1, leaf 4126)],
  branch [(0, leaf 4159), (1, leaf 4126)],
  branch [(0, leaf 4161), (1, leaf 4116)],
  branch [(0, leaf 4137), (1, leaf 4138)],
  branch [(0, leaf 4140), (1, leaf 4138)],
  branch [(0, leaf 4137), (1, leaf 4138)],
  branch [(0, leaf 4131), (1, leaf 4162)],
  branch [(0, leaf 4133), (1, leaf 4052)],
  branch [(0, leaf 4141), (128, leaf 4070), (129, leaf 4138)],
  branch [(0, leaf 4156), (1, leaf 4155)],
  branch [(0, leaf 4163), (1, leaf 4155), (64, leaf 4164), (128, leaf 4165), (192, leaf 4166)],
  branch [(0, leaf 4167), (1, leaf 4168), (3, leaf 4169), (7, leaf 4170), (15, leaf 2651)],
  branch [(0, leaf 4171), (1, leaf 4172)],
  branch [(0, leaf 4173), (1, leaf 4174)],
  branch [(0, leaf 4175), (1, leaf 4176), (3, leaf 4177), (7, leaf 4178), (15, leaf 2651)],
  branch [(0, leaf 4173), (1, leaf 4179)],
  branch [(0, leaf 4180), (1, leaf 4181), (3, leaf 4182), (7, leaf 4183), (15, leaf 4184)],
  branch [(0, leaf 4185), (1, leaf 4186), (3, leaf 4187), (7, leaf 4188), (15, leaf 4189)],
  branch [(0, leaf 4190), (1, leaf 4191), (3, leaf 4192), (7, leaf 4193), (15, leaf 4194)],
  branch [(0, leaf 4195), (1, leaf 4196)],
  branch [(0, leaf 4197), (1, leaf 4198)],
  branch [(0, leaf 4175), (1, leaf 4176), (3, leaf 4177), (7, leaf 4178), (15, leaf 2651)],
  branch [(0, leaf 4199), (1, leaf 4200)],
  branch [(0, leaf 4180), (1, leaf 4181), (3, leaf 4182), (7, leaf 4183), (15, leaf 4184)],
  branch [(0, leaf 4185), (1, leaf 4186), (3, leaf 4187), (7, leaf 4188), (15, leaf 4189)],
  branch [(0, leaf 4190), (1, leaf 4191), (3, leaf 4192), (7, leaf 4193), (15, leaf 4194)],
  branch [(0, leaf 4201), (1, leaf 4172)],
  branch [(0, leaf 4195), (1, leaf 4202)],
  branch [(0, leaf 4197), (1, leaf 4198)],
  branch [(0, leaf 4185), (1, leaf 4186), (3, leaf 4187), (7, leaf 4188), (15, leaf 4189)],
  branch [(0, leaf 4190), (1, leaf 4191), (3, leaf 4192), (7, leaf 4193), (15, leaf 4194)],
  branch [(0, leaf 4195), (1, leaf 4179)],
  branch [(0, leaf 4197), (1, leaf 4198)],
  branch [(0, leaf 4201), (1, leaf 4203), (3, leaf 4204), (7, leaf 4205), (15, leaf 4189)],
  branch [(0, leaf 4195), (1, leaf 4206), (3, leaf 4207), (7, leaf 4208), (15, leaf 4194)],
  branch [(0, leaf 4197), (1, leaf 4209), (3, leaf 4210), (7, leaf 4211), (15, leaf 4212)],
  branch [(0, leaf 4197), (1, leaf 4198)],
  branch [(0, leaf 4213), (1, leaf 4214)],
  branch [(0, leaf 4215), (1, leaf 4216)],
  branch [(0, leaf 4217), (1, leaf 4218), (3, leaf 4219), (7, leaf 4220), (15, leaf 2651)],
  branch [(0, leaf 4199), (1, leaf 4221)],
  branch [(0, leaf 4171), (1, leaf 4172)],
  branch [(0, leaf 4173), (1, leaf 4174)],
  branch [(0, leaf 4215), (1, leaf 4216)],
  branch [(0, leaf 4167), (1, leaf 4168), (3, leaf 4169), (7, leaf 4170), (15, leaf 2651)],
  branch [(0, leaf 4199), (1, leaf 4221)],
  branch [(0, leaf 4171), (1, leaf 4172)],
  branch [(0, leaf 4173), (1, leaf 4174)],
  branch [(0, leaf 4175), (1, leaf 4176), (3, leaf 4177), (7, leaf 4178), (15, leaf 2651)],
  branch [(0, leaf 4199), (1, leaf 4200)],
  branch [(0, leaf 4171), (1, leaf 4172)],
  branch [(0, leaf 4173), (1, leaf 4179)],
  branch [(0, leaf 4180), (1, leaf 4181), (3, leaf 4182), (7, leaf 4183), (15, leaf 4184)],
  branch [(0, leaf 4185), (1, leaf 4186), (3, leaf 4187), (7, leaf 4188), (15, leaf 4189)],
  branch [(0, leaf 4190), (1, leaf 4191), (3, leaf 4192), (7, leaf 4193), (15, leaf 4194)],
  branch [(0, leaf 4201), (1, leaf 4172)],
  branch [(0, leaf 4195), (1, leaf 4196)],
  branch [(0, leaf 4197), (1, leaf 4198)],
  branch [(0, leaf 4222), (1, leaf 4223)],
  branch [(0, leaf 4213), (1, leaf 4214)],
  branch [(0, leaf 4215), (1, leaf 4216)],
  branch [(0, leaf 4224), (1, leaf 4225), (2, leaf 4226), (3, leaf 4227), (7, leaf 4228), (15, leaf 2651)],
  branch [(0, leaf 4199), (1, leaf 4221)],
  branch [(0, leaf 4171), (1, leaf 4172)],
  branch [(0, leaf 4173), (1, leaf 4174)],
  branch [(0, leaf 4229), (128, leaf 4230), (129, leaf 4231), (131, leaf 2695)],
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4234), (1, leaf 4235)],
  branch [(0, leaf 4236), (1, leaf 2968)],
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4237), (1, leaf 4238)],
  branch [(0, leaf 4236), (1, leaf 2968)],
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4239), (1, leaf 2960)],
  branch [(0, leaf 4234), (1, leaf 4235)],
  branch [(0, leaf 4237), (1, leaf 4238)],
  branch [(0, leaf 4236), (1, leaf 2968)],
  branch [(0, leaf 4239), (1, leaf 2960)],
  branch [(0, leaf 4237), (1, leaf 4238)],
  branch [(0, leaf 4236), (1, leaf 2968)],
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4239), (1, leaf 2960)],
  branch [(0, leaf 4240), (1, leaf 4241)],
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4239), (1, leaf 2960)],
  branch [(0, leaf 4242), (1, leaf 4243)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4234), (1, leaf 4235)],
  branch [(0, leaf 4236), (1, leaf 2968)],
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4234), (1, leaf 4235)],
  branch [(0, leaf 4236), (1, leaf 2968)],
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4234), (1, leaf 4235)],
  branch [(0, leaf 4236), (1, leaf 2968)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2944) (leaf 0))

private theorem checked2944_2948 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2948) :
    checkRoot i = true :=
  checkBlock_sound (start := 2944) (count := 4) rfl i hl hh
private theorem checked2948_2952 (i : Nat) (hl : 2948 ≤ i) (hh : i < 2952) :
    checkRoot i = true :=
  checkBlock_sound (start := 2948) (count := 4) rfl i hl hh
private theorem checked2944_2952 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2952) :
    checkRoot i = true :=
  replay_split checked2944_2948 checked2948_2952 i hl hh
private theorem checked2952_2956 (i : Nat) (hl : 2952 ≤ i) (hh : i < 2956) :
    checkRoot i = true :=
  checkBlock_sound (start := 2952) (count := 4) rfl i hl hh
private theorem checked2956_2960 (i : Nat) (hl : 2956 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  checkBlock_sound (start := 2956) (count := 4) rfl i hl hh
private theorem checked2952_2960 (i : Nat) (hl : 2952 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  replay_split checked2952_2956 checked2956_2960 i hl hh
private theorem checked2944_2960 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  replay_split checked2944_2952 checked2952_2960 i hl hh
private theorem checked2960_2964 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2964) :
    checkRoot i = true :=
  checkBlock_sound (start := 2960) (count := 4) rfl i hl hh
private theorem checked2964_2968 (i : Nat) (hl : 2964 ≤ i) (hh : i < 2968) :
    checkRoot i = true :=
  checkBlock_sound (start := 2964) (count := 4) rfl i hl hh
private theorem checked2960_2968 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2968) :
    checkRoot i = true :=
  replay_split checked2960_2964 checked2964_2968 i hl hh
private theorem checked2968_2972 (i : Nat) (hl : 2968 ≤ i) (hh : i < 2972) :
    checkRoot i = true :=
  checkBlock_sound (start := 2968) (count := 4) rfl i hl hh
private theorem checked2972_2976 (i : Nat) (hl : 2972 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  checkBlock_sound (start := 2972) (count := 4) rfl i hl hh
private theorem checked2968_2976 (i : Nat) (hl : 2968 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2968_2972 checked2972_2976 i hl hh
private theorem checked2960_2976 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2960_2968 checked2968_2976 i hl hh
private theorem checked2944_2976 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2944_2960 checked2960_2976 i hl hh
private theorem checked2976_2980 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2980) :
    checkRoot i = true :=
  checkBlock_sound (start := 2976) (count := 4) rfl i hl hh
private theorem checked2980_2984 (i : Nat) (hl : 2980 ≤ i) (hh : i < 2984) :
    checkRoot i = true :=
  checkBlock_sound (start := 2980) (count := 4) rfl i hl hh
private theorem checked2976_2984 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2984) :
    checkRoot i = true :=
  replay_split checked2976_2980 checked2980_2984 i hl hh
private theorem checked2984_2988 (i : Nat) (hl : 2984 ≤ i) (hh : i < 2988) :
    checkRoot i = true :=
  checkBlock_sound (start := 2984) (count := 4) rfl i hl hh
private theorem checked2988_2992 (i : Nat) (hl : 2988 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  checkBlock_sound (start := 2988) (count := 4) rfl i hl hh
private theorem checked2984_2992 (i : Nat) (hl : 2984 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  replay_split checked2984_2988 checked2988_2992 i hl hh
private theorem checked2976_2992 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  replay_split checked2976_2984 checked2984_2992 i hl hh
private theorem checked2992_2996 (i : Nat) (hl : 2992 ≤ i) (hh : i < 2996) :
    checkRoot i = true :=
  checkBlock_sound (start := 2992) (count := 4) rfl i hl hh
private theorem checked2996_3000 (i : Nat) (hl : 2996 ≤ i) (hh : i < 3000) :
    checkRoot i = true :=
  checkBlock_sound (start := 2996) (count := 4) rfl i hl hh
private theorem checked2992_3000 (i : Nat) (hl : 2992 ≤ i) (hh : i < 3000) :
    checkRoot i = true :=
  replay_split checked2992_2996 checked2996_3000 i hl hh
private theorem checked3000_3004 (i : Nat) (hl : 3000 ≤ i) (hh : i < 3004) :
    checkRoot i = true :=
  checkBlock_sound (start := 3000) (count := 4) rfl i hl hh
private theorem checked3004_3008 (i : Nat) (hl : 3004 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  checkBlock_sound (start := 3004) (count := 4) rfl i hl hh
private theorem checked3000_3008 (i : Nat) (hl : 3000 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked3000_3004 checked3004_3008 i hl hh
private theorem checked2992_3008 (i : Nat) (hl : 2992 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2992_3000 checked3000_3008 i hl hh
private theorem checked2976_3008 (i : Nat) (hl : 2976 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2976_2992 checked2992_3008 i hl hh
private theorem checked2944_3008 (i : Nat) (hl : 2944 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2944_2976 checked2976_3008 i hl hh
private theorem checked3008_3012 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3012) :
    checkRoot i = true :=
  checkBlock_sound (start := 3008) (count := 4) rfl i hl hh
private theorem checked3012_3016 (i : Nat) (hl : 3012 ≤ i) (hh : i < 3016) :
    checkRoot i = true :=
  checkBlock_sound (start := 3012) (count := 4) rfl i hl hh
private theorem checked3008_3016 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3016) :
    checkRoot i = true :=
  replay_split checked3008_3012 checked3012_3016 i hl hh
private theorem checked3016_3020 (i : Nat) (hl : 3016 ≤ i) (hh : i < 3020) :
    checkRoot i = true :=
  checkBlock_sound (start := 3016) (count := 4) rfl i hl hh
private theorem checked3020_3024 (i : Nat) (hl : 3020 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  checkBlock_sound (start := 3020) (count := 4) rfl i hl hh
private theorem checked3016_3024 (i : Nat) (hl : 3016 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  replay_split checked3016_3020 checked3020_3024 i hl hh
private theorem checked3008_3024 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  replay_split checked3008_3016 checked3016_3024 i hl hh
private theorem checked3024_3028 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3028) :
    checkRoot i = true :=
  checkBlock_sound (start := 3024) (count := 4) rfl i hl hh
private theorem checked3028_3032 (i : Nat) (hl : 3028 ≤ i) (hh : i < 3032) :
    checkRoot i = true :=
  checkBlock_sound (start := 3028) (count := 4) rfl i hl hh
private theorem checked3024_3032 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3032) :
    checkRoot i = true :=
  replay_split checked3024_3028 checked3028_3032 i hl hh
private theorem checked3032_3036 (i : Nat) (hl : 3032 ≤ i) (hh : i < 3036) :
    checkRoot i = true :=
  checkBlock_sound (start := 3032) (count := 4) rfl i hl hh
private theorem checked3036_3040 (i : Nat) (hl : 3036 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  checkBlock_sound (start := 3036) (count := 4) rfl i hl hh
private theorem checked3032_3040 (i : Nat) (hl : 3032 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3032_3036 checked3036_3040 i hl hh
private theorem checked3024_3040 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3024_3032 checked3032_3040 i hl hh
private theorem checked3008_3040 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3008_3024 checked3024_3040 i hl hh
private theorem checked3040_3044 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3044) :
    checkRoot i = true :=
  checkBlock_sound (start := 3040) (count := 4) rfl i hl hh
private theorem checked3044_3048 (i : Nat) (hl : 3044 ≤ i) (hh : i < 3048) :
    checkRoot i = true :=
  checkBlock_sound (start := 3044) (count := 4) rfl i hl hh
private theorem checked3040_3048 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3048) :
    checkRoot i = true :=
  replay_split checked3040_3044 checked3044_3048 i hl hh
private theorem checked3048_3052 (i : Nat) (hl : 3048 ≤ i) (hh : i < 3052) :
    checkRoot i = true :=
  checkBlock_sound (start := 3048) (count := 4) rfl i hl hh
private theorem checked3052_3056 (i : Nat) (hl : 3052 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  checkBlock_sound (start := 3052) (count := 4) rfl i hl hh
private theorem checked3048_3056 (i : Nat) (hl : 3048 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  replay_split checked3048_3052 checked3052_3056 i hl hh
private theorem checked3040_3056 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  replay_split checked3040_3048 checked3048_3056 i hl hh
private theorem checked3056_3060 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3060) :
    checkRoot i = true :=
  checkBlock_sound (start := 3056) (count := 4) rfl i hl hh
private theorem checked3060_3064 (i : Nat) (hl : 3060 ≤ i) (hh : i < 3064) :
    checkRoot i = true :=
  checkBlock_sound (start := 3060) (count := 4) rfl i hl hh
private theorem checked3056_3064 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3064) :
    checkRoot i = true :=
  replay_split checked3056_3060 checked3060_3064 i hl hh
private theorem checked3064_3068 (i : Nat) (hl : 3064 ≤ i) (hh : i < 3068) :
    checkRoot i = true :=
  checkBlock_sound (start := 3064) (count := 4) rfl i hl hh
private theorem checked3068_3072 (i : Nat) (hl : 3068 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  checkBlock_sound (start := 3068) (count := 4) rfl i hl hh
private theorem checked3064_3072 (i : Nat) (hl : 3064 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3064_3068 checked3068_3072 i hl hh
private theorem checked3056_3072 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3056_3064 checked3064_3072 i hl hh
private theorem checked3040_3072 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3040_3056 checked3056_3072 i hl hh
private theorem checked3008_3072 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3008_3040 checked3040_3072 i hl hh
private theorem checked2944_3072 (i : Nat) (hl : 2944 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked2944_3008 checked3008_3072 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2944 ≤ i)
    (hh : i < 3072) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2944_3072 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2944
