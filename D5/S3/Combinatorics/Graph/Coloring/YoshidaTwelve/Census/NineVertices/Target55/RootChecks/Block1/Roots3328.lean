/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3328
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3328.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3328

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4043), (1, leaf 3977)],
  branch [(0, leaf 4046), (1, leaf 4047)],
  branch [(0, leaf 3994), (1, leaf 3995), (3, leaf 3996), (7, leaf 4048), (15, leaf 3998)],
  branch [(0, leaf 3999), (1, leaf 4000)],
  branch [(0, leaf 4013), (1, leaf 4014)],
  branch [(0, leaf 3987), (1, leaf 3977)],
  branch [(0, leaf 4049), (1, leaf 4050), (3, leaf 4051), (7, leaf 4052), (15, leaf 4053)],
  branch [(0, leaf 4054), (1, leaf 4055)],
  branch [(0, leaf 4056), (1, leaf 4057), (3, leaf 4058), (7, leaf 4059), (15, leaf 4060)],
  branch [(0, leaf 4061), (1, leaf 4062), (3, leaf 4063), (7, leaf 4064), (15, leaf 4065)],
  branch [(0, leaf 4066), (1, leaf 4067)],
  branch [(0, leaf 4068), (1, leaf 4069)],
  branch [(0, leaf 4070), (1, leaf 4071), (3, leaf 4072), (7, leaf 4073), (15, leaf 4053)],
  branch [(0, leaf 4054), (1, leaf 4055)],
  branch [(0, leaf 4074), (1, leaf 4075)],
  branch [(0, leaf 4056), (1, leaf 4057), (3, leaf 4058), (7, leaf 4059), (15, leaf 4060)],
  branch [(0, leaf 4076), (1, leaf 4077), (3, leaf 4078), (7, leaf 4079), (15, leaf 4080)],
  branch [(0, leaf 4081), (1, leaf 4082)],
  branch [(0, leaf 4083), (1, leaf 4084), (3, leaf 4085), (7, leaf 4086), (15, leaf 4053)],
  branch [(0, leaf 4054), (1, leaf 4055)],
  branch [(0, leaf 4087), (1, leaf 4067)],
  branch [(0, leaf 4088), (1, leaf 4089)],
  branch [(0, leaf 4090), (1, leaf 4091), (2, leaf 4092), (3, leaf 4093), (7, leaf 4094), (15, leaf 4053)],
  branch [(0, leaf 4095), (128, leaf 4096), (129, leaf 4097), (131, leaf 4098), (135, leaf 4099)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4106), (1, leaf 4107)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4106), (1, leaf 4107)],
  branch [(0, leaf 4108), (1, leaf 4109)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4108), (1, leaf 4109)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4108), (1, leaf 4109)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4100), (1, leaf 4110)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4100), (1, leaf 4111)],
  branch [(0, leaf 4112), (1, leaf 4113)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4106), (1, leaf 4107)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4108), (1, leaf 4109)],
  branch [(0, leaf 4106), (1, leaf 4107)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4108), (1, leaf 4109)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4108), (1, leaf 4109)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4106), (1, leaf 4107)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4108), (1, leaf 4109)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4114), (1, leaf 4115)],
  branch [(0, leaf 4112), (1, leaf 4113)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4106), (1, leaf 4107)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4108), (1, leaf 4109)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4106), (1, leaf 4107)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4108), (1, leaf 4109)],
  branch [(0, leaf 4100), (1, leaf 4101)],
  branch [(0, leaf 4116), (1, leaf 4117)],
  branch [(0, leaf 4112), (1, leaf 4113)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4104), (1, leaf 4105)],
  branch [(0, leaf 4118), (128, leaf 4119), (129, leaf 4120), (131, leaf 4121)],
  branch [(0, leaf 4122), (1, leaf 4123)],
  branch [(0, leaf 4124), (1, leaf 4125), (3, leaf 4126), (7, leaf 4127), (15, leaf 4128)],
  branch [(0, leaf 4129), (1, leaf 4130), (3, leaf 4131), (7, leaf 4132), (15, leaf 4133)],
  branch [(0, leaf 4134), (1, leaf 4135)],
  branch [(0, leaf 4136), (1, leaf 4137), (3, leaf 4138), (7, leaf 4139), (15, leaf 4140)],
  branch [(0, leaf 4124), (1, leaf 4125), (3, leaf 4126), (7, leaf 4127), (15, leaf 4128)],
  branch [(0, leaf 4141), (1, leaf 4142), (3, leaf 4143), (7, leaf 4144), (15, leaf 4145)],
  branch [(0, leaf 4146), (1, leaf 4147)],
  branch [(0, leaf 4148), (1, leaf 4149), (3, leaf 4150), (7, leaf 4151), (15, leaf 4140)],
  branch [(0, leaf 4152), (1, leaf 4153)],
  branch [(0, leaf 4122), (1, leaf 4123)],
  branch [(0, leaf 4154), (1, leaf 4155)],
  branch [(0, leaf 4156), (1, leaf 4157), (3, leaf 4158), (7, leaf 4159), (15, leaf 4140)],
  branch [(0, leaf 4152), (1, leaf 4153)],
  branch [(0, leaf 4160), (1, leaf 4135)],
  branch [(0, leaf 4161), (1, leaf 4162)],
  branch [(0, leaf 4146), (1, leaf 4147)],
  branch [(0, leaf 4163), (1, leaf 4164), (2, leaf 4165), (3, leaf 4166), (7, leaf 4167), (15, leaf 4140)],
  branch [(0, leaf 4168), (128, leaf 4169), (129, leaf 4170), (131, leaf 4171)],
  branch [(0, leaf 4172), (1, leaf 4103)],
  branch [(0, leaf 4173), (1, leaf 4107)],
  branch [(0, leaf 4174), (1, leaf 4105)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4174), (1, leaf 4105)],
  branch [(0, leaf 4177), (1, leaf 4178)],
  branch [(0, leaf 4112), (1, leaf 4179)],
  branch [(0, leaf 4172), (1, leaf 4103)],
  branch [(0, leaf 4173), (1, leaf 4107)],
  branch [(0, leaf 4174), (1, leaf 4105)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4173), (1, leaf 4107)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4174), (1, leaf 4105)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4180), (1, leaf 4179)],
  branch [(0, leaf 4172), (1, leaf 4103)],
  branch [(0, leaf 4173), (1, leaf 4107)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4112), (1, leaf 4179)],
  branch [(0, leaf 4172), (1, leaf 4103)],
  branch [(0, leaf 4173), (1, leaf 4107)],
  branch [(0, leaf 4174), (1, leaf 4105)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4173), (1, leaf 4107)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4174), (1, leaf 4105)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4181), (1, leaf 4179)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3328) (leaf 0))

private theorem checked3328_3332 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3332) :
    checkRoot i = true :=
  checkBlock_sound (start := 3328) (count := 4) rfl i hl hh
private theorem checked3332_3336 (i : Nat) (hl : 3332 ≤ i) (hh : i < 3336) :
    checkRoot i = true :=
  checkBlock_sound (start := 3332) (count := 4) rfl i hl hh
private theorem checked3328_3336 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3336) :
    checkRoot i = true :=
  replay_split checked3328_3332 checked3332_3336 i hl hh
private theorem checked3336_3340 (i : Nat) (hl : 3336 ≤ i) (hh : i < 3340) :
    checkRoot i = true :=
  checkBlock_sound (start := 3336) (count := 4) rfl i hl hh
private theorem checked3340_3344 (i : Nat) (hl : 3340 ≤ i) (hh : i < 3344) :
    checkRoot i = true :=
  checkBlock_sound (start := 3340) (count := 4) rfl i hl hh
private theorem checked3336_3344 (i : Nat) (hl : 3336 ≤ i) (hh : i < 3344) :
    checkRoot i = true :=
  replay_split checked3336_3340 checked3340_3344 i hl hh
private theorem checked3328_3344 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3344) :
    checkRoot i = true :=
  replay_split checked3328_3336 checked3336_3344 i hl hh
private theorem checked3344_3348 (i : Nat) (hl : 3344 ≤ i) (hh : i < 3348) :
    checkRoot i = true :=
  checkBlock_sound (start := 3344) (count := 4) rfl i hl hh
private theorem checked3348_3352 (i : Nat) (hl : 3348 ≤ i) (hh : i < 3352) :
    checkRoot i = true :=
  checkBlock_sound (start := 3348) (count := 4) rfl i hl hh
private theorem checked3344_3352 (i : Nat) (hl : 3344 ≤ i) (hh : i < 3352) :
    checkRoot i = true :=
  replay_split checked3344_3348 checked3348_3352 i hl hh
private theorem checked3352_3356 (i : Nat) (hl : 3352 ≤ i) (hh : i < 3356) :
    checkRoot i = true :=
  checkBlock_sound (start := 3352) (count := 4) rfl i hl hh
private theorem checked3356_3360 (i : Nat) (hl : 3356 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  checkBlock_sound (start := 3356) (count := 4) rfl i hl hh
private theorem checked3352_3360 (i : Nat) (hl : 3352 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  replay_split checked3352_3356 checked3356_3360 i hl hh
private theorem checked3344_3360 (i : Nat) (hl : 3344 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  replay_split checked3344_3352 checked3352_3360 i hl hh
private theorem checked3328_3360 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  replay_split checked3328_3344 checked3344_3360 i hl hh
private theorem checked3360_3364 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3364) :
    checkRoot i = true :=
  checkBlock_sound (start := 3360) (count := 4) rfl i hl hh
private theorem checked3364_3368 (i : Nat) (hl : 3364 ≤ i) (hh : i < 3368) :
    checkRoot i = true :=
  checkBlock_sound (start := 3364) (count := 4) rfl i hl hh
private theorem checked3360_3368 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3368) :
    checkRoot i = true :=
  replay_split checked3360_3364 checked3364_3368 i hl hh
private theorem checked3368_3372 (i : Nat) (hl : 3368 ≤ i) (hh : i < 3372) :
    checkRoot i = true :=
  checkBlock_sound (start := 3368) (count := 4) rfl i hl hh
private theorem checked3372_3376 (i : Nat) (hl : 3372 ≤ i) (hh : i < 3376) :
    checkRoot i = true :=
  checkBlock_sound (start := 3372) (count := 4) rfl i hl hh
private theorem checked3368_3376 (i : Nat) (hl : 3368 ≤ i) (hh : i < 3376) :
    checkRoot i = true :=
  replay_split checked3368_3372 checked3372_3376 i hl hh
private theorem checked3360_3376 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3376) :
    checkRoot i = true :=
  replay_split checked3360_3368 checked3368_3376 i hl hh
private theorem checked3376_3380 (i : Nat) (hl : 3376 ≤ i) (hh : i < 3380) :
    checkRoot i = true :=
  checkBlock_sound (start := 3376) (count := 4) rfl i hl hh
private theorem checked3380_3384 (i : Nat) (hl : 3380 ≤ i) (hh : i < 3384) :
    checkRoot i = true :=
  checkBlock_sound (start := 3380) (count := 4) rfl i hl hh
private theorem checked3376_3384 (i : Nat) (hl : 3376 ≤ i) (hh : i < 3384) :
    checkRoot i = true :=
  replay_split checked3376_3380 checked3380_3384 i hl hh
private theorem checked3384_3388 (i : Nat) (hl : 3384 ≤ i) (hh : i < 3388) :
    checkRoot i = true :=
  checkBlock_sound (start := 3384) (count := 4) rfl i hl hh
private theorem checked3388_3392 (i : Nat) (hl : 3388 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  checkBlock_sound (start := 3388) (count := 4) rfl i hl hh
private theorem checked3384_3392 (i : Nat) (hl : 3384 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3384_3388 checked3388_3392 i hl hh
private theorem checked3376_3392 (i : Nat) (hl : 3376 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3376_3384 checked3384_3392 i hl hh
private theorem checked3360_3392 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3360_3376 checked3376_3392 i hl hh
private theorem checked3328_3392 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3328_3360 checked3360_3392 i hl hh
private theorem checked3392_3396 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3396) :
    checkRoot i = true :=
  checkBlock_sound (start := 3392) (count := 4) rfl i hl hh
private theorem checked3396_3400 (i : Nat) (hl : 3396 ≤ i) (hh : i < 3400) :
    checkRoot i = true :=
  checkBlock_sound (start := 3396) (count := 4) rfl i hl hh
private theorem checked3392_3400 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3400) :
    checkRoot i = true :=
  replay_split checked3392_3396 checked3396_3400 i hl hh
private theorem checked3400_3404 (i : Nat) (hl : 3400 ≤ i) (hh : i < 3404) :
    checkRoot i = true :=
  checkBlock_sound (start := 3400) (count := 4) rfl i hl hh
private theorem checked3404_3408 (i : Nat) (hl : 3404 ≤ i) (hh : i < 3408) :
    checkRoot i = true :=
  checkBlock_sound (start := 3404) (count := 4) rfl i hl hh
private theorem checked3400_3408 (i : Nat) (hl : 3400 ≤ i) (hh : i < 3408) :
    checkRoot i = true :=
  replay_split checked3400_3404 checked3404_3408 i hl hh
private theorem checked3392_3408 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3408) :
    checkRoot i = true :=
  replay_split checked3392_3400 checked3400_3408 i hl hh
private theorem checked3408_3412 (i : Nat) (hl : 3408 ≤ i) (hh : i < 3412) :
    checkRoot i = true :=
  checkBlock_sound (start := 3408) (count := 4) rfl i hl hh
private theorem checked3412_3416 (i : Nat) (hl : 3412 ≤ i) (hh : i < 3416) :
    checkRoot i = true :=
  checkBlock_sound (start := 3412) (count := 4) rfl i hl hh
private theorem checked3408_3416 (i : Nat) (hl : 3408 ≤ i) (hh : i < 3416) :
    checkRoot i = true :=
  replay_split checked3408_3412 checked3412_3416 i hl hh
private theorem checked3416_3420 (i : Nat) (hl : 3416 ≤ i) (hh : i < 3420) :
    checkRoot i = true :=
  checkBlock_sound (start := 3416) (count := 4) rfl i hl hh
private theorem checked3420_3424 (i : Nat) (hl : 3420 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  checkBlock_sound (start := 3420) (count := 4) rfl i hl hh
private theorem checked3416_3424 (i : Nat) (hl : 3416 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  replay_split checked3416_3420 checked3420_3424 i hl hh
private theorem checked3408_3424 (i : Nat) (hl : 3408 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  replay_split checked3408_3416 checked3416_3424 i hl hh
private theorem checked3392_3424 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  replay_split checked3392_3408 checked3408_3424 i hl hh
private theorem checked3424_3428 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3428) :
    checkRoot i = true :=
  checkBlock_sound (start := 3424) (count := 4) rfl i hl hh
private theorem checked3428_3432 (i : Nat) (hl : 3428 ≤ i) (hh : i < 3432) :
    checkRoot i = true :=
  checkBlock_sound (start := 3428) (count := 4) rfl i hl hh
private theorem checked3424_3432 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3432) :
    checkRoot i = true :=
  replay_split checked3424_3428 checked3428_3432 i hl hh
private theorem checked3432_3436 (i : Nat) (hl : 3432 ≤ i) (hh : i < 3436) :
    checkRoot i = true :=
  checkBlock_sound (start := 3432) (count := 4) rfl i hl hh
private theorem checked3436_3440 (i : Nat) (hl : 3436 ≤ i) (hh : i < 3440) :
    checkRoot i = true :=
  checkBlock_sound (start := 3436) (count := 4) rfl i hl hh
private theorem checked3432_3440 (i : Nat) (hl : 3432 ≤ i) (hh : i < 3440) :
    checkRoot i = true :=
  replay_split checked3432_3436 checked3436_3440 i hl hh
private theorem checked3424_3440 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3440) :
    checkRoot i = true :=
  replay_split checked3424_3432 checked3432_3440 i hl hh
private theorem checked3440_3444 (i : Nat) (hl : 3440 ≤ i) (hh : i < 3444) :
    checkRoot i = true :=
  checkBlock_sound (start := 3440) (count := 4) rfl i hl hh
private theorem checked3444_3448 (i : Nat) (hl : 3444 ≤ i) (hh : i < 3448) :
    checkRoot i = true :=
  checkBlock_sound (start := 3444) (count := 4) rfl i hl hh
private theorem checked3440_3448 (i : Nat) (hl : 3440 ≤ i) (hh : i < 3448) :
    checkRoot i = true :=
  replay_split checked3440_3444 checked3444_3448 i hl hh
private theorem checked3448_3452 (i : Nat) (hl : 3448 ≤ i) (hh : i < 3452) :
    checkRoot i = true :=
  checkBlock_sound (start := 3448) (count := 4) rfl i hl hh
private theorem checked3452_3456 (i : Nat) (hl : 3452 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  checkBlock_sound (start := 3452) (count := 4) rfl i hl hh
private theorem checked3448_3456 (i : Nat) (hl : 3448 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3448_3452 checked3452_3456 i hl hh
private theorem checked3440_3456 (i : Nat) (hl : 3440 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3440_3448 checked3448_3456 i hl hh
private theorem checked3424_3456 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3424_3440 checked3440_3456 i hl hh
private theorem checked3392_3456 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3392_3424 checked3424_3456 i hl hh
private theorem checked3328_3456 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3328_3392 checked3392_3456 i hl hh

theorem covered (i : Nat) (hl : 3328 ≤ i)
    (hh : i < 3456) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3328_3456 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3328
