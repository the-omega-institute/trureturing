/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3456
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3456.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3456

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4180), (1, leaf 4179)],
  branch [(0, leaf 4172), (1, leaf 4103)],
  branch [(0, leaf 4173), (1, leaf 4107)],
  branch [(0, leaf 4175), (1, leaf 4176)],
  branch [(0, leaf 4182), (128, leaf 4183), (129, leaf 4179)],
  branch [(0, leaf 4184), (1, leaf 4185)],
  branch [(0, leaf 4186), (1, leaf 4187), (3, leaf 4188), (7, leaf 4189), (15, leaf 4190)],
  branch [(0, leaf 4191), (1, leaf 4192)],
  branch [(0, leaf 4193), (1, leaf 4194)],
  branch [(0, leaf 4195), (1, leaf 4196)],
  branch [(0, leaf 4197), (1, leaf 4198), (3, leaf 4199), (7, leaf 4200), (15, leaf 4201)],
  branch [(0, leaf 4202), (1, leaf 4196)],
  branch [(0, leaf 4203), (1, leaf 4204), (3, leaf 4205), (7, leaf 4206), (15, leaf 4207)],
  branch [(0, leaf 4208), (1, leaf 4209)],
  branch [(0, leaf 4184), (1, leaf 4185)],
  branch [(0, leaf 4210), (1, leaf 4211), (3, leaf 4212), (7, leaf 4213), (15, leaf 4190)],
  branch [(0, leaf 4191), (1, leaf 4192)],
  branch [(0, leaf 4193), (1, leaf 4194)],
  branch [(0, leaf 4195), (1, leaf 4196)],
  branch [(0, leaf 4184), (1, leaf 4185)],
  branch [(0, leaf 4214), (1, leaf 4215), (3, leaf 4216), (7, leaf 4217), (15, leaf 4190)],
  branch [(0, leaf 4191), (1, leaf 4192)],
  branch [(0, leaf 4193), (1, leaf 4194)],
  branch [(0, leaf 4186), (1, leaf 4187), (3, leaf 4188), (7, leaf 4189), (15, leaf 4190)],
  branch [(0, leaf 4193), (1, leaf 4194)],
  branch [(0, leaf 4203), (1, leaf 4204), (3, leaf 4205), (7, leaf 4206), (15, leaf 4207)],
  branch [(0, leaf 4218), (1, leaf 4219)],
  branch [(0, leaf 4208), (1, leaf 4209)],
  branch [(0, leaf 4184), (1, leaf 4185)],
  branch [(0, leaf 4220), (1, leaf 4221), (2, leaf 4222), (3, leaf 4223), (7, leaf 4224), (15, leaf 4190)],
  branch [(0, leaf 4193), (1, leaf 4194)],
  branch [(0, leaf 4225), (128, leaf 4226), (129, leaf 4227), (131, leaf 4228)],
  branch [(0, leaf 4049), (1, leaf 4050), (3, leaf 4051), (7, leaf 4052), (15, leaf 4053)],
  branch [(0, leaf 4056), (1, leaf 4057), (3, leaf 4058), (7, leaf 4229), (15, leaf 4060)],
  branch [(0, leaf 4068), (1, leaf 4230)],
  branch [(0, leaf 4049), (1, leaf 4050), (3, leaf 4051), (7, leaf 4052), (15, leaf 4053)],
  branch [(0, leaf 4054), (1, leaf 4055)],
  branch [(0, leaf 4074), (1, leaf 4075)],
  branch [(0, leaf 4056), (1, leaf 4057), (3, leaf 4058), (7, leaf 4229), (15, leaf 4060)],
  branch [(0, leaf 4061), (1, leaf 4062), (3, leaf 4063), (7, leaf 4231), (15, leaf 4065)],
  branch [(0, leaf 4232), (1, leaf 4075)],
  branch [(0, leaf 4081), (1, leaf 4233)],
  branch [(0, leaf 4068), (1, leaf 4230)],
  branch [(0, leaf 4083), (1, leaf 4084), (3, leaf 4085), (7, leaf 4086), (15, leaf 4053)],
  branch [(0, leaf 4054), (1, leaf 4055)],
  branch [(0, leaf 4074), (1, leaf 4075)],
  branch [(0, leaf 4234), (1, leaf 4067)],
  branch [(0, leaf 4070), (1, leaf 4071), (3, leaf 4072), (7, leaf 4073), (15, leaf 4053)],
  branch [(0, leaf 4054), (1, leaf 4055)],
  branch [(0, leaf 4074), (1, leaf 4075)],
  branch [(0, leaf 4056), (1, leaf 4057), (3, leaf 4058), (7, leaf 4229), (15, leaf 4060)],
  branch [(0, leaf 4061), (1, leaf 4062), (3, leaf 4063), (7, leaf 4231), (15, leaf 4065)],
  branch [(0, leaf 4232), (1, leaf 4075)],
  branch [(0, leaf 4235), (1, leaf 4067)],
  branch [(0, leaf 4088), (1, leaf 4089)],
  branch [(0, leaf 4081), (1, leaf 4233)],
  branch [(0, leaf 4090), (1, leaf 4091), (2, leaf 4092), (3, leaf 4093), (7, leaf 4094), (15, leaf 4053)],
  branch [(0, leaf 4054), (1, leaf 4055)],
  branch [(0, leaf 4074), (1, leaf 4075)],
  branch [(0, leaf 4236), (128, leaf 4096), (129, leaf 4097), (131, leaf 4237)],
  branch [(0, leaf 4238), (1, leaf 4239)],
  branch [(0, leaf 4240), (1, leaf 4241)],
  branch [(0, leaf 4242), (1, leaf 4243)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4246), (1, leaf 4247)],
  branch [(0, leaf 4238), (1, leaf 4239)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4246), (1, leaf 4247)],
  branch [(0, leaf 4240), (1, leaf 4241)],
  branch [(0, leaf 4246), (1, leaf 4247)],
  branch [(0, leaf 4248), (1, leaf 4249)],
  branch [(0, leaf 4242), (1, leaf 4243)],
  branch [(0, leaf 4238), (1, leaf 4239)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4246), (1, leaf 4247)],
  branch [(0, leaf 4240), (1, leaf 4241)],
  branch [(0, leaf 4238), (1, leaf 4239)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4246), (1, leaf 4247)],
  branch [(0, leaf 4240), (1, leaf 4241)],
  branch [(0, leaf 4240), (1, leaf 4241)],
  branch [(0, leaf 4250), (1, leaf 4251)],
  branch [(0, leaf 4248), (1, leaf 4249)],
  branch [(0, leaf 4238), (1, leaf 4239)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4252), (128, leaf 4253), (129, leaf 4254), (131, leaf 4255)],
  branch [(0, leaf 4256), (1, leaf 4257)],
  branch [(0, leaf 4256), (1, leaf 4257)],
  branch [(0, leaf 4258), (1, leaf 4179)],
  branch [(0, leaf 4259), (1, leaf 4260)],
  branch [(0, leaf 4261), (1, leaf 4262)],
  branch [(0, leaf 4256), (1, leaf 4257)],
  branch [(0, leaf 4263), (1, leaf 4179)],
  branch [(0, leaf 4259), (1, leaf 4260)],
  branch [(0, leaf 4256), (1, leaf 4257)],
  branch [(0, leaf 4256), (1, leaf 4257)],
  branch [(0, leaf 4264), (1, leaf 4179)],
  branch [(0, leaf 4258), (1, leaf 4179)],
  branch [(0, leaf 4259), (1, leaf 4260)],
  branch [(0, leaf 4261), (1, leaf 4262)],
  branch [(0, leaf 4256), (1, leaf 4257)],
  branch [(0, leaf 4265), (128, leaf 4266)],
  branch [(0, leaf 4122), (1, leaf 4123)],
  branch [(0, leaf 4146), (1, leaf 4147)],
  branch [(0, leaf 4154), (1, leaf 4155)],
  branch [(0, leaf 4148), (1, leaf 4149), (3, leaf 4150), (7, leaf 4267), (15, leaf 4140)],
  branch [(0, leaf 4152), (1, leaf 4153)],
  branch [(0, leaf 4160), (1, leaf 4135)],
  branch [(0, leaf 4122), (1, leaf 4123)],
  branch [(0, leaf 4122), (1, leaf 4123)],
  branch [(0, leaf 4268), (1, leaf 4269), (3, leaf 4270), (7, leaf 4271), (15, leaf 4140)],
  branch [(0, leaf 4122), (1, leaf 4123)],
  branch [(0, leaf 4272), (1, leaf 4273), (3, leaf 4274), (7, leaf 4275), (15, leaf 4133)],
  branch [(0, leaf 4161), (1, leaf 4162)],
  branch [(0, leaf 4154), (1, leaf 4155)],
  branch [(0, leaf 4160), (1, leaf 4135)],
  branch [(0, leaf 4122), (1, leaf 4123)],
  branch [(0, leaf 4276), (1, leaf 4277)],
  branch [(0, leaf 4278), (1, leaf 4279)],
  branch [(0, leaf 4280), (1, leaf 4281)],
  branch [(0, leaf 4282), (1, leaf 4283)],
  branch [(0, leaf 4284), (1, leaf 4285)],
  branch [(0, leaf 4286), (1, leaf 4287)],
  branch [(0, leaf 4276), (1, leaf 4277)],
  branch [(0, leaf 4280), (1, leaf 4281)],
  branch [(0, leaf 4276), (1, leaf 4277)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3456) (leaf 0))

private theorem checked3456_3460 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3460) :
    checkRoot i = true :=
  checkBlock_sound (start := 3456) (count := 4) rfl i hl hh
private theorem checked3460_3464 (i : Nat) (hl : 3460 ≤ i) (hh : i < 3464) :
    checkRoot i = true :=
  checkBlock_sound (start := 3460) (count := 4) rfl i hl hh
private theorem checked3456_3464 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3464) :
    checkRoot i = true :=
  replay_split checked3456_3460 checked3460_3464 i hl hh
private theorem checked3464_3468 (i : Nat) (hl : 3464 ≤ i) (hh : i < 3468) :
    checkRoot i = true :=
  checkBlock_sound (start := 3464) (count := 4) rfl i hl hh
private theorem checked3468_3472 (i : Nat) (hl : 3468 ≤ i) (hh : i < 3472) :
    checkRoot i = true :=
  checkBlock_sound (start := 3468) (count := 4) rfl i hl hh
private theorem checked3464_3472 (i : Nat) (hl : 3464 ≤ i) (hh : i < 3472) :
    checkRoot i = true :=
  replay_split checked3464_3468 checked3468_3472 i hl hh
private theorem checked3456_3472 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3472) :
    checkRoot i = true :=
  replay_split checked3456_3464 checked3464_3472 i hl hh
private theorem checked3472_3476 (i : Nat) (hl : 3472 ≤ i) (hh : i < 3476) :
    checkRoot i = true :=
  checkBlock_sound (start := 3472) (count := 4) rfl i hl hh
private theorem checked3476_3480 (i : Nat) (hl : 3476 ≤ i) (hh : i < 3480) :
    checkRoot i = true :=
  checkBlock_sound (start := 3476) (count := 4) rfl i hl hh
private theorem checked3472_3480 (i : Nat) (hl : 3472 ≤ i) (hh : i < 3480) :
    checkRoot i = true :=
  replay_split checked3472_3476 checked3476_3480 i hl hh
private theorem checked3480_3484 (i : Nat) (hl : 3480 ≤ i) (hh : i < 3484) :
    checkRoot i = true :=
  checkBlock_sound (start := 3480) (count := 4) rfl i hl hh
private theorem checked3484_3488 (i : Nat) (hl : 3484 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  checkBlock_sound (start := 3484) (count := 4) rfl i hl hh
private theorem checked3480_3488 (i : Nat) (hl : 3480 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  replay_split checked3480_3484 checked3484_3488 i hl hh
private theorem checked3472_3488 (i : Nat) (hl : 3472 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  replay_split checked3472_3480 checked3480_3488 i hl hh
private theorem checked3456_3488 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  replay_split checked3456_3472 checked3472_3488 i hl hh
private theorem checked3488_3492 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3492) :
    checkRoot i = true :=
  checkBlock_sound (start := 3488) (count := 4) rfl i hl hh
private theorem checked3492_3496 (i : Nat) (hl : 3492 ≤ i) (hh : i < 3496) :
    checkRoot i = true :=
  checkBlock_sound (start := 3492) (count := 4) rfl i hl hh
private theorem checked3488_3496 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3496) :
    checkRoot i = true :=
  replay_split checked3488_3492 checked3492_3496 i hl hh
private theorem checked3496_3500 (i : Nat) (hl : 3496 ≤ i) (hh : i < 3500) :
    checkRoot i = true :=
  checkBlock_sound (start := 3496) (count := 4) rfl i hl hh
private theorem checked3500_3504 (i : Nat) (hl : 3500 ≤ i) (hh : i < 3504) :
    checkRoot i = true :=
  checkBlock_sound (start := 3500) (count := 4) rfl i hl hh
private theorem checked3496_3504 (i : Nat) (hl : 3496 ≤ i) (hh : i < 3504) :
    checkRoot i = true :=
  replay_split checked3496_3500 checked3500_3504 i hl hh
private theorem checked3488_3504 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3504) :
    checkRoot i = true :=
  replay_split checked3488_3496 checked3496_3504 i hl hh
private theorem checked3504_3508 (i : Nat) (hl : 3504 ≤ i) (hh : i < 3508) :
    checkRoot i = true :=
  checkBlock_sound (start := 3504) (count := 4) rfl i hl hh
private theorem checked3508_3512 (i : Nat) (hl : 3508 ≤ i) (hh : i < 3512) :
    checkRoot i = true :=
  checkBlock_sound (start := 3508) (count := 4) rfl i hl hh
private theorem checked3504_3512 (i : Nat) (hl : 3504 ≤ i) (hh : i < 3512) :
    checkRoot i = true :=
  replay_split checked3504_3508 checked3508_3512 i hl hh
private theorem checked3512_3516 (i : Nat) (hl : 3512 ≤ i) (hh : i < 3516) :
    checkRoot i = true :=
  checkBlock_sound (start := 3512) (count := 4) rfl i hl hh
private theorem checked3516_3520 (i : Nat) (hl : 3516 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  checkBlock_sound (start := 3516) (count := 4) rfl i hl hh
private theorem checked3512_3520 (i : Nat) (hl : 3512 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3512_3516 checked3516_3520 i hl hh
private theorem checked3504_3520 (i : Nat) (hl : 3504 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3504_3512 checked3512_3520 i hl hh
private theorem checked3488_3520 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3488_3504 checked3504_3520 i hl hh
private theorem checked3456_3520 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3456_3488 checked3488_3520 i hl hh
private theorem checked3520_3524 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3524) :
    checkRoot i = true :=
  checkBlock_sound (start := 3520) (count := 4) rfl i hl hh
private theorem checked3524_3528 (i : Nat) (hl : 3524 ≤ i) (hh : i < 3528) :
    checkRoot i = true :=
  checkBlock_sound (start := 3524) (count := 4) rfl i hl hh
private theorem checked3520_3528 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3528) :
    checkRoot i = true :=
  replay_split checked3520_3524 checked3524_3528 i hl hh
private theorem checked3528_3532 (i : Nat) (hl : 3528 ≤ i) (hh : i < 3532) :
    checkRoot i = true :=
  checkBlock_sound (start := 3528) (count := 4) rfl i hl hh
private theorem checked3532_3536 (i : Nat) (hl : 3532 ≤ i) (hh : i < 3536) :
    checkRoot i = true :=
  checkBlock_sound (start := 3532) (count := 4) rfl i hl hh
private theorem checked3528_3536 (i : Nat) (hl : 3528 ≤ i) (hh : i < 3536) :
    checkRoot i = true :=
  replay_split checked3528_3532 checked3532_3536 i hl hh
private theorem checked3520_3536 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3536) :
    checkRoot i = true :=
  replay_split checked3520_3528 checked3528_3536 i hl hh
private theorem checked3536_3540 (i : Nat) (hl : 3536 ≤ i) (hh : i < 3540) :
    checkRoot i = true :=
  checkBlock_sound (start := 3536) (count := 4) rfl i hl hh
private theorem checked3540_3544 (i : Nat) (hl : 3540 ≤ i) (hh : i < 3544) :
    checkRoot i = true :=
  checkBlock_sound (start := 3540) (count := 4) rfl i hl hh
private theorem checked3536_3544 (i : Nat) (hl : 3536 ≤ i) (hh : i < 3544) :
    checkRoot i = true :=
  replay_split checked3536_3540 checked3540_3544 i hl hh
private theorem checked3544_3548 (i : Nat) (hl : 3544 ≤ i) (hh : i < 3548) :
    checkRoot i = true :=
  checkBlock_sound (start := 3544) (count := 4) rfl i hl hh
private theorem checked3548_3552 (i : Nat) (hl : 3548 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  checkBlock_sound (start := 3548) (count := 4) rfl i hl hh
private theorem checked3544_3552 (i : Nat) (hl : 3544 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  replay_split checked3544_3548 checked3548_3552 i hl hh
private theorem checked3536_3552 (i : Nat) (hl : 3536 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  replay_split checked3536_3544 checked3544_3552 i hl hh
private theorem checked3520_3552 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  replay_split checked3520_3536 checked3536_3552 i hl hh
private theorem checked3552_3556 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3556) :
    checkRoot i = true :=
  checkBlock_sound (start := 3552) (count := 4) rfl i hl hh
private theorem checked3556_3560 (i : Nat) (hl : 3556 ≤ i) (hh : i < 3560) :
    checkRoot i = true :=
  checkBlock_sound (start := 3556) (count := 4) rfl i hl hh
private theorem checked3552_3560 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3560) :
    checkRoot i = true :=
  replay_split checked3552_3556 checked3556_3560 i hl hh
private theorem checked3560_3564 (i : Nat) (hl : 3560 ≤ i) (hh : i < 3564) :
    checkRoot i = true :=
  checkBlock_sound (start := 3560) (count := 4) rfl i hl hh
private theorem checked3564_3568 (i : Nat) (hl : 3564 ≤ i) (hh : i < 3568) :
    checkRoot i = true :=
  checkBlock_sound (start := 3564) (count := 4) rfl i hl hh
private theorem checked3560_3568 (i : Nat) (hl : 3560 ≤ i) (hh : i < 3568) :
    checkRoot i = true :=
  replay_split checked3560_3564 checked3564_3568 i hl hh
private theorem checked3552_3568 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3568) :
    checkRoot i = true :=
  replay_split checked3552_3560 checked3560_3568 i hl hh
private theorem checked3568_3572 (i : Nat) (hl : 3568 ≤ i) (hh : i < 3572) :
    checkRoot i = true :=
  checkBlock_sound (start := 3568) (count := 4) rfl i hl hh
private theorem checked3572_3576 (i : Nat) (hl : 3572 ≤ i) (hh : i < 3576) :
    checkRoot i = true :=
  checkBlock_sound (start := 3572) (count := 4) rfl i hl hh
private theorem checked3568_3576 (i : Nat) (hl : 3568 ≤ i) (hh : i < 3576) :
    checkRoot i = true :=
  replay_split checked3568_3572 checked3572_3576 i hl hh
private theorem checked3576_3580 (i : Nat) (hl : 3576 ≤ i) (hh : i < 3580) :
    checkRoot i = true :=
  checkBlock_sound (start := 3576) (count := 4) rfl i hl hh
private theorem checked3580_3584 (i : Nat) (hl : 3580 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  checkBlock_sound (start := 3580) (count := 4) rfl i hl hh
private theorem checked3576_3584 (i : Nat) (hl : 3576 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3576_3580 checked3580_3584 i hl hh
private theorem checked3568_3584 (i : Nat) (hl : 3568 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3568_3576 checked3576_3584 i hl hh
private theorem checked3552_3584 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3552_3568 checked3568_3584 i hl hh
private theorem checked3520_3584 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3520_3552 checked3552_3584 i hl hh
private theorem checked3456_3584 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3456_3520 checked3520_3584 i hl hh

theorem covered (i : Nat) (hl : 3456 ≤ i)
    (hh : i < 3584) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3456_3584 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3456
