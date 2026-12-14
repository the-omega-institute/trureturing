/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3584
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3584.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3584

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4282), (1, leaf 4283)],
  branch [(0, leaf 4286), (1, leaf 4287)],
  branch [(0, leaf 4276), (1, leaf 4277)],
  branch [(0, leaf 4286), (1, leaf 4287)],
  branch [(0, leaf 4276), (1, leaf 4277)],
  branch [(0, leaf 4276), (1, leaf 4277)],
  branch [(0, leaf 4288), (1, leaf 4289)],
  branch [(0, leaf 4264), (1, leaf 4290)],
  branch [(0, leaf 4280), (1, leaf 4281)],
  branch [(0, leaf 4286), (1, leaf 4287)],
  branch [(0, leaf 4276), (1, leaf 4277)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4293), (1, leaf 4294)],
  branch [(0, leaf 4295), (1, leaf 4296)],
  branch [(0, leaf 4297), (1, leaf 4298)],
  branch [(0, leaf 4299), (1, leaf 4300)],
  branch [(0, leaf 4301), (1, leaf 4302)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4295), (1, leaf 4296)],
  branch [(0, leaf 4297), (1, leaf 4298)],
  branch [(0, leaf 4299), (1, leaf 4300)],
  branch [(0, leaf 4301), (1, leaf 4302)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4297), (1, leaf 4298)],
  branch [(0, leaf 4299), (1, leaf 4300)],
  branch [(0, leaf 4301), (1, leaf 4302)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4299), (1, leaf 4300)],
  branch [(0, leaf 4301), (1, leaf 4302)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4303), (1, leaf 4304)],
  branch [(0, leaf 4305), (1, leaf 4306)],
  branch [(0, leaf 4293), (1, leaf 4294)],
  branch [(0, leaf 4295), (1, leaf 4296)],
  branch [(0, leaf 4297), (1, leaf 4298)],
  branch [(0, leaf 4299), (1, leaf 4300)],
  branch [(0, leaf 4301), (1, leaf 4302)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4307), (128, leaf 4308)],
  branch [(0, leaf 4309), (1, leaf 4176)],
  branch [(0, leaf 4310), (1, leaf 4179)],
  branch [(0, leaf 4311), (1, leaf 4179)],
  branch [(0, leaf 4312), (1, leaf 4103)],
  branch [(0, leaf 4313), (1, leaf 4107)],
  branch [(0, leaf 4314), (1, leaf 4105)],
  branch [(0, leaf 4309), (1, leaf 4176)],
  branch [(0, leaf 4309), (1, leaf 4176)],
  branch [(0, leaf 4309), (1, leaf 4176)],
  branch [(0, leaf 4309), (1, leaf 4176)],
  branch [(0, leaf 4315), (1, leaf 4179)],
  branch [(0, leaf 4310), (1, leaf 4179)],
  branch [(0, leaf 4311), (1, leaf 4179)],
  branch [(0, leaf 4312), (1, leaf 4103)],
  branch [(0, leaf 4313), (1, leaf 4107)],
  branch [(0, leaf 4314), (1, leaf 4105)],
  branch [(0, leaf 4309), (1, leaf 4176)],
  branch [(0, leaf 4316), (128, leaf 4317), (129, leaf 4179)],
  branch [(0, leaf 4318), (1, leaf 4319)],
  branch [(0, leaf 4320), (1, leaf 4321)],
  branch [(0, leaf 4322), (1, leaf 4323)],
  branch [(0, leaf 4324), (1, leaf 4325), (3, leaf 4326), (7, leaf 4327), (15, leaf 4328)],
  branch [(0, leaf 4329), (1, leaf 4330)],
  branch [(0, leaf 4331), (1, leaf 4332)],
  branch [(0, leaf 4333), (1, leaf 4319)],
  branch [(0, leaf 4322), (1, leaf 4323)],
  branch [(0, leaf 4333), (1, leaf 4319)],
  branch [(0, leaf 4334), (1, leaf 4335), (3, leaf 4336), (7, leaf 4337), (15, leaf 4328)],
  branch [(0, leaf 4333), (1, leaf 4319)],
  branch [(0, leaf 4338), (1, leaf 4319)],
  branch [(0, leaf 4318), (1, leaf 4319)],
  branch [(0, leaf 4339), (1, leaf 4340)],
  branch [(0, leaf 4322), (1, leaf 4323)],
  branch [(0, leaf 4056), (1, leaf 4057), (3, leaf 4058), (7, leaf 4341), (15, leaf 4060)],
  branch [(0, leaf 4076), (1, leaf 4077), (3, leaf 4078), (7, leaf 4342), (15, leaf 4080)],
  branch [(0, leaf 4081), (1, leaf 4233)],
  branch [(0, leaf 4083), (1, leaf 4084), (3, leaf 4085), (7, leaf 4086), (15, leaf 4053)],
  branch [(0, leaf 4054), (1, leaf 4055)],
  branch [(0, leaf 4234), (1, leaf 4067)],
  branch [(0, leaf 4088), (1, leaf 4089)],
  branch [(0, leaf 4081), (1, leaf 4233)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4343), (1, leaf 4344)],
  branch [(0, leaf 4345), (1, leaf 4346)],
  branch [(0, leaf 4347), (1, leaf 4348)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4349), (1, leaf 4350)],
  branch [(0, leaf 4345), (1, leaf 4346)],
  branch [(0, leaf 4347), (1, leaf 4348)],
  branch [(0, leaf 4351), (1, leaf 4352)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4353), (1, leaf 4354)],
  branch [(0, leaf 4343), (1, leaf 4344)],
  branch [(0, leaf 4291), (1, leaf 4292)],
  branch [(0, leaf 4311), (1, leaf 4113)],
  branch [(0, leaf 4106), (1, leaf 4107)],
  branch [(0, leaf 4100), (1, leaf 4355)],
  branch [(0, leaf 4310), (1, leaf 4115)],
  branch [(0, leaf 4311), (1, leaf 4113)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4106), (1, leaf 4107)],
  branch [(0, leaf 4314), (1, leaf 4105)],
  branch [(0, leaf 4356), (1, leaf 4241)],
  branch [(0, leaf 4311), (1, leaf 4113)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4356), (1, leaf 4241)],
  branch [(0, leaf 4102), (1, leaf 4103)],
  branch [(0, leaf 4356), (1, leaf 4241)],
  branch [(0, leaf 4356), (1, leaf 4241)],
  branch [(0, leaf 4356), (1, leaf 4241)],
  branch [(0, leaf 4100), (1, leaf 4355)],
  branch [(0, leaf 4116), (1, leaf 4117)],
  branch [(0, leaf 4310), (1, leaf 4115)],
  branch [(0, leaf 4311), (1, leaf 4113)],
  branch [(0, leaf 4314), (1, leaf 4105)],
  branch [(0, leaf 4356), (1, leaf 4241)],
  branch [(0, leaf 4357), (1, leaf 4179)],
  branch [(0, leaf 4358), (1, leaf 4179)],
  branch [(0, leaf 4359), (1, leaf 4360)],
  branch [(0, leaf 4361), (1, leaf 4362)],
  branch [(0, leaf 4264), (1, leaf 4179)],
  branch [(0, leaf 4358), (1, leaf 4179)],
  branch [(0, leaf 4361), (1, leaf 4362)],
  branch [(0, leaf 4148), (1, leaf 4149), (3, leaf 4150), (7, leaf 4363), (15, leaf 4140)],
  branch [(0, leaf 4122), (1, leaf 4123)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3584) (leaf 0))

private theorem checked3584_3588 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3588) :
    checkRoot i = true :=
  checkBlock_sound (start := 3584) (count := 4) rfl i hl hh
private theorem checked3588_3592 (i : Nat) (hl : 3588 ≤ i) (hh : i < 3592) :
    checkRoot i = true :=
  checkBlock_sound (start := 3588) (count := 4) rfl i hl hh
private theorem checked3584_3592 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3592) :
    checkRoot i = true :=
  replay_split checked3584_3588 checked3588_3592 i hl hh
private theorem checked3592_3596 (i : Nat) (hl : 3592 ≤ i) (hh : i < 3596) :
    checkRoot i = true :=
  checkBlock_sound (start := 3592) (count := 4) rfl i hl hh
private theorem checked3596_3600 (i : Nat) (hl : 3596 ≤ i) (hh : i < 3600) :
    checkRoot i = true :=
  checkBlock_sound (start := 3596) (count := 4) rfl i hl hh
private theorem checked3592_3600 (i : Nat) (hl : 3592 ≤ i) (hh : i < 3600) :
    checkRoot i = true :=
  replay_split checked3592_3596 checked3596_3600 i hl hh
private theorem checked3584_3600 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3600) :
    checkRoot i = true :=
  replay_split checked3584_3592 checked3592_3600 i hl hh
private theorem checked3600_3604 (i : Nat) (hl : 3600 ≤ i) (hh : i < 3604) :
    checkRoot i = true :=
  checkBlock_sound (start := 3600) (count := 4) rfl i hl hh
private theorem checked3604_3608 (i : Nat) (hl : 3604 ≤ i) (hh : i < 3608) :
    checkRoot i = true :=
  checkBlock_sound (start := 3604) (count := 4) rfl i hl hh
private theorem checked3600_3608 (i : Nat) (hl : 3600 ≤ i) (hh : i < 3608) :
    checkRoot i = true :=
  replay_split checked3600_3604 checked3604_3608 i hl hh
private theorem checked3608_3612 (i : Nat) (hl : 3608 ≤ i) (hh : i < 3612) :
    checkRoot i = true :=
  checkBlock_sound (start := 3608) (count := 4) rfl i hl hh
private theorem checked3612_3616 (i : Nat) (hl : 3612 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  checkBlock_sound (start := 3612) (count := 4) rfl i hl hh
private theorem checked3608_3616 (i : Nat) (hl : 3608 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  replay_split checked3608_3612 checked3612_3616 i hl hh
private theorem checked3600_3616 (i : Nat) (hl : 3600 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  replay_split checked3600_3608 checked3608_3616 i hl hh
private theorem checked3584_3616 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  replay_split checked3584_3600 checked3600_3616 i hl hh
private theorem checked3616_3620 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3620) :
    checkRoot i = true :=
  checkBlock_sound (start := 3616) (count := 4) rfl i hl hh
private theorem checked3620_3624 (i : Nat) (hl : 3620 ≤ i) (hh : i < 3624) :
    checkRoot i = true :=
  checkBlock_sound (start := 3620) (count := 4) rfl i hl hh
private theorem checked3616_3624 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3624) :
    checkRoot i = true :=
  replay_split checked3616_3620 checked3620_3624 i hl hh
private theorem checked3624_3628 (i : Nat) (hl : 3624 ≤ i) (hh : i < 3628) :
    checkRoot i = true :=
  checkBlock_sound (start := 3624) (count := 4) rfl i hl hh
private theorem checked3628_3632 (i : Nat) (hl : 3628 ≤ i) (hh : i < 3632) :
    checkRoot i = true :=
  checkBlock_sound (start := 3628) (count := 4) rfl i hl hh
private theorem checked3624_3632 (i : Nat) (hl : 3624 ≤ i) (hh : i < 3632) :
    checkRoot i = true :=
  replay_split checked3624_3628 checked3628_3632 i hl hh
private theorem checked3616_3632 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3632) :
    checkRoot i = true :=
  replay_split checked3616_3624 checked3624_3632 i hl hh
private theorem checked3632_3636 (i : Nat) (hl : 3632 ≤ i) (hh : i < 3636) :
    checkRoot i = true :=
  checkBlock_sound (start := 3632) (count := 4) rfl i hl hh
private theorem checked3636_3640 (i : Nat) (hl : 3636 ≤ i) (hh : i < 3640) :
    checkRoot i = true :=
  checkBlock_sound (start := 3636) (count := 4) rfl i hl hh
private theorem checked3632_3640 (i : Nat) (hl : 3632 ≤ i) (hh : i < 3640) :
    checkRoot i = true :=
  replay_split checked3632_3636 checked3636_3640 i hl hh
private theorem checked3640_3644 (i : Nat) (hl : 3640 ≤ i) (hh : i < 3644) :
    checkRoot i = true :=
  checkBlock_sound (start := 3640) (count := 4) rfl i hl hh
private theorem checked3644_3648 (i : Nat) (hl : 3644 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  checkBlock_sound (start := 3644) (count := 4) rfl i hl hh
private theorem checked3640_3648 (i : Nat) (hl : 3640 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3640_3644 checked3644_3648 i hl hh
private theorem checked3632_3648 (i : Nat) (hl : 3632 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3632_3640 checked3640_3648 i hl hh
private theorem checked3616_3648 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3616_3632 checked3632_3648 i hl hh
private theorem checked3584_3648 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3584_3616 checked3616_3648 i hl hh
private theorem checked3648_3652 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3652) :
    checkRoot i = true :=
  checkBlock_sound (start := 3648) (count := 4) rfl i hl hh
private theorem checked3652_3656 (i : Nat) (hl : 3652 ≤ i) (hh : i < 3656) :
    checkRoot i = true :=
  checkBlock_sound (start := 3652) (count := 4) rfl i hl hh
private theorem checked3648_3656 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3656) :
    checkRoot i = true :=
  replay_split checked3648_3652 checked3652_3656 i hl hh
private theorem checked3656_3660 (i : Nat) (hl : 3656 ≤ i) (hh : i < 3660) :
    checkRoot i = true :=
  checkBlock_sound (start := 3656) (count := 4) rfl i hl hh
private theorem checked3660_3664 (i : Nat) (hl : 3660 ≤ i) (hh : i < 3664) :
    checkRoot i = true :=
  checkBlock_sound (start := 3660) (count := 4) rfl i hl hh
private theorem checked3656_3664 (i : Nat) (hl : 3656 ≤ i) (hh : i < 3664) :
    checkRoot i = true :=
  replay_split checked3656_3660 checked3660_3664 i hl hh
private theorem checked3648_3664 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3664) :
    checkRoot i = true :=
  replay_split checked3648_3656 checked3656_3664 i hl hh
private theorem checked3664_3668 (i : Nat) (hl : 3664 ≤ i) (hh : i < 3668) :
    checkRoot i = true :=
  checkBlock_sound (start := 3664) (count := 4) rfl i hl hh
private theorem checked3668_3672 (i : Nat) (hl : 3668 ≤ i) (hh : i < 3672) :
    checkRoot i = true :=
  checkBlock_sound (start := 3668) (count := 4) rfl i hl hh
private theorem checked3664_3672 (i : Nat) (hl : 3664 ≤ i) (hh : i < 3672) :
    checkRoot i = true :=
  replay_split checked3664_3668 checked3668_3672 i hl hh
private theorem checked3672_3676 (i : Nat) (hl : 3672 ≤ i) (hh : i < 3676) :
    checkRoot i = true :=
  checkBlock_sound (start := 3672) (count := 4) rfl i hl hh
private theorem checked3676_3680 (i : Nat) (hl : 3676 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  checkBlock_sound (start := 3676) (count := 4) rfl i hl hh
private theorem checked3672_3680 (i : Nat) (hl : 3672 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  replay_split checked3672_3676 checked3676_3680 i hl hh
private theorem checked3664_3680 (i : Nat) (hl : 3664 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  replay_split checked3664_3672 checked3672_3680 i hl hh
private theorem checked3648_3680 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  replay_split checked3648_3664 checked3664_3680 i hl hh
private theorem checked3680_3684 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3684) :
    checkRoot i = true :=
  checkBlock_sound (start := 3680) (count := 4) rfl i hl hh
private theorem checked3684_3688 (i : Nat) (hl : 3684 ≤ i) (hh : i < 3688) :
    checkRoot i = true :=
  checkBlock_sound (start := 3684) (count := 4) rfl i hl hh
private theorem checked3680_3688 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3688) :
    checkRoot i = true :=
  replay_split checked3680_3684 checked3684_3688 i hl hh
private theorem checked3688_3692 (i : Nat) (hl : 3688 ≤ i) (hh : i < 3692) :
    checkRoot i = true :=
  checkBlock_sound (start := 3688) (count := 4) rfl i hl hh
private theorem checked3692_3696 (i : Nat) (hl : 3692 ≤ i) (hh : i < 3696) :
    checkRoot i = true :=
  checkBlock_sound (start := 3692) (count := 4) rfl i hl hh
private theorem checked3688_3696 (i : Nat) (hl : 3688 ≤ i) (hh : i < 3696) :
    checkRoot i = true :=
  replay_split checked3688_3692 checked3692_3696 i hl hh
private theorem checked3680_3696 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3696) :
    checkRoot i = true :=
  replay_split checked3680_3688 checked3688_3696 i hl hh
private theorem checked3696_3700 (i : Nat) (hl : 3696 ≤ i) (hh : i < 3700) :
    checkRoot i = true :=
  checkBlock_sound (start := 3696) (count := 4) rfl i hl hh
private theorem checked3700_3704 (i : Nat) (hl : 3700 ≤ i) (hh : i < 3704) :
    checkRoot i = true :=
  checkBlock_sound (start := 3700) (count := 4) rfl i hl hh
private theorem checked3696_3704 (i : Nat) (hl : 3696 ≤ i) (hh : i < 3704) :
    checkRoot i = true :=
  replay_split checked3696_3700 checked3700_3704 i hl hh
private theorem checked3704_3708 (i : Nat) (hl : 3704 ≤ i) (hh : i < 3708) :
    checkRoot i = true :=
  checkBlock_sound (start := 3704) (count := 4) rfl i hl hh
private theorem checked3708_3712 (i : Nat) (hl : 3708 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  checkBlock_sound (start := 3708) (count := 4) rfl i hl hh
private theorem checked3704_3712 (i : Nat) (hl : 3704 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3704_3708 checked3708_3712 i hl hh
private theorem checked3696_3712 (i : Nat) (hl : 3696 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3696_3704 checked3704_3712 i hl hh
private theorem checked3680_3712 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3680_3696 checked3696_3712 i hl hh
private theorem checked3648_3712 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3648_3680 checked3680_3712 i hl hh
private theorem checked3584_3712 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3584_3648 checked3648_3712 i hl hh

theorem covered (i : Nat) (hl : 3584 ≤ i)
    (hh : i < 3712) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3584_3712 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3584
