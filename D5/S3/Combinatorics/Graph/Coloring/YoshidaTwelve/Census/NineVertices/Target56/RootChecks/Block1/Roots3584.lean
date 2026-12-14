/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3584
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3584.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3584

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 7531), (1, leaf 7532)],
  branch [(0, leaf 7535), (1, leaf 7536)],
  branch [(0, leaf 7525), (1, leaf 7526)],
  branch [(0, leaf 7535), (1, leaf 7536)],
  branch [(0, leaf 7539), (1, leaf 7526)],
  branch [(0, leaf 7540), (1, leaf 7526)],
  branch [(0, leaf 7541), (1, leaf 7542)],
  branch [(0, leaf 7543), (1, leaf 7544)],
  branch [(0, leaf 7529), (1, leaf 7530)],
  branch [(0, leaf 7535), (1, leaf 7536)],
  branch [(0, leaf 7545), (2, leaf 7546)],
  branch [(0, leaf 7547), (1, leaf 7548)],
  branch [(0, leaf 7549), (1, leaf 7550)],
  branch [(0, leaf 7551), (1, leaf 7552)],
  branch [(0, leaf 7553), (1, leaf 7554)],
  branch [(0, leaf 7555), (1, leaf 7556)],
  branch [(0, leaf 7557), (1, leaf 7558)],
  branch [(0, leaf 7559), (1, leaf 7548)],
  branch [(0, leaf 7551), (1, leaf 7552)],
  branch [(0, leaf 7553), (1, leaf 7554)],
  branch [(0, leaf 7555), (1, leaf 7556)],
  branch [(0, leaf 7557), (1, leaf 7558)],
  branch [(0, leaf 7560), (1, leaf 7548)],
  branch [(0, leaf 7553), (1, leaf 7554)],
  branch [(0, leaf 7555), (1, leaf 7556)],
  branch [(0, leaf 7557), (1, leaf 7558)],
  branch [(0, leaf 7547), (1, leaf 7548)],
  branch [(0, leaf 7555), (1, leaf 7556)],
  branch [(0, leaf 7557), (1, leaf 7558)],
  branch [(0, leaf 7561), (1, leaf 7548)],
  branch [(0, leaf 7562), (1, leaf 7548)],
  branch [(0, leaf 7563), (1, leaf 7564)],
  branch [(0, leaf 7565), (1, leaf 7566)],
  branch [(0, leaf 7549), (1, leaf 7550)],
  branch [(0, leaf 7551), (1, leaf 7552)],
  branch [(0, leaf 7553), (1, leaf 7554)],
  branch [(0, leaf 7555), (1, leaf 7556)],
  branch [(0, leaf 7557), (1, leaf 7558)],
  branch [(0, leaf 7567), (2, leaf 7568)],
  branch [(0, leaf 7569), (128, leaf 7570), (129, leaf 7571), (131, leaf 7572)],
  branch [(0, leaf 7573), (1, leaf 7574)],
  branch [(0, leaf 7575), (1, leaf 7576)],
  branch [(0, leaf 7577), (1, leaf 7578)],
  branch [(0, leaf 7579), (1, leaf 7580)],
  branch [(0, leaf 7581), (1, leaf 7582)],
  branch [(0, leaf 7583), (1, leaf 7584)],
  branch [(0, leaf 7585), (1, leaf 7574)],
  branch [(0, leaf 7586), (1, leaf 7574)],
  branch [(0, leaf 7573), (1, leaf 7574)],
  branch [(0, leaf 7587), (1, leaf 7574)],
  branch [(0, leaf 7363), (1, leaf 7364)],
  branch [(0, leaf 7575), (1, leaf 7576)],
  branch [(0, leaf 7577), (1, leaf 7578)],
  branch [(0, leaf 7579), (1, leaf 7580)],
  branch [(0, leaf 7581), (1, leaf 7582)],
  branch [(0, leaf 7583), (1, leaf 7584)],
  branch [(0, leaf 7588), (2, leaf 7589)],
  branch [(0, leaf 7590), (128, leaf 7591), (129, leaf 7592), (131, leaf 7593)],
  branch [(0, leaf 7594), (1, leaf 7595)],
  branch [(0, leaf 7596), (1, leaf 7597)],
  branch [(0, leaf 7598), (1, leaf 7599)],
  branch [(0, leaf 7600), (1, leaf 7601), (3, leaf 7602), (7, leaf 7603), (15, leaf 7604)],
  branch [(0, leaf 7605), (1, leaf 7606)],
  branch [(0, leaf 7607), (1, leaf 7608)],
  branch [(0, leaf 7318), (1, leaf 7595)],
  branch [(0, leaf 7598), (1, leaf 7599)],
  branch [(0, leaf 7609), (1, leaf 7595)],
  branch [(0, leaf 7610), (1, leaf 7611), (2, leaf 7612), (3, leaf 7613), (7, leaf 7614), (15, leaf
    7604)],
  branch [(0, leaf 7615), (1, leaf 7595)],
  branch [(0, leaf 7616), (1, leaf 7595)],
  branch [(0, leaf 7594), (1, leaf 7595)],
  branch [(0, leaf 7617), (1, leaf 7618)],
  branch [(0, leaf 7598), (1, leaf 7599)],
  branch [(0, leaf 7430), (1, leaf 7434), (3, leaf 7432), (7, leaf 7435), (15, leaf 7206)],
  branch [(0, leaf 7619), (1, leaf 7620), (3, leaf 7621), (7, leaf 7622), (15, leaf 7227)],
  branch [(0, leaf 7228), (1, leaf 7439)],
  branch [(0, leaf 7623), (1, leaf 7624), (3, leaf 7441), (7, leaf 7442), (15, leaf 7429)],
  branch [(0, leaf 7200), (1, leaf 7201)],
  branch [(0, leaf 7443), (1, leaf 7213)],
  branch [(0, leaf 7235), (1, leaf 7236)],
  branch [(0, leaf 7228), (1, leaf 7439)],
  branch [(0, leaf 7625), (1, leaf 7626)],
  branch [(0, leaf 7627), (1, leaf 7626)],
  branch [(0, leaf 7628), (1, leaf 7629)],
  branch [(0, leaf 7630), (1, leaf 7631)],
  branch [(0, leaf 7632), (1, leaf 7633)],
  branch [(0, leaf 7559), (1, leaf 7626)],
  branch [(0, leaf 7634), (1, leaf 7635)],
  branch [(0, leaf 7630), (1, leaf 7631)],
  branch [(0, leaf 7632), (1, leaf 7633)],
  branch [(0, leaf 7636), (1, leaf 7637)],
  branch [(0, leaf 7638), (1, leaf 7626)],
  branch [(0, leaf 7625), (1, leaf 7626)],
  branch [(0, leaf 7627), (1, leaf 7626)],
  branch [(0, leaf 7565), (1, leaf 7566)],
  branch [(0, leaf 7628), (1, leaf 7629)],
  branch [(0, leaf 7639), (2, leaf 7640)],
  branch [(0, leaf 7641), (1, leaf 7271)],
  branch [(0, leaf 7642), (1, leaf 7261)],
  branch [(0, leaf 7643), (1, leaf 7255)],
  branch [(0, leaf 7644), (1, leaf 7645)],
  branch [(0, leaf 7641), (1, leaf 7271)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7646), (1, leaf 7261)],
  branch [(0, leaf 7647), (1, leaf 7259)],
  branch [(0, leaf 7648), (1, leaf 7263)],
  branch [(0, leaf 7641), (1, leaf 7271)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7649), (1, leaf 7263)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7650), (1, leaf 7263)],
  branch [(0, leaf 7651), (1, leaf 7263)],
  branch [(0, leaf 7652), (1, leaf 7263)],
  branch [(0, leaf 7643), (1, leaf 7255)],
  branch [(0, leaf 7276), (1, leaf 7653)],
  branch [(0, leaf 7644), (1, leaf 7645)],
  branch [(0, leaf 7641), (1, leaf 7271)],
  branch [(0, leaf 7647), (1, leaf 7259)],
  branch [(0, leaf 7654), (2, leaf 7655)],
  branch [(0, leaf 7656), (1, leaf 7657)],
  branch [(0, leaf 7658), (1, leaf 7659)],
  branch [(0, leaf 7660), (1, leaf 7661)],
  branch [(0, leaf 7537), (1, leaf 7662)],
  branch [(0, leaf 7656), (1, leaf 7657)],
  branch [(0, leaf 7658), (1, leaf 7659)],
  branch [(0, leaf 7663), (2, leaf 7664)],
  branch [(0, leaf 7665), (1, leaf 7666), (2, leaf 7667), (3, leaf 7668), (7, leaf 7506), (15, leaf
    7669)],
  branch [(0, leaf 7318), (1, leaf 7670)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3584
