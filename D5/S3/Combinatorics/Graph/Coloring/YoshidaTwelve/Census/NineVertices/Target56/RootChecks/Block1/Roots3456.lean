/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3456
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3456.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3456

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 7360), (1, leaf 7361)],
  branch [(0, leaf 7343), (1, leaf 7344)],
  branch [(0, leaf 7345), (1, leaf 7346)],
  branch [(0, leaf 7365), (2, leaf 7366)],
  branch [(0, leaf 7367), (128, leaf 7368), (129, leaf 7369), (131, leaf 7370)],
  branch [(0, leaf 7371), (1, leaf 7372)],
  branch [(0, leaf 7373), (1, leaf 7374), (3, leaf 7375), (7, leaf 7376), (15, leaf 7377)],
  branch [(0, leaf 7378), (1, leaf 7379)],
  branch [(0, leaf 7380), (1, leaf 7381)],
  branch [(0, leaf 7382), (1, leaf 7383)],
  branch [(0, leaf 7384), (1, leaf 7385), (3, leaf 7386), (7, leaf 7387), (15, leaf 7388)],
  branch [(0, leaf 7389), (1, leaf 7383)],
  branch [(0, leaf 7390), (1, leaf 7391), (3, leaf 7392), (7, leaf 7393), (15, leaf 7394)],
  branch [(0, leaf 7395), (1, leaf 7396)],
  branch [(0, leaf 7371), (1, leaf 7372)],
  branch [(0, leaf 7397), (1, leaf 7398), (3, leaf 7399), (7, leaf 7400), (15, leaf 7377)],
  branch [(0, leaf 7378), (1, leaf 7379)],
  branch [(0, leaf 7380), (1, leaf 7381)],
  branch [(0, leaf 7401), (1, leaf 7383)],
  branch [(0, leaf 7371), (1, leaf 7372)],
  branch [(0, leaf 7402), (1, leaf 7403), (2, leaf 7404), (3, leaf 7405), (7, leaf 7406), (15, leaf
    7377)],
  branch [(0, leaf 7378), (1, leaf 7379)],
  branch [(0, leaf 7380), (1, leaf 7381)],
  branch [(0, leaf 7373), (1, leaf 7374), (3, leaf 7375), (7, leaf 7376), (15, leaf 7377)],
  branch [(0, leaf 7380), (1, leaf 7381)],
  branch [(0, leaf 7390), (1, leaf 7391), (3, leaf 7407), (7, leaf 7393), (15, leaf 7394)],
  branch [(0, leaf 7408), (1, leaf 7409)],
  branch [(0, leaf 7395), (1, leaf 7396)],
  branch [(0, leaf 7371), (1, leaf 7372)],
  branch [(0, leaf 7402), (1, leaf 7403), (2, leaf 7404), (3, leaf 7405), (7, leaf 7410), (23, leaf 7411),
    (55, leaf 7412), (119, leaf 7413), (247, branch [(0, leaf 2974), (1, leaf 2975)]), (255, leaf 7377)],
  branch [(0, leaf 7380), (1, leaf 7381)],
  branch [(0, leaf 7414), (128, branch [(0, leaf 2976), (1, leaf 2977)]), (129, leaf 7415), (130, leaf
    7416), (131, leaf 7417), (132, leaf 7418), (135, leaf 7419), (136, leaf 7420), (143, leaf 7421), (144,
    leaf 7422), (159, leaf 7423), (160, leaf 7424), (191, leaf 7425), (192, leaf 7426), (255, leaf 7427)],
  branch [(0, leaf 7428), (1, leaf 7196), (3, leaf 7197), (7, leaf 7198), (15, leaf 7429)],
  branch [(0, leaf 7430), (1, leaf 7431), (3, leaf 7432), (7, leaf 7433), (15, leaf 7206)],
  branch [(0, leaf 7214), (1, leaf 7215)],
  branch [(0, leaf 7428), (1, leaf 7196), (3, leaf 7197), (7, leaf 7198), (15, leaf 7429)],
  branch [(0, leaf 7200), (1, leaf 7201)],
  branch [(0, leaf 7220), (1, leaf 7221)],
  branch [(0, leaf 7430), (1, leaf 7434), (3, leaf 7432), (7, leaf 7435), (15, leaf 7206)],
  branch [(0, leaf 7207), (1, leaf 7208), (3, leaf 7436), (7, leaf 7437), (15, leaf 7211)],
  branch [(0, leaf 7438), (1, leaf 7221)],
  branch [(0, leaf 7228), (1, leaf 7439)],
  branch [(0, leaf 7214), (1, leaf 7215)],
  branch [(0, leaf 7440), (1, leaf 7231), (3, leaf 7441), (7, leaf 7442), (15, leaf 7429)],
  branch [(0, leaf 7200), (1, leaf 7201)],
  branch [(0, leaf 7220), (1, leaf 7221)],
  branch [(0, leaf 7443), (1, leaf 7213)],
  branch [(0, leaf 7444), (1, leaf 7445), (2, leaf 7446), (3, leaf 7447), (7, leaf 7448), (15, leaf
    7429)],
  branch [(0, leaf 7200), (1, leaf 7201)],
  branch [(0, leaf 7220), (1, leaf 7221)],
  branch [(0, leaf 7430), (1, leaf 7449), (3, leaf 7432), (7, leaf 7450), (15, leaf 7206)],
  branch [(0, leaf 7207), (1, leaf 7208), (3, leaf 7436), (7, leaf 7437), (15, leaf 7211)],
  branch [(0, leaf 7438), (1, leaf 7221)],
  branch [(0, leaf 7200), (1, leaf 7213)],
  branch [(0, leaf 7235), (1, leaf 7236)],
  branch [(0, leaf 7228), (1, leaf 7439)],
  branch [(0, leaf 7444), (1, leaf 7445), (2, leaf 7446), (3, leaf 7447), (7, leaf 7451), (23, leaf 7452),
    (55, leaf 7453), (119, leaf 7454), (247, branch [(0, leaf 2978), (1, leaf 2979)]), (255, leaf 7429)],
  branch [(0, leaf 7200), (1, leaf 7201)],
  branch [(0, leaf 7220), (1, leaf 7221)],
  branch [(0, leaf 7455), (128, branch [(0, leaf 2968), (1, leaf 2969)]), (129, leaf 7246), (130, leaf
    7247), (131, leaf 7456), (132, leaf 7249), (136, leaf 7250), (144, leaf 7251), (160, leaf 7252), (192,
    leaf 7253)],
  branch [(0, leaf 7457), (1, leaf 7458)],
  branch [(0, leaf 7459), (1, leaf 7460)],
  branch [(0, leaf 7461), (1, leaf 7462)],
  branch [(0, leaf 7463), (1, leaf 7464)],
  branch [(0, leaf 7465), (1, leaf 7466)],
  branch [(0, leaf 7457), (1, leaf 7458)],
  branch [(0, leaf 7463), (1, leaf 7464)],
  branch [(0, leaf 7463), (1, leaf 7464)],
  branch [(0, leaf 7465), (1, leaf 7467)],
  branch [(0, leaf 7459), (1, leaf 7460)],
  branch [(0, leaf 7465), (1, leaf 7466)],
  branch [(0, leaf 7468), (1, leaf 7469)],
  branch [(0, leaf 7461), (1, leaf 7462)],
  branch [(0, leaf 7457), (1, leaf 7458)],
  branch [(0, leaf 7463), (1, leaf 7464)],
  branch [(0, leaf 7465), (1, leaf 7466)],
  branch [(0, leaf 7470), (1, leaf 7460)],
  branch [(0, leaf 7457), (1, leaf 7458)],
  branch [(0, leaf 7463), (1, leaf 7464)],
  branch [(0, leaf 7463), (1, leaf 7464)],
  branch [(0, leaf 7465), (1, leaf 7466)],
  branch [(0, leaf 7471), (1, leaf 7460)],
  branch [(0, leaf 7459), (1, leaf 7460)],
  branch [(0, leaf 7472), (1, leaf 7473)],
  branch [(0, leaf 7468), (1, leaf 7469)],
  branch [(0, leaf 7457), (1, leaf 7458)],
  branch [(0, leaf 7463), (1, leaf 7464)],
  branch [(0, leaf 7474), (128, leaf 7475), (129, leaf 7476), (131, leaf 7477)],
  branch [(0, leaf 7478), (1, leaf 7479)],
  branch [(0, leaf 7349), (1, leaf 7479)],
  branch [(0, leaf 7480), (1, leaf 7481)],
  branch [(0, leaf 7482), (1, leaf 7483)],
  branch [(0, leaf 7484), (1, leaf 7485)],
  branch [(0, leaf 7486), (1, leaf 7479)],
  branch [(0, leaf 7487), (1, leaf 7488)],
  branch [(0, leaf 7482), (1, leaf 7483)],
  branch [(0, leaf 7478), (1, leaf 7479)],
  branch [(0, leaf 7349), (1, leaf 7479)],
  branch [(0, leaf 7489), (1, leaf 7490)],
  branch [(0, leaf 7480), (1, leaf 7481)],
  branch [(0, leaf 7482), (1, leaf 7483)],
  branch [(0, leaf 7484), (1, leaf 7485)],
  branch [(0, leaf 7491), (2, leaf 7492)],
  branch [(0, leaf 7493), (128, leaf 7494), (129, leaf 7495), (131, leaf 7496)],
  branch [(0, leaf 7497), (1, leaf 7498)],
  branch [(0, leaf 7499), (1, leaf 7500)],
  branch [(0, leaf 7501), (1, leaf 7502)],
  branch [(0, leaf 7503), (1, leaf 7504), (3, leaf 7505), (7, leaf 7506), (15, leaf 7507)],
  branch [(0, leaf 7508), (1, leaf 7509)],
  branch [(0, leaf 7510), (1, leaf 7511)],
  branch [(0, leaf 7318), (1, leaf 7498)],
  branch [(0, leaf 7499), (1, leaf 7498)],
  branch [(0, leaf 7512), (1, leaf 7513), (3, leaf 7514), (7, leaf 7515), (15, leaf 7507)],
  branch [(0, leaf 7497), (1, leaf 7498)],
  branch [(0, leaf 7516), (1, leaf 7517), (2, leaf 7518), (3, leaf 7519), (7, leaf 7520), (15, leaf
    7521)],
  branch [(0, leaf 7325), (1, leaf 7522)],
  branch [(0, leaf 7501), (1, leaf 7502)],
  branch [(0, leaf 7510), (1, leaf 7511)],
  branch [(0, leaf 7523), (2, leaf 7524)],
  branch [(0, leaf 7525), (1, leaf 7526)],
  branch [(0, leaf 7527), (1, leaf 7528)],
  branch [(0, leaf 7529), (1, leaf 7530)],
  branch [(0, leaf 7531), (1, leaf 7532)],
  branch [(0, leaf 7533), (1, leaf 7534)],
  branch [(0, leaf 7535), (1, leaf 7536)],
  branch [(0, leaf 7537), (1, leaf 7526)],
  branch [(0, leaf 7529), (1, leaf 7530)],
  branch [(0, leaf 7538), (1, leaf 7526)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3456
