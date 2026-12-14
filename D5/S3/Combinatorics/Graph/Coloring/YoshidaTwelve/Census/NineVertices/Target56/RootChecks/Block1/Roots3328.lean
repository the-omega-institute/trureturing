/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3328
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3328.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3328

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 7180), (1, leaf 7181)],
  branch [(0, leaf 7184), (1, leaf 7185)],
  branch [(0, leaf 7186), (1, leaf 7187), (2, leaf 7188), (3, leaf 7189), (7, leaf 7107), (15, leaf
    7190)],
  branch [(0, leaf 7191), (1, leaf 7192)],
  branch [(0, leaf 7123), (1, leaf 7124)],
  branch [(0, leaf 7193), (1, leaf 7194)],
  branch [(0, leaf 7195), (1, leaf 7196), (3, leaf 7197), (7, leaf 7198), (15, leaf 7199)],
  branch [(0, leaf 7200), (1, leaf 7201)],
  branch [(0, leaf 7202), (1, leaf 7203), (3, leaf 7204), (7, leaf 7205), (15, leaf 7206)],
  branch [(0, leaf 7207), (1, leaf 7208), (3, leaf 7209), (7, leaf 7210), (15, leaf 7211)],
  branch [(0, leaf 7212), (1, leaf 7213)],
  branch [(0, leaf 7214), (1, leaf 7215)],
  branch [(0, leaf 7216), (1, leaf 7217), (3, leaf 7218), (7, leaf 7219), (15, leaf 7199)],
  branch [(0, leaf 7200), (1, leaf 7201)],
  branch [(0, leaf 7220), (1, leaf 7221)],
  branch [(0, leaf 7202), (1, leaf 7203), (3, leaf 7204), (7, leaf 7222), (15, leaf 7206)],
  branch [(0, leaf 7223), (1, leaf 7224), (3, leaf 7225), (7, leaf 7226), (15, leaf 7227)],
  branch [(0, leaf 7228), (1, leaf 7229)],
  branch [(0, leaf 7230), (1, leaf 7231), (3, leaf 7232), (7, leaf 7233), (15, leaf 7199)],
  branch [(0, leaf 7200), (1, leaf 7201)],
  branch [(0, leaf 7234), (1, leaf 7213)],
  branch [(0, leaf 7235), (1, leaf 7236)],
  branch [(0, leaf 7237), (1, leaf 7238), (2, leaf 7239), (3, leaf 7240), (7, leaf 7241), (23, leaf 7242),
    (55, leaf 7243), (119, leaf 7244), (247, branch [(0, leaf 2966), (1, leaf 2967)]), (255, leaf 7199)],
  branch [(0, leaf 7245), (128, branch [(0, leaf 2968), (1, leaf 2969)]), (129, leaf 7246), (130, leaf
    7247), (131, leaf 7248), (132, leaf 7249), (136, leaf 7250), (144, leaf 7251), (160, leaf 7252), (192,
    leaf 7253)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7260), (1, leaf 7261)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7260), (1, leaf 7261)],
  branch [(0, leaf 7262), (1, leaf 7263)],
  branch [(0, leaf 7258), (1, leaf 7264)],
  branch [(0, leaf 7265), (1, leaf 7263)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7258), (1, leaf 7266)],
  branch [(0, leaf 7265), (1, leaf 7263)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7254), (1, leaf 7267)],
  branch [(0, leaf 7258), (1, leaf 7268)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7254), (1, leaf 7269)],
  branch [(0, leaf 7270), (1, leaf 7271)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7260), (1, leaf 7261)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7272), (1, leaf 7263)],
  branch [(0, leaf 7260), (1, leaf 7261)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7262), (1, leaf 7263)],
  branch [(0, leaf 7258), (1, leaf 7264)],
  branch [(0, leaf 7265), (1, leaf 7263)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7260), (1, leaf 7261)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7262), (1, leaf 7263)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7258), (1, leaf 7266)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7273), (1, leaf 7274)],
  branch [(0, leaf 7270), (1, leaf 7271)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7260), (1, leaf 7261)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7275), (1, leaf 7263)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7260), (1, leaf 7261)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7262), (1, leaf 7263)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7276), (1, leaf 7277)],
  branch [(0, leaf 7270), (1, leaf 7271)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7278), (128, leaf 7279), (129, leaf 7280), (131, leaf 7281), (135, leaf 7282)],
  branch [(0, leaf 7283), (1, leaf 7284)],
  branch [(0, leaf 7285), (1, leaf 7286), (3, leaf 7287), (7, leaf 7288), (15, leaf 7289)],
  branch [(0, leaf 7290), (1, leaf 7291), (3, leaf 7292), (7, leaf 7293), (15, leaf 7294)],
  branch [(0, leaf 7295), (1, leaf 7296)],
  branch [(0, leaf 7297), (1, leaf 7298), (3, leaf 7299), (7, leaf 7300), (15, leaf 7301)],
  branch [(0, leaf 7302), (1, leaf 7303), (3, leaf 7304), (7, leaf 7305), (15, leaf 7289)],
  branch [(0, leaf 7306), (1, leaf 7307), (3, leaf 7308), (7, leaf 7309), (15, leaf 7310)],
  branch [(0, leaf 7311), (1, leaf 7312)],
  branch [(0, leaf 7313), (1, leaf 7314), (3, leaf 7287), (7, leaf 7315), (15, leaf 7301)],
  branch [(0, leaf 7316), (1, leaf 7317)],
  branch [(0, leaf 7318), (1, leaf 7284)],
  branch [(0, leaf 7319), (1, leaf 7320)],
  branch [(0, leaf 7321), (1, leaf 7322), (3, leaf 7304), (7, leaf 7323), (15, leaf 7301)],
  branch [(0, leaf 7316), (1, leaf 7317)],
  branch [(0, leaf 7324), (1, leaf 7296)],
  branch [(0, leaf 7325), (1, leaf 7326)],
  branch [(0, leaf 7311), (1, leaf 7312)],
  branch [(0, leaf 7327), (1, leaf 7328), (2, leaf 7329), (3, leaf 7304), (7, leaf 7330), (23, leaf 7331),
    (55, leaf 7332), (119, leaf 7333), (247, branch [(0, leaf 2970), (1, leaf 2971)]), (255, leaf 7301)],
  branch [(0, leaf 7334), (128, branch [(0, leaf 2972), (1, leaf 2973)]), (129, leaf 7335), (130, leaf
    7336), (131, leaf 7337), (132, leaf 7338), (136, leaf 7339), (144, leaf 7340), (160, leaf 7341), (192,
    leaf 7342)],
  branch [(0, leaf 7343), (1, leaf 7344)],
  branch [(0, leaf 7345), (1, leaf 7346)],
  branch [(0, leaf 7347), (1, leaf 7348)],
  branch [(0, leaf 7349), (1, leaf 7350)],
  branch [(0, leaf 7347), (1, leaf 7351)],
  branch [(0, leaf 7352), (1, leaf 7353)],
  branch [(0, leaf 7354), (1, leaf 7355)],
  branch [(0, leaf 7343), (1, leaf 7344)],
  branch [(0, leaf 7345), (1, leaf 7346)],
  branch [(0, leaf 7347), (1, leaf 7348)],
  branch [(0, leaf 7356), (1, leaf 7350)],
  branch [(0, leaf 7345), (1, leaf 7346)],
  branch [(0, leaf 7349), (1, leaf 7350)],
  branch [(0, leaf 7347), (1, leaf 7357)],
  branch [(0, leaf 7358), (1, leaf 7350)],
  branch [(0, leaf 7359), (1, leaf 7350)],
  branch [(0, leaf 7349), (1, leaf 7350)],
  branch [(0, leaf 7360), (1, leaf 7361)],
  branch [(0, leaf 7343), (1, leaf 7344)],
  branch [(0, leaf 7345), (1, leaf 7346)],
  branch [(0, leaf 7362), (1, leaf 7350)],
  branch [(0, leaf 7354), (1, leaf 7355)],
  branch [(0, leaf 7343), (1, leaf 7344)],
  branch [(0, leaf 7345), (1, leaf 7346)],
  branch [(0, leaf 7347), (1, leaf 7348)],
  branch [(0, leaf 7356), (1, leaf 7350)],
  branch [(0, leaf 7345), (1, leaf 7346)],
  branch [(0, leaf 7349), (1, leaf 7350)],
  branch [(0, leaf 7347), (1, leaf 7357)],
  branch [(0, leaf 7358), (1, leaf 7350)],
  branch [(0, leaf 7363), (1, leaf 7364)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3328
