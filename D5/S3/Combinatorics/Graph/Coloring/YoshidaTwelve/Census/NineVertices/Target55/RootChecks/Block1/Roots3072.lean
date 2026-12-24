/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3072
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3072.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3072

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3755), (1, leaf 3756)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3757), (1, leaf 3758)],
  branch [(0, leaf 3764), (1, leaf 3765)],
  branch [(0, leaf 3760), (1, leaf 3761)],
  branch [(0, leaf 3762), (1, leaf 3763)],
  branch [(0, leaf 3751), (1, leaf 3752)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3766), (128, leaf 3767), (129, leaf 3768), (131, leaf 3769)],
  branch [(0, leaf 3770), (1, leaf 3771), (3, leaf 3772), (7, leaf 3773), (15, leaf 3774)],
  branch [(0, leaf 3770), (1, leaf 3771), (3, leaf 3775), (7, leaf 3773), (15, leaf 3774)],
  branch [(0, leaf 3776), (1, leaf 3777), (3, leaf 3778), (7, leaf 3779), (15, leaf 3780)],
  branch [(0, leaf 3781), (1, leaf 3782)],
  branch [(0, leaf 3783), (1, leaf 3784)],
  branch [(0, leaf 3785), (1, leaf 3786)],
  branch [(0, leaf 3787), (1, leaf 3788), (3, leaf 3789), (7, leaf 3790), (15, leaf 3791)],
  branch [(0, leaf 3792), (1, leaf 3793)],
  branch [(0, leaf 3794), (1, leaf 3795), (3, leaf 3796), (7, leaf 3797), (15, leaf 3791)],
  branch [(0, leaf 3792), (1, leaf 3793)],
  branch [(0, leaf 3798), (1, leaf 3782)],
  branch [(0, leaf 3799), (1, leaf 3800)],
  branch [(0, leaf 3785), (1, leaf 3786)],
  branch [(0, leaf 3801), (1, leaf 3802)],
  branch [(0, leaf 3803), (1, leaf 3804), (3, leaf 3805), (7, leaf 3806), (15, leaf 3807)],
  branch [(0, leaf 3808), (1, leaf 3809), (3, leaf 3810), (7, leaf 3811), (15, leaf 3812)],
  branch [(0, leaf 3813), (1, leaf 3814), (3, leaf 3815), (7, leaf 3816), (15, leaf 3817)],
  branch [(0, leaf 3818), (1, leaf 3819)],
  branch [(0, leaf 3820), (1, leaf 3821)],
  branch [(0, leaf 3818), (1, leaf 3822), (3, leaf 3823), (7, leaf 3824), (15, leaf 3807)],
  branch [(0, leaf 3825), (1, leaf 3826)],
  branch [(0, leaf 3801), (1, leaf 3802)],
  branch [(0, leaf 3827), (1, leaf 3828), (3, leaf 3829), (7, leaf 3830), (15, leaf 3831)],
  branch [(0, leaf 3832), (1, leaf 3833)],
  branch [(0, leaf 3834), (1, leaf 3819)],
  branch [(0, leaf 3835), (1, leaf 3836), (3, leaf 3837), (7, leaf 3838), (15, leaf 3831)],
  branch [(0, leaf 3832), (1, leaf 3833)],
  branch [(0, leaf 3839), (1, leaf 3821)],
  branch [(0, leaf 3818), (1, leaf 3819)],
  branch [(0, leaf 3840), (1, leaf 3841)],
  branch [(0, leaf 3801), (1, leaf 3802)],
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3844), (1, leaf 3845)],
  branch [(0, leaf 3846), (1, leaf 3847)],
  branch [(0, leaf 3848), (1, leaf 3849)],
  branch [(0, leaf 3850), (1, leaf 3851)],
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3846), (1, leaf 3847)],
  branch [(0, leaf 3848), (1, leaf 3849)],
  branch [(0, leaf 3850), (1, leaf 3851)],
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3850), (1, leaf 3851)],
  branch [(0, leaf 3852), (1, leaf 3853)],
  branch [(0, leaf 3850), (1, leaf 3851)],
  branch [(0, leaf 3854), (1, leaf 3855)],
  branch [(0, leaf 3764), (1, leaf 3765)],
  branch [(0, leaf 3844), (1, leaf 3845)],
  branch [(0, leaf 3846), (1, leaf 3847)],
  branch [(0, leaf 3848), (1, leaf 3849)],
  branch [(0, leaf 3850), (1, leaf 3851)],
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3856), (128, leaf 3857)],
  branch [(0, leaf 3731), (1, leaf 3732)],
  branch [(0, leaf 3733), (1, leaf 3734)],
  branch [(0, leaf 3735), (1, leaf 3858), (3, leaf 3829), (7, leaf 3859), (15, leaf 3692)],
  branch [(0, leaf 3718), (1, leaf 3719)],
  branch [(0, leaf 3693), (1, leaf 3694)],
  branch [(0, leaf 3860), (1, leaf 3861), (3, leaf 3862), (7, leaf 3863), (15, leaf 3692)],
  branch [(0, leaf 3718), (1, leaf 3719)],
  branch [(0, leaf 3693), (1, leaf 3694)],
  branch [(0, leaf 3693), (1, leaf 3694)],
  branch [(0, leaf 3739), (1, leaf 3740)],
  branch [(0, leaf 3731), (1, leaf 3732)],
  branch [(0, leaf 3733), (1, leaf 3734)],
  branch [(0, leaf 3760), (1, leaf 3864)],
  branch [(0, leaf 3762), (1, leaf 3864)],
  branch [(0, leaf 3751), (1, leaf 3752)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3764), (1, leaf 3864)],
  branch [(0, leaf 3760), (1, leaf 3864)],
  branch [(0, leaf 3762), (1, leaf 3864)],
  branch [(0, leaf 3783), (1, leaf 3784)],
  branch [(0, leaf 3825), (1, leaf 3826)],
  branch [(0, leaf 3865), (1, leaf 3864)],
  branch [(0, leaf 3866), (1, leaf 3867)],
  branch [(0, leaf 3764), (1, leaf 3864)],
  branch [(0, leaf 3865), (1, leaf 3864)],
  branch [(0, leaf 3844), (1, leaf 3845)],
  branch [(0, leaf 3764), (1, leaf 3765)],
  branch [(0, leaf 3844), (1, leaf 3845)],
  branch [(0, leaf 3842), (1, leaf 3843)],
  branch [(0, leaf 3731), (1, leaf 3732)],
  branch [(0, leaf 3868), (1, leaf 3869)],
  branch [(0, leaf 3870), (1, leaf 3871)],
  branch [(0, leaf 3872), (1, leaf 3873)],
  branch [(0, leaf 3868), (1, leaf 3869)],
  branch [(0, leaf 3874), (1, leaf 3875)],
  branch [(0, leaf 3868), (1, leaf 3869)],
  branch [(0, leaf 3876), (1, leaf 3877)],
  branch [(0, leaf 3868), (1, leaf 3869)],
  branch [(0, leaf 3878), (1, leaf 3871)],
  branch [(0, leaf 3872), (1, leaf 3873)],
  branch [(0, leaf 3874), (1, leaf 3875)],
  branch [(0, leaf 3868), (1, leaf 3869)],
  branch [(0, leaf 3879), (128, leaf 3880)],
  branch [(0, leaf 3881), (1, leaf 3882)],
  branch [(0, leaf 3883), (1, leaf 3882)],
  branch [(0, leaf 3884), (1, leaf 3885)],
  branch [(0, leaf 3886), (1, leaf 3887)],
  branch [(0, leaf 3883), (1, leaf 3882)],
  branch [(0, leaf 3884), (1, leaf 3885)],
  branch [(0, leaf 3888), (1, leaf 3889)],
  branch [(0, leaf 3886), (1, leaf 3887)],
  branch [(0, leaf 3884), (1, leaf 3885)],
  branch [(0, leaf 3888), (1, leaf 3889)],
  branch [(0, leaf 3886), (1, leaf 3887)],
  branch [(0, leaf 3888), (1, leaf 3889)],
  branch [(0, leaf 3886), (1, leaf 3887)],
  branch [(0, leaf 3890), (1, leaf 3891)],
  branch [(0, leaf 3886), (1, leaf 3887)],
  branch [(0, leaf 3892), (1, leaf 3882)],
  branch [(0, leaf 3881), (1, leaf 3882)],
  branch [(0, leaf 3883), (1, leaf 3882)],
  branch [(0, leaf 3884), (1, leaf 3885)],
  branch [(0, leaf 3888), (1, leaf 3889)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3072) (leaf 0))

private theorem checked3072_3076 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3076) :
    checkRoot i = true :=
  checkBlock_sound (start := 3072) (count := 4) rfl i hl hh
private theorem checked3076_3080 (i : Nat) (hl : 3076 ≤ i) (hh : i < 3080) :
    checkRoot i = true :=
  checkBlock_sound (start := 3076) (count := 4) rfl i hl hh
private theorem checked3072_3080 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3080) :
    checkRoot i = true :=
  replay_split checked3072_3076 checked3076_3080 i hl hh
private theorem checked3080_3084 (i : Nat) (hl : 3080 ≤ i) (hh : i < 3084) :
    checkRoot i = true :=
  checkBlock_sound (start := 3080) (count := 4) rfl i hl hh
private theorem checked3084_3088 (i : Nat) (hl : 3084 ≤ i) (hh : i < 3088) :
    checkRoot i = true :=
  checkBlock_sound (start := 3084) (count := 4) rfl i hl hh
private theorem checked3080_3088 (i : Nat) (hl : 3080 ≤ i) (hh : i < 3088) :
    checkRoot i = true :=
  replay_split checked3080_3084 checked3084_3088 i hl hh
private theorem checked3072_3088 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3088) :
    checkRoot i = true :=
  replay_split checked3072_3080 checked3080_3088 i hl hh
private theorem checked3088_3092 (i : Nat) (hl : 3088 ≤ i) (hh : i < 3092) :
    checkRoot i = true :=
  checkBlock_sound (start := 3088) (count := 4) rfl i hl hh
private theorem checked3092_3096 (i : Nat) (hl : 3092 ≤ i) (hh : i < 3096) :
    checkRoot i = true :=
  checkBlock_sound (start := 3092) (count := 4) rfl i hl hh
private theorem checked3088_3096 (i : Nat) (hl : 3088 ≤ i) (hh : i < 3096) :
    checkRoot i = true :=
  replay_split checked3088_3092 checked3092_3096 i hl hh
private theorem checked3096_3100 (i : Nat) (hl : 3096 ≤ i) (hh : i < 3100) :
    checkRoot i = true :=
  checkBlock_sound (start := 3096) (count := 4) rfl i hl hh
private theorem checked3100_3104 (i : Nat) (hl : 3100 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  checkBlock_sound (start := 3100) (count := 4) rfl i hl hh
private theorem checked3096_3104 (i : Nat) (hl : 3096 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  replay_split checked3096_3100 checked3100_3104 i hl hh
private theorem checked3088_3104 (i : Nat) (hl : 3088 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  replay_split checked3088_3096 checked3096_3104 i hl hh
private theorem checked3072_3104 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  replay_split checked3072_3088 checked3088_3104 i hl hh
private theorem checked3104_3108 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3108) :
    checkRoot i = true :=
  checkBlock_sound (start := 3104) (count := 4) rfl i hl hh
private theorem checked3108_3112 (i : Nat) (hl : 3108 ≤ i) (hh : i < 3112) :
    checkRoot i = true :=
  checkBlock_sound (start := 3108) (count := 4) rfl i hl hh
private theorem checked3104_3112 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3112) :
    checkRoot i = true :=
  replay_split checked3104_3108 checked3108_3112 i hl hh
private theorem checked3112_3116 (i : Nat) (hl : 3112 ≤ i) (hh : i < 3116) :
    checkRoot i = true :=
  checkBlock_sound (start := 3112) (count := 4) rfl i hl hh
private theorem checked3116_3120 (i : Nat) (hl : 3116 ≤ i) (hh : i < 3120) :
    checkRoot i = true :=
  checkBlock_sound (start := 3116) (count := 4) rfl i hl hh
private theorem checked3112_3120 (i : Nat) (hl : 3112 ≤ i) (hh : i < 3120) :
    checkRoot i = true :=
  replay_split checked3112_3116 checked3116_3120 i hl hh
private theorem checked3104_3120 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3120) :
    checkRoot i = true :=
  replay_split checked3104_3112 checked3112_3120 i hl hh
private theorem checked3120_3124 (i : Nat) (hl : 3120 ≤ i) (hh : i < 3124) :
    checkRoot i = true :=
  checkBlock_sound (start := 3120) (count := 4) rfl i hl hh
private theorem checked3124_3128 (i : Nat) (hl : 3124 ≤ i) (hh : i < 3128) :
    checkRoot i = true :=
  checkBlock_sound (start := 3124) (count := 4) rfl i hl hh
private theorem checked3120_3128 (i : Nat) (hl : 3120 ≤ i) (hh : i < 3128) :
    checkRoot i = true :=
  replay_split checked3120_3124 checked3124_3128 i hl hh
private theorem checked3128_3132 (i : Nat) (hl : 3128 ≤ i) (hh : i < 3132) :
    checkRoot i = true :=
  checkBlock_sound (start := 3128) (count := 4) rfl i hl hh
private theorem checked3132_3136 (i : Nat) (hl : 3132 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  checkBlock_sound (start := 3132) (count := 4) rfl i hl hh
private theorem checked3128_3136 (i : Nat) (hl : 3128 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3128_3132 checked3132_3136 i hl hh
private theorem checked3120_3136 (i : Nat) (hl : 3120 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3120_3128 checked3128_3136 i hl hh
private theorem checked3104_3136 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3104_3120 checked3120_3136 i hl hh
private theorem checked3072_3136 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3072_3104 checked3104_3136 i hl hh
private theorem checked3136_3140 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3140) :
    checkRoot i = true :=
  checkBlock_sound (start := 3136) (count := 4) rfl i hl hh
private theorem checked3140_3144 (i : Nat) (hl : 3140 ≤ i) (hh : i < 3144) :
    checkRoot i = true :=
  checkBlock_sound (start := 3140) (count := 4) rfl i hl hh
private theorem checked3136_3144 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3144) :
    checkRoot i = true :=
  replay_split checked3136_3140 checked3140_3144 i hl hh
private theorem checked3144_3148 (i : Nat) (hl : 3144 ≤ i) (hh : i < 3148) :
    checkRoot i = true :=
  checkBlock_sound (start := 3144) (count := 4) rfl i hl hh
private theorem checked3148_3152 (i : Nat) (hl : 3148 ≤ i) (hh : i < 3152) :
    checkRoot i = true :=
  checkBlock_sound (start := 3148) (count := 4) rfl i hl hh
private theorem checked3144_3152 (i : Nat) (hl : 3144 ≤ i) (hh : i < 3152) :
    checkRoot i = true :=
  replay_split checked3144_3148 checked3148_3152 i hl hh
private theorem checked3136_3152 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3152) :
    checkRoot i = true :=
  replay_split checked3136_3144 checked3144_3152 i hl hh
private theorem checked3152_3156 (i : Nat) (hl : 3152 ≤ i) (hh : i < 3156) :
    checkRoot i = true :=
  checkBlock_sound (start := 3152) (count := 4) rfl i hl hh
private theorem checked3156_3160 (i : Nat) (hl : 3156 ≤ i) (hh : i < 3160) :
    checkRoot i = true :=
  checkBlock_sound (start := 3156) (count := 4) rfl i hl hh
private theorem checked3152_3160 (i : Nat) (hl : 3152 ≤ i) (hh : i < 3160) :
    checkRoot i = true :=
  replay_split checked3152_3156 checked3156_3160 i hl hh
private theorem checked3160_3164 (i : Nat) (hl : 3160 ≤ i) (hh : i < 3164) :
    checkRoot i = true :=
  checkBlock_sound (start := 3160) (count := 4) rfl i hl hh
private theorem checked3164_3168 (i : Nat) (hl : 3164 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  checkBlock_sound (start := 3164) (count := 4) rfl i hl hh
private theorem checked3160_3168 (i : Nat) (hl : 3160 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  replay_split checked3160_3164 checked3164_3168 i hl hh
private theorem checked3152_3168 (i : Nat) (hl : 3152 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  replay_split checked3152_3160 checked3160_3168 i hl hh
private theorem checked3136_3168 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  replay_split checked3136_3152 checked3152_3168 i hl hh
private theorem checked3168_3172 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3172) :
    checkRoot i = true :=
  checkBlock_sound (start := 3168) (count := 4) rfl i hl hh
private theorem checked3172_3176 (i : Nat) (hl : 3172 ≤ i) (hh : i < 3176) :
    checkRoot i = true :=
  checkBlock_sound (start := 3172) (count := 4) rfl i hl hh
private theorem checked3168_3176 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3176) :
    checkRoot i = true :=
  replay_split checked3168_3172 checked3172_3176 i hl hh
private theorem checked3176_3180 (i : Nat) (hl : 3176 ≤ i) (hh : i < 3180) :
    checkRoot i = true :=
  checkBlock_sound (start := 3176) (count := 4) rfl i hl hh
private theorem checked3180_3184 (i : Nat) (hl : 3180 ≤ i) (hh : i < 3184) :
    checkRoot i = true :=
  checkBlock_sound (start := 3180) (count := 4) rfl i hl hh
private theorem checked3176_3184 (i : Nat) (hl : 3176 ≤ i) (hh : i < 3184) :
    checkRoot i = true :=
  replay_split checked3176_3180 checked3180_3184 i hl hh
private theorem checked3168_3184 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3184) :
    checkRoot i = true :=
  replay_split checked3168_3176 checked3176_3184 i hl hh
private theorem checked3184_3188 (i : Nat) (hl : 3184 ≤ i) (hh : i < 3188) :
    checkRoot i = true :=
  checkBlock_sound (start := 3184) (count := 4) rfl i hl hh
private theorem checked3188_3192 (i : Nat) (hl : 3188 ≤ i) (hh : i < 3192) :
    checkRoot i = true :=
  checkBlock_sound (start := 3188) (count := 4) rfl i hl hh
private theorem checked3184_3192 (i : Nat) (hl : 3184 ≤ i) (hh : i < 3192) :
    checkRoot i = true :=
  replay_split checked3184_3188 checked3188_3192 i hl hh
private theorem checked3192_3196 (i : Nat) (hl : 3192 ≤ i) (hh : i < 3196) :
    checkRoot i = true :=
  checkBlock_sound (start := 3192) (count := 4) rfl i hl hh
private theorem checked3196_3200 (i : Nat) (hl : 3196 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  checkBlock_sound (start := 3196) (count := 4) rfl i hl hh
private theorem checked3192_3200 (i : Nat) (hl : 3192 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3192_3196 checked3196_3200 i hl hh
private theorem checked3184_3200 (i : Nat) (hl : 3184 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3184_3192 checked3192_3200 i hl hh
private theorem checked3168_3200 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3168_3184 checked3184_3200 i hl hh
private theorem checked3136_3200 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3136_3168 checked3168_3200 i hl hh
private theorem checked3072_3200 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3072_3136 checked3136_3200 i hl hh

theorem covered (i : Nat) (hl : 3072 ≤ i)
    (hh : i < 3200) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3072_3200 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3072
