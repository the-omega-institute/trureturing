/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3200
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3200.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3200

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3886), (1, leaf 3887)],
  branch [(0, leaf 3893), (128, leaf 3894)],
  branch [(0, leaf 3895), (1, leaf 3896)],
  branch [(0, leaf 3897), (1, leaf 3882)],
  branch [(0, leaf 3898), (1, leaf 3882)],
  branch [(0, leaf 3895), (1, leaf 3896)],
  branch [(0, leaf 3899), (1, leaf 3900)],
  branch [(0, leaf 3901), (1, leaf 3902)],
  branch [(0, leaf 3903), (1, leaf 3882)],
  branch [(0, leaf 3898), (1, leaf 3882)],
  branch [(0, leaf 3895), (1, leaf 3896)],
  branch [(0, leaf 3904), (128, leaf 3905)],
  branch [(0, leaf 3906), (1, leaf 3882)],
  branch [(0, leaf 3872), (1, leaf 3882)],
  branch [(0, leaf 3907), (1, leaf 3908)],
  branch [(0, leaf 3868), (1, leaf 3909)],
  branch [(0, leaf 3878), (1, leaf 3882)],
  branch [(0, leaf 3906), (1, leaf 3882)],
  branch [(0, leaf 3868), (1, leaf 3909)],
  branch [(0, leaf 3910), (128, leaf 3911)],
  branch [(0, leaf 3878), (1, leaf 3871)],
  branch [(0, leaf 3892), (1, leaf 3882)],
  branch [(0, leaf 3881), (1, leaf 3882)],
  branch [(0, leaf 3912), (1, leaf 3913)],
  branch [(0, leaf 3914), (1, leaf 3915), (3, leaf 3916), (7, leaf 3917), (15, leaf 3918)],
  branch [(0, leaf 3919), (1, leaf 3920), (3, leaf 3921), (7, leaf 3922), (15, leaf 3918)],
  branch [(0, leaf 3923), (1, leaf 3924)],
  branch [(0, leaf 3925), (1, leaf 3926)],
  branch [(0, leaf 3927), (1, leaf 3928)],
  branch [(0, leaf 3929), (1, leaf 3930)],
  branch [(0, leaf 3931), (1, leaf 3932)],
  branch [(0, leaf 3933), (1, leaf 3932)],
  branch [(0, leaf 3934), (1, leaf 3935)],
  branch [(0, leaf 3936), (1, leaf 3937)],
  branch [(0, leaf 3938), (1, leaf 3939)],
  branch [(0, leaf 3934), (1, leaf 3935)],
  branch [(0, leaf 3938), (1, leaf 3939)],
  branch [(0, leaf 3940), (1, leaf 3941)],
  branch [(0, leaf 3942), (1, leaf 3932)],
  branch [(0, leaf 3933), (1, leaf 3932)],
  branch [(0, leaf 3943), (1, leaf 3944)],
  branch [(0, leaf 3945), (1, leaf 3946)],
  branch [(0, leaf 3947), (1, leaf 3948)],
  branch [(0, leaf 3949), (1, leaf 3944)],
  branch [(0, leaf 3943), (1, leaf 3944)],
  branch [(0, leaf 3950), (1, leaf 3951)],
  branch [(0, leaf 3952), (1, leaf 3951)],
  branch [(0, leaf 3953), (1, leaf 3951)],
  branch [(0, leaf 3954), (1, leaf 3955)],
  branch [(0, leaf 3956), (1, leaf 3957)],
  branch [(0, leaf 3958), (1, leaf 3959)],
  branch [(0, leaf 3960), (1, leaf 3961)],
  branch [(0, leaf 3960), (1, leaf 3962), (3, leaf 3963), (7, leaf 3964)],
  branch [(0, leaf 3958), (1, leaf 3959)],
  branch [(0, leaf 3954), (1, leaf 3955)],
  branch [(0, leaf 3958), (1, leaf 3965)],
  branch [(0, leaf 3966), (1, leaf 3967)],
  branch [(0, leaf 3956), (1, leaf 3957)],
  branch [(0, leaf 3958), (1, leaf 3959)],
  branch [(0, leaf 3960), (1, leaf 3961)],
  branch [(0, leaf 3956), (1, leaf 3957)],
  branch [(0, leaf 3958), (1, leaf 3959)],
  branch [(0, leaf 3960), (1, leaf 3961)],
  branch [(0, leaf 3958), (1, leaf 3959)],
  branch [(0, leaf 3968), (1, leaf 3969)],
  branch [(0, leaf 3956), (1, leaf 3957)],
  branch [(0, leaf 3966), (1, leaf 3967)],
  branch [(0, leaf 3956), (1, leaf 3957)],
  branch [(0, leaf 3958), (1, leaf 3959)],
  branch [(0, leaf 3960), (1, leaf 3961)],
  branch [(0, leaf 3970), (1, leaf 3971)],
  branch [(0, leaf 3968), (1, leaf 3969)],
  branch [(0, leaf 3956), (1, leaf 3957)],
  branch [(0, leaf 3972), (128, leaf 3973), (129, leaf 3974), (131, leaf 3975)],
  branch [(0, leaf 3976), (1, leaf 3977)],
  branch [(0, leaf 3978), (1, leaf 3979)],
  branch [(0, leaf 3980), (1, leaf 3981)],
  branch [(0, leaf 3982), (1, leaf 3977)],
  branch [(0, leaf 3983), (1, leaf 3984)],
  branch [(0, leaf 3985), (1, leaf 3986)],
  branch [(0, leaf 3976), (1, leaf 3977)],
  branch [(0, leaf 3983), (1, leaf 3984)],
  branch [(0, leaf 3985), (1, leaf 3986)],
  branch [(0, leaf 3978), (1, leaf 3979)],
  branch [(0, leaf 3985), (1, leaf 3986)],
  branch [(0, leaf 3980), (1, leaf 3981)],
  branch [(0, leaf 3987), (1, leaf 3977)],
  branch [(0, leaf 3982), (1, leaf 3977)],
  branch [(0, leaf 3983), (1, leaf 3984)],
  branch [(0, leaf 3985), (1, leaf 3986)],
  branch [(0, leaf 3988), (128, leaf 3989), (129, leaf 3977)],
  branch [(0, leaf 3990), (1, leaf 3991)],
  branch [(0, leaf 3992), (1, leaf 3993)],
  branch [(0, leaf 3990), (1, leaf 3991)],
  branch [(0, leaf 3994), (1, leaf 3995), (3, leaf 3996), (7, leaf 3997), (15, leaf 3998)],
  branch [(0, leaf 3999), (1, leaf 4000)],
  branch [(0, leaf 4001), (1, leaf 4002)],
  branch [(0, leaf 4003), (1, leaf 4004), (3, leaf 4005), (7, leaf 4006), (15, leaf 3998)],
  branch [(0, leaf 3999), (1, leaf 4000)],
  branch [(0, leaf 4007), (1, leaf 4008), (3, leaf 4009), (7, leaf 4010), (15, leaf 4011)],
  branch [(0, leaf 4012), (1, leaf 4002)],
  branch [(0, leaf 4013), (1, leaf 4014)],
  branch [(0, leaf 3990), (1, leaf 3991)],
  branch [(0, leaf 4001), (1, leaf 4002)],
  branch [(0, leaf 4015), (1, leaf 4016)],
  branch [(0, leaf 4017), (1, leaf 4018)],
  branch [(0, leaf 4019), (1, leaf 4018)],
  branch [(0, leaf 4020), (1, leaf 4021)],
  branch [(0, leaf 4020), (1, leaf 4021)],
  branch [(0, leaf 4022), (1, leaf 4023)],
  branch [(0, leaf 4015), (1, leaf 4016)],
  branch [(0, leaf 4020), (1, leaf 4021)],
  branch [(0, leaf 4015), (1, leaf 4016)],
  branch [(0, leaf 4024), (1, leaf 4025)],
  branch [(0, leaf 3987), (1, leaf 4018)],
  branch [(0, leaf 4017), (1, leaf 4018)],
  branch [(0, leaf 4019), (1, leaf 4018)],
  branch [(0, leaf 4020), (1, leaf 4021)],
  branch [(0, leaf 4026), (128, leaf 4027)],
  branch [(0, leaf 4028), (1, leaf 4029), (3, leaf 4030), (7, leaf 4031), (15, leaf 4032)],
  branch [(0, leaf 4033), (1, leaf 4034)],
  branch [(0, leaf 4035), (1, leaf 4036), (3, leaf 4037), (7, leaf 4038), (15, leaf 4039)],
  branch [(0, leaf 4040), (1, leaf 4041)],
  branch [(0, leaf 4042), (1, leaf 3977)],
  branch [(0, leaf 4043), (1, leaf 3977)],
  branch [(0, leaf 4044), (1, leaf 4045)],
  branch [(0, leaf 4046), (1, leaf 4047)],
  branch [(0, leaf 3987), (1, leaf 3977)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3200) (leaf 0))

private theorem checked3200_3204 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3204) :
    checkRoot i = true :=
  checkBlock_sound (start := 3200) (count := 4) rfl i hl hh
private theorem checked3204_3208 (i : Nat) (hl : 3204 ≤ i) (hh : i < 3208) :
    checkRoot i = true :=
  checkBlock_sound (start := 3204) (count := 4) rfl i hl hh
private theorem checked3200_3208 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3208) :
    checkRoot i = true :=
  replay_split checked3200_3204 checked3204_3208 i hl hh
private theorem checked3208_3212 (i : Nat) (hl : 3208 ≤ i) (hh : i < 3212) :
    checkRoot i = true :=
  checkBlock_sound (start := 3208) (count := 4) rfl i hl hh
private theorem checked3212_3216 (i : Nat) (hl : 3212 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  checkBlock_sound (start := 3212) (count := 4) rfl i hl hh
private theorem checked3208_3216 (i : Nat) (hl : 3208 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  replay_split checked3208_3212 checked3212_3216 i hl hh
private theorem checked3200_3216 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  replay_split checked3200_3208 checked3208_3216 i hl hh
private theorem checked3216_3220 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3220) :
    checkRoot i = true :=
  checkBlock_sound (start := 3216) (count := 4) rfl i hl hh
private theorem checked3220_3224 (i : Nat) (hl : 3220 ≤ i) (hh : i < 3224) :
    checkRoot i = true :=
  checkBlock_sound (start := 3220) (count := 4) rfl i hl hh
private theorem checked3216_3224 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3224) :
    checkRoot i = true :=
  replay_split checked3216_3220 checked3220_3224 i hl hh
private theorem checked3224_3228 (i : Nat) (hl : 3224 ≤ i) (hh : i < 3228) :
    checkRoot i = true :=
  checkBlock_sound (start := 3224) (count := 4) rfl i hl hh
private theorem checked3228_3232 (i : Nat) (hl : 3228 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  checkBlock_sound (start := 3228) (count := 4) rfl i hl hh
private theorem checked3224_3232 (i : Nat) (hl : 3224 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3224_3228 checked3228_3232 i hl hh
private theorem checked3216_3232 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3216_3224 checked3224_3232 i hl hh
private theorem checked3200_3232 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3200_3216 checked3216_3232 i hl hh
private theorem checked3232_3236 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3236) :
    checkRoot i = true :=
  checkBlock_sound (start := 3232) (count := 4) rfl i hl hh
private theorem checked3236_3240 (i : Nat) (hl : 3236 ≤ i) (hh : i < 3240) :
    checkRoot i = true :=
  checkBlock_sound (start := 3236) (count := 4) rfl i hl hh
private theorem checked3232_3240 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3240) :
    checkRoot i = true :=
  replay_split checked3232_3236 checked3236_3240 i hl hh
private theorem checked3240_3244 (i : Nat) (hl : 3240 ≤ i) (hh : i < 3244) :
    checkRoot i = true :=
  checkBlock_sound (start := 3240) (count := 4) rfl i hl hh
private theorem checked3244_3248 (i : Nat) (hl : 3244 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  checkBlock_sound (start := 3244) (count := 4) rfl i hl hh
private theorem checked3240_3248 (i : Nat) (hl : 3240 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  replay_split checked3240_3244 checked3244_3248 i hl hh
private theorem checked3232_3248 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  replay_split checked3232_3240 checked3240_3248 i hl hh
private theorem checked3248_3252 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3252) :
    checkRoot i = true :=
  checkBlock_sound (start := 3248) (count := 4) rfl i hl hh
private theorem checked3252_3256 (i : Nat) (hl : 3252 ≤ i) (hh : i < 3256) :
    checkRoot i = true :=
  checkBlock_sound (start := 3252) (count := 4) rfl i hl hh
private theorem checked3248_3256 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3256) :
    checkRoot i = true :=
  replay_split checked3248_3252 checked3252_3256 i hl hh
private theorem checked3256_3260 (i : Nat) (hl : 3256 ≤ i) (hh : i < 3260) :
    checkRoot i = true :=
  checkBlock_sound (start := 3256) (count := 4) rfl i hl hh
private theorem checked3260_3264 (i : Nat) (hl : 3260 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  checkBlock_sound (start := 3260) (count := 4) rfl i hl hh
private theorem checked3256_3264 (i : Nat) (hl : 3256 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3256_3260 checked3260_3264 i hl hh
private theorem checked3248_3264 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3248_3256 checked3256_3264 i hl hh
private theorem checked3232_3264 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3232_3248 checked3248_3264 i hl hh
private theorem checked3200_3264 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3200_3232 checked3232_3264 i hl hh
private theorem checked3264_3268 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3268) :
    checkRoot i = true :=
  checkBlock_sound (start := 3264) (count := 4) rfl i hl hh
private theorem checked3268_3272 (i : Nat) (hl : 3268 ≤ i) (hh : i < 3272) :
    checkRoot i = true :=
  checkBlock_sound (start := 3268) (count := 4) rfl i hl hh
private theorem checked3264_3272 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3272) :
    checkRoot i = true :=
  replay_split checked3264_3268 checked3268_3272 i hl hh
private theorem checked3272_3276 (i : Nat) (hl : 3272 ≤ i) (hh : i < 3276) :
    checkRoot i = true :=
  checkBlock_sound (start := 3272) (count := 4) rfl i hl hh
private theorem checked3276_3280 (i : Nat) (hl : 3276 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  checkBlock_sound (start := 3276) (count := 4) rfl i hl hh
private theorem checked3272_3280 (i : Nat) (hl : 3272 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  replay_split checked3272_3276 checked3276_3280 i hl hh
private theorem checked3264_3280 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  replay_split checked3264_3272 checked3272_3280 i hl hh
private theorem checked3280_3284 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3284) :
    checkRoot i = true :=
  checkBlock_sound (start := 3280) (count := 4) rfl i hl hh
private theorem checked3284_3288 (i : Nat) (hl : 3284 ≤ i) (hh : i < 3288) :
    checkRoot i = true :=
  checkBlock_sound (start := 3284) (count := 4) rfl i hl hh
private theorem checked3280_3288 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3288) :
    checkRoot i = true :=
  replay_split checked3280_3284 checked3284_3288 i hl hh
private theorem checked3288_3292 (i : Nat) (hl : 3288 ≤ i) (hh : i < 3292) :
    checkRoot i = true :=
  checkBlock_sound (start := 3288) (count := 4) rfl i hl hh
private theorem checked3292_3296 (i : Nat) (hl : 3292 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  checkBlock_sound (start := 3292) (count := 4) rfl i hl hh
private theorem checked3288_3296 (i : Nat) (hl : 3288 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3288_3292 checked3292_3296 i hl hh
private theorem checked3280_3296 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3280_3288 checked3288_3296 i hl hh
private theorem checked3264_3296 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3264_3280 checked3280_3296 i hl hh
private theorem checked3296_3300 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3300) :
    checkRoot i = true :=
  checkBlock_sound (start := 3296) (count := 4) rfl i hl hh
private theorem checked3300_3304 (i : Nat) (hl : 3300 ≤ i) (hh : i < 3304) :
    checkRoot i = true :=
  checkBlock_sound (start := 3300) (count := 4) rfl i hl hh
private theorem checked3296_3304 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3304) :
    checkRoot i = true :=
  replay_split checked3296_3300 checked3300_3304 i hl hh
private theorem checked3304_3308 (i : Nat) (hl : 3304 ≤ i) (hh : i < 3308) :
    checkRoot i = true :=
  checkBlock_sound (start := 3304) (count := 4) rfl i hl hh
private theorem checked3308_3312 (i : Nat) (hl : 3308 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  checkBlock_sound (start := 3308) (count := 4) rfl i hl hh
private theorem checked3304_3312 (i : Nat) (hl : 3304 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  replay_split checked3304_3308 checked3308_3312 i hl hh
private theorem checked3296_3312 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  replay_split checked3296_3304 checked3304_3312 i hl hh
private theorem checked3312_3316 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3316) :
    checkRoot i = true :=
  checkBlock_sound (start := 3312) (count := 4) rfl i hl hh
private theorem checked3316_3320 (i : Nat) (hl : 3316 ≤ i) (hh : i < 3320) :
    checkRoot i = true :=
  checkBlock_sound (start := 3316) (count := 4) rfl i hl hh
private theorem checked3312_3320 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3320) :
    checkRoot i = true :=
  replay_split checked3312_3316 checked3316_3320 i hl hh
private theorem checked3320_3324 (i : Nat) (hl : 3320 ≤ i) (hh : i < 3324) :
    checkRoot i = true :=
  checkBlock_sound (start := 3320) (count := 4) rfl i hl hh
private theorem checked3324_3328 (i : Nat) (hl : 3324 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  checkBlock_sound (start := 3324) (count := 4) rfl i hl hh
private theorem checked3320_3328 (i : Nat) (hl : 3320 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3320_3324 checked3324_3328 i hl hh
private theorem checked3312_3328 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3312_3320 checked3320_3328 i hl hh
private theorem checked3296_3328 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3296_3312 checked3312_3328 i hl hh
private theorem checked3264_3328 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3264_3296 checked3296_3328 i hl hh
private theorem checked3200_3328 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3200_3264 checked3264_3328 i hl hh

theorem covered (i : Nat) (hl : 3200 ≤ i)
    (hh : i < 3328) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3200_3328 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3200
