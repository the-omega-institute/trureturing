/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3072
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3072.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3072

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4237), (1, leaf 4238)],
  branch [(0, leaf 4236), (1, leaf 2968)],
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4239), (1, leaf 2960)],
  branch [(0, leaf 4246), (1, leaf 4247)],
  branch [(0, leaf 4242), (1, leaf 4243)],
  branch [(0, leaf 4244), (1, leaf 4245)],
  branch [(0, leaf 4234), (1, leaf 4235)],
  branch [(0, leaf 4236), (1, leaf 2968)],
  branch [(0, leaf 4232), (1, leaf 4233)],
  branch [(0, leaf 4248), (128, leaf 4249), (129, leaf 4250)],
  branch [(0, leaf 4251), (1, leaf 4252), (3, leaf 4253), (7, leaf 4254), (15, leaf 4255)],
  branch [(0, leaf 4251), (1, leaf 4256), (3, leaf 4253), (7, leaf 4257), (15, leaf 4255)],
  branch [(0, leaf 4258), (1, leaf 4259), (3, leaf 4260), (7, leaf 4261), (15, leaf 4262)],
  branch [(0, leaf 4263), (1, leaf 4264)],
  branch [(0, leaf 4265), (1, leaf 4266)],
  branch [(0, leaf 4267), (1, leaf 4268)],
  branch [(0, leaf 4269), (1, leaf 4270), (3, leaf 4271), (7, leaf 4272), (15, leaf 4273)],
  branch [(0, leaf 4274), (1, leaf 4275)],
  branch [(0, leaf 4276), (1, leaf 4277), (3, leaf 4278), (7, leaf 4279), (15, leaf 4273)],
  branch [(0, leaf 4274), (1, leaf 4275)],
  branch [(0, leaf 4280), (1, leaf 4281)],
  branch [(0, leaf 4282), (1, leaf 4283)],
  branch [(0, leaf 4267), (1, leaf 4268)],
  branch [(0, leaf 4284), (1, leaf 4285)],
  branch [(0, leaf 4286), (1, leaf 4287), (3, leaf 4288), (7, leaf 4289), (15, leaf 4290)],
  branch [(0, leaf 4291), (1, leaf 4292), (3, leaf 4293), (7, leaf 4294), (15, leaf 4295)],
  branch [(0, leaf 4296), (1, leaf 4297), (3, leaf 4298), (7, leaf 4299), (15, leaf 4300)],
  branch [(0, leaf 4301), (1, leaf 4302)],
  branch [(0, leaf 4303), (1, leaf 4304)],
  branch [(0, leaf 4301), (1, leaf 4305), (3, leaf 4306), (7, leaf 4307), (15, leaf 4290)],
  branch [(0, leaf 4308), (1, leaf 4309)],
  branch [(0, leaf 4284), (1, leaf 4285)],
  branch [(0, leaf 4310), (1, leaf 4311), (3, leaf 4312), (7, leaf 4313), (15, leaf 4314)],
  branch [(0, leaf 4315), (1, leaf 4316)],
  branch [(0, leaf 4317), (1, leaf 4302)],
  branch [(0, leaf 4318), (1, leaf 4319), (3, leaf 4320), (7, leaf 4321), (15, leaf 4314)],
  branch [(0, leaf 4315), (1, leaf 4316)],
  branch [(0, leaf 4322), (1, leaf 4304)],
  branch [(0, leaf 4301), (1, leaf 4302)],
  branch [(0, leaf 4323), (1, leaf 4324)],
  branch [(0, leaf 4284), (1, leaf 4285)],
  branch [(0, leaf 4325), (1, leaf 4326)],
  branch [(0, leaf 4327), (1, leaf 4328)],
  branch [(0, leaf 4329), (1, leaf 4330)],
  branch [(0, leaf 4331), (1, leaf 4332)],
  branch [(0, leaf 4333), (1, leaf 4334)],
  branch [(0, leaf 4325), (1, leaf 4326)],
  branch [(0, leaf 4329), (1, leaf 4330)],
  branch [(0, leaf 4331), (1, leaf 4332)],
  branch [(0, leaf 4333), (1, leaf 4334)],
  branch [(0, leaf 4325), (1, leaf 4326)],
  branch [(0, leaf 4333), (1, leaf 4334)],
  branch [(0, leaf 4335), (1, leaf 4336)],
  branch [(0, leaf 4333), (1, leaf 4334)],
  branch [(0, leaf 4337), (1, leaf 4338)],
  branch [(0, leaf 4339), (1, leaf 4328)],
  branch [(0, leaf 4327), (1, leaf 4328)],
  branch [(0, leaf 4329), (1, leaf 4330)],
  branch [(0, leaf 4331), (1, leaf 4332)],
  branch [(0, leaf 4333), (1, leaf 4334)],
  branch [(0, leaf 4325), (1, leaf 4326)],
  branch [(0, leaf 4340), (128, leaf 4341)],
  branch [(0, leaf 4213), (1, leaf 4214)],
  branch [(0, leaf 4342), (1, leaf 4343)],
  branch [(0, leaf 4217), (1, leaf 4344), (3, leaf 4345), (7, leaf 4313), (15, leaf 2651)],
  branch [(0, leaf 4346), (1, leaf 2942)],
  branch [(0, leaf 4171), (1, leaf 4172)],
  branch [(0, leaf 4347), (1, leaf 4348), (3, leaf 4349), (7, leaf 4350), (15, leaf 2651)],
  branch [(0, leaf 4346), (1, leaf 2942)],
  branch [(0, leaf 4171), (1, leaf 4172)],
  branch [(0, leaf 4171), (1, leaf 4172)],
  branch [(0, leaf 4222), (1, leaf 4223)],
  branch [(0, leaf 4213), (1, leaf 4214)],
  branch [(0, leaf 4342), (1, leaf 4343)],
  branch [(0, leaf 2961), (1, leaf 4351)],
  branch [(0, leaf 2963), (1, leaf 4351)],
  branch [(0, leaf 2965), (1, leaf 4235)],
  branch [(0, leaf 2967), (1, leaf 2968)],
  branch [(0, leaf 2967), (1, leaf 2968)],
  branch [(0, leaf 4352), (1, leaf 4351)],
  branch [(0, leaf 2961), (1, leaf 4351)],
  branch [(0, leaf 2963), (1, leaf 4351)],
  branch [(0, leaf 4265), (1, leaf 4266)],
  branch [(0, leaf 4308), (1, leaf 4309)],
  branch [(0, leaf 4353), (1, leaf 4351)],
  branch [(0, leaf 4354), (1, leaf 4355)],
  branch [(0, leaf 4339), (1, leaf 4351)],
  branch [(0, leaf 4353), (1, leaf 4351)],
  branch [(0, leaf 4327), (1, leaf 4328)],
  branch [(0, leaf 4339), (1, leaf 4328)],
  branch [(0, leaf 4327), (1, leaf 4328)],
  branch [(0, leaf 4325), (1, leaf 4326)],
  branch [(0, leaf 4213), (1, leaf 4214)],
  branch [(0, leaf 4117), (1, leaf 4356)],
  branch [(0, leaf 4357), (1, leaf 4358)],
  branch [(0, leaf 4359), (1, leaf 4360)],
  branch [(0, leaf 4117), (1, leaf 4356)],
  branch [(0, leaf 4361), (1, leaf 4362)],
  branch [(0, leaf 4363), (1, leaf 4356)],
  branch [(0, leaf 4364), (1, leaf 4365)],
  branch [(0, leaf 4117), (1, leaf 4356)],
  branch [(0, leaf 4366), (1, leaf 4358)],
  branch [(0, leaf 4359), (1, leaf 4360)],
  branch [(0, leaf 4367), (1, leaf 4362)],
  branch [(0, leaf 4117), (1, leaf 4356)],
  branch [(0, leaf 4368), (128, leaf 4369)],
  branch [(0, leaf 4370), (1, leaf 4371)],
  branch [(0, leaf 4372), (1, leaf 4371)],
  branch [(0, leaf 4373), (1, leaf 4374)],
  branch [(0, leaf 4375), (1, leaf 4376)],
  branch [(0, leaf 4372), (1, leaf 4371)],
  branch [(0, leaf 4373), (1, leaf 4374)],
  branch [(0, leaf 4377), (1, leaf 4378)],
  branch [(0, leaf 4375), (1, leaf 4376)],
  branch [(0, leaf 4373), (1, leaf 4374)],
  branch [(0, leaf 4377), (1, leaf 4378)],
  branch [(0, leaf 4375), (1, leaf 4376)],
  branch [(0, leaf 4377), (1, leaf 4378)],
  branch [(0, leaf 4375), (1, leaf 4376)],
  branch [(0, leaf 4379), (1, leaf 4380)],
  branch [(0, leaf 4375), (1, leaf 4376)],
  branch [(0, leaf 4381), (1, leaf 4371)],
  branch [(0, leaf 4370), (1, leaf 4371)],
  branch [(0, leaf 4372), (1, leaf 4371)],
  branch [(0, leaf 4373), (1, leaf 4374)],
  branch [(0, leaf 4377), (1, leaf 4378)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3072 ≤ i)
    (hh : i < 3200) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3072_3200 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3072
