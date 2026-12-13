/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4096
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4096.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4096

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5287), (1, leaf 5288)],
  branch [(0, leaf 5289), (1, leaf 5290)],
  branch [(0, leaf 5291), (1, leaf 5292)],
  branch [(0, leaf 5281), (1, leaf 5282)],
  branch [(0, leaf 5293), (1, leaf 5286)],
  branch [(0, leaf 5285), (1, leaf 5286)],
  branch [(0, leaf 5287), (1, leaf 5288)],
  branch [(0, leaf 5289), (1, leaf 5294)],
  branch [(0, leaf 5295), (1, leaf 5288)],
  branch [(0, leaf 5291), (1, leaf 5292)],
  branch [(0, leaf 5296), (1, leaf 5297)],
  branch [(0, leaf 5285), (1, leaf 5286)],
  branch [(0, leaf 5289), (1, leaf 5284)],
  branch [(0, leaf 5291), (1, leaf 5292)],
  branch [(0, leaf 5296), (1, leaf 5297)],
  branch [(0, leaf 5295), (1, leaf 5288)],
  branch [(0, leaf 5291), (1, leaf 5292)],
  branch [(0, leaf 5296), (1, leaf 5297)],
  branch [(0, leaf 5296), (1, leaf 5298)],
  branch [(0, leaf 5299), (1, leaf 5300)],
  branch [(0, leaf 5301), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5302), (1, leaf 5286)],
  branch [(0, leaf 5303), (1, leaf 5288)],
  branch [(0, leaf 5279), (1, leaf 5280)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5302), (1, leaf 5286)],
  branch [(0, leaf 5303), (1, leaf 5288)],
  branch [(0, leaf 5279), (1, leaf 5280)],
  branch [(0, leaf 5281), (1, leaf 5282)],
  branch [(0, leaf 5293), (1, leaf 5286)],
  branch [(0, leaf 5304), (1, leaf 5288)],
  branch [(0, leaf 5283), (1, leaf 5284)],
  branch [(0, leaf 5285), (1, leaf 5286)],
  branch [(0, leaf 5287), (1, leaf 5288)],
  branch [(0, leaf 5289), (1, leaf 5290)],
  branch [(0, leaf 5295), (1, leaf 5288)],
  branch [(0, leaf 5291), (1, leaf 5292)],
  branch [(0, leaf 5296), (1, leaf 5297)],
  branch [(0, leaf 5305), (1, leaf 5300)],
  branch [(0, leaf 5299), (1, leaf 5300)],
  branch [(0, leaf 5301), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5302), (1, leaf 5286)],
  branch [(0, leaf 5303), (1, leaf 5288)],
  branch [(0, leaf 5279), (1, leaf 5280)],
  branch [(0, leaf 5306), (128, leaf 5307)],
  branch [(0, leaf 5308), (1, leaf 5309)],
  branch [(0, leaf 5310), (1, leaf 5311)],
  branch [(0, leaf 5312), (1, leaf 5313)],
  branch [(0, leaf 5314), (1, leaf 5315)],
  branch [(0, leaf 5316), (1, leaf 5317)],
  branch [(0, leaf 5318), (1, leaf 5319)],
  branch [(0, leaf 5320), (1, leaf 5321)],
  branch [(0, leaf 5322), (1, leaf 5323)],
  branch [(0, leaf 5318), (1, leaf 5319)],
  branch [(0, leaf 5324), (1, leaf 5325)],
  branch [(0, leaf 5322), (1, leaf 5326)],
  branch [(0, leaf 5327), (1, leaf 5328)],
  branch [(0, leaf 5329), (1, leaf 5330)],
  branch [(0, leaf 5322), (1, leaf 5331)],
  branch [(0, leaf 5332), (1, leaf 5333)],
  branch [(0, leaf 5334), (1, leaf 5309)],
  branch [(0, leaf 5335), (1, leaf 5315)],
  branch [(0, leaf 5310), (1, leaf 5311)],
  branch [(0, leaf 5312), (1, leaf 5313)],
  branch [(0, leaf 5314), (1, leaf 5315)],
  branch [(0, leaf 5316), (1, leaf 5317)],
  branch [(0, leaf 5336), (1, leaf 5337)],
  branch [(0, leaf 5318), (1, leaf 5319)],
  branch [(0, leaf 5320), (1, leaf 5321)],
  branch [(0, leaf 5324), (1, leaf 5325)],
  branch [(0, leaf 5322), (1, leaf 5323)],
  branch [(0, leaf 5338), (1, leaf 5333)],
  branch [(0, leaf 5334), (1, leaf 5309)],
  branch [(0, leaf 5335), (1, leaf 5315)],
  branch [(0, leaf 5310), (1, leaf 5311)],
  branch [(0, leaf 5312), (1, leaf 5313)],
  branch [(0, leaf 5339), (128, leaf 5340)],
  branch [(0, leaf 5341), (1, leaf 5342)],
  branch [(0, leaf 5343), (1, leaf 5344)],
  branch [(0, leaf 5345), (1, leaf 5346)],
  branch [(0, leaf 5347), (1, leaf 5348)],
  branch [(0, leaf 5349), (1, leaf 5350)],
  branch [(0, leaf 5341), (1, leaf 5342)],
  branch [(0, leaf 5343), (1, leaf 5344)],
  branch [(0, leaf 5351), (1, leaf 5352)],
  branch [(0, leaf 5353), (1, leaf 5354)],
  branch [(0, leaf 5355), (1, leaf 5356)],
  branch [(0, leaf 5357), (1, leaf 5358)],
  branch [(0, leaf 5359), (1, leaf 5360)],
  branch [(0, leaf 5353), (1, leaf 5354)],
  branch [(0, leaf 5355), (1, leaf 5356)],
  branch [(0, leaf 5359), (1, leaf 5361)],
  branch [(0, leaf 5362), (1, leaf 5363)],
  branch [(0, leaf 5359), (1, leaf 5364)],
  branch [(0, leaf 5365), (1, leaf 5333)],
  branch [(0, leaf 5366), (1, leaf 5346)],
  branch [(0, leaf 5347), (1, leaf 5348)],
  branch [(0, leaf 5349), (1, leaf 5350)],
  branch [(0, leaf 5367), (1, leaf 5368)],
  branch [(0, leaf 5341), (1, leaf 5342)],
  branch [(0, leaf 5343), (1, leaf 5344)],
  branch [(0, leaf 5353), (1, leaf 5354)],
  branch [(0, leaf 5355), (1, leaf 5356)],
  branch [(0, leaf 5359), (1, leaf 5360)],
  branch [(0, leaf 5369), (1, leaf 5333)],
  branch [(0, leaf 5366), (1, leaf 5346)],
  branch [(0, leaf 5347), (1, leaf 5348)],
  branch [(0, leaf 5349), (1, leaf 5350)],
  branch [(0, leaf 5370), (128, leaf 5371)],
  branch [(0, leaf 5372), (1, leaf 5373)],
  branch [(0, leaf 5374), (1, leaf 5373)],
  branch [(0, leaf 5375), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5379), (1, leaf 5380)],
  branch [(0, leaf 5381), (1, leaf 5382)],
  branch [(0, leaf 5372), (1, leaf 5373)],
  branch [(0, leaf 5383), (1, leaf 5378)],
  branch [(0, leaf 5379), (1, leaf 5380)],
  branch [(0, leaf 5381), (1, leaf 5382)],
  branch [(0, leaf 5372), (1, leaf 5373)],
  branch [(0, leaf 5384), (1, leaf 5382)],
  branch [(0, leaf 5385), (1, leaf 5386)],
  branch [(0, leaf 5387), (1, leaf 5382)],
  branch [(0, leaf 5388), (1, leaf 5373)],
  branch [(0, leaf 5372), (1, leaf 5389)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4096) (leaf 0))

private theorem checked4096_4100 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4100) :
    checkRoot i = true :=
  checkBlock_sound (start := 4096) (count := 4) rfl i hl hh
private theorem checked4100_4104 (i : Nat) (hl : 4100 ≤ i) (hh : i < 4104) :
    checkRoot i = true :=
  checkBlock_sound (start := 4100) (count := 4) rfl i hl hh
private theorem checked4096_4104 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4104) :
    checkRoot i = true :=
  replay_split checked4096_4100 checked4100_4104 i hl hh
private theorem checked4104_4108 (i : Nat) (hl : 4104 ≤ i) (hh : i < 4108) :
    checkRoot i = true :=
  checkBlock_sound (start := 4104) (count := 4) rfl i hl hh
private theorem checked4108_4112 (i : Nat) (hl : 4108 ≤ i) (hh : i < 4112) :
    checkRoot i = true :=
  checkBlock_sound (start := 4108) (count := 4) rfl i hl hh
private theorem checked4104_4112 (i : Nat) (hl : 4104 ≤ i) (hh : i < 4112) :
    checkRoot i = true :=
  replay_split checked4104_4108 checked4108_4112 i hl hh
private theorem checked4096_4112 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4112) :
    checkRoot i = true :=
  replay_split checked4096_4104 checked4104_4112 i hl hh
private theorem checked4112_4116 (i : Nat) (hl : 4112 ≤ i) (hh : i < 4116) :
    checkRoot i = true :=
  checkBlock_sound (start := 4112) (count := 4) rfl i hl hh
private theorem checked4116_4120 (i : Nat) (hl : 4116 ≤ i) (hh : i < 4120) :
    checkRoot i = true :=
  checkBlock_sound (start := 4116) (count := 4) rfl i hl hh
private theorem checked4112_4120 (i : Nat) (hl : 4112 ≤ i) (hh : i < 4120) :
    checkRoot i = true :=
  replay_split checked4112_4116 checked4116_4120 i hl hh
private theorem checked4120_4124 (i : Nat) (hl : 4120 ≤ i) (hh : i < 4124) :
    checkRoot i = true :=
  checkBlock_sound (start := 4120) (count := 4) rfl i hl hh
private theorem checked4124_4128 (i : Nat) (hl : 4124 ≤ i) (hh : i < 4128) :
    checkRoot i = true :=
  checkBlock_sound (start := 4124) (count := 4) rfl i hl hh
private theorem checked4120_4128 (i : Nat) (hl : 4120 ≤ i) (hh : i < 4128) :
    checkRoot i = true :=
  replay_split checked4120_4124 checked4124_4128 i hl hh
private theorem checked4112_4128 (i : Nat) (hl : 4112 ≤ i) (hh : i < 4128) :
    checkRoot i = true :=
  replay_split checked4112_4120 checked4120_4128 i hl hh
private theorem checked4096_4128 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4128) :
    checkRoot i = true :=
  replay_split checked4096_4112 checked4112_4128 i hl hh
private theorem checked4128_4132 (i : Nat) (hl : 4128 ≤ i) (hh : i < 4132) :
    checkRoot i = true :=
  checkBlock_sound (start := 4128) (count := 4) rfl i hl hh
private theorem checked4132_4136 (i : Nat) (hl : 4132 ≤ i) (hh : i < 4136) :
    checkRoot i = true :=
  checkBlock_sound (start := 4132) (count := 4) rfl i hl hh
private theorem checked4128_4136 (i : Nat) (hl : 4128 ≤ i) (hh : i < 4136) :
    checkRoot i = true :=
  replay_split checked4128_4132 checked4132_4136 i hl hh
private theorem checked4136_4140 (i : Nat) (hl : 4136 ≤ i) (hh : i < 4140) :
    checkRoot i = true :=
  checkBlock_sound (start := 4136) (count := 4) rfl i hl hh
private theorem checked4140_4144 (i : Nat) (hl : 4140 ≤ i) (hh : i < 4144) :
    checkRoot i = true :=
  checkBlock_sound (start := 4140) (count := 4) rfl i hl hh
private theorem checked4136_4144 (i : Nat) (hl : 4136 ≤ i) (hh : i < 4144) :
    checkRoot i = true :=
  replay_split checked4136_4140 checked4140_4144 i hl hh
private theorem checked4128_4144 (i : Nat) (hl : 4128 ≤ i) (hh : i < 4144) :
    checkRoot i = true :=
  replay_split checked4128_4136 checked4136_4144 i hl hh
private theorem checked4144_4148 (i : Nat) (hl : 4144 ≤ i) (hh : i < 4148) :
    checkRoot i = true :=
  checkBlock_sound (start := 4144) (count := 4) rfl i hl hh
private theorem checked4148_4152 (i : Nat) (hl : 4148 ≤ i) (hh : i < 4152) :
    checkRoot i = true :=
  checkBlock_sound (start := 4148) (count := 4) rfl i hl hh
private theorem checked4144_4152 (i : Nat) (hl : 4144 ≤ i) (hh : i < 4152) :
    checkRoot i = true :=
  replay_split checked4144_4148 checked4148_4152 i hl hh
private theorem checked4152_4156 (i : Nat) (hl : 4152 ≤ i) (hh : i < 4156) :
    checkRoot i = true :=
  checkBlock_sound (start := 4152) (count := 4) rfl i hl hh
private theorem checked4156_4160 (i : Nat) (hl : 4156 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  checkBlock_sound (start := 4156) (count := 4) rfl i hl hh
private theorem checked4152_4160 (i : Nat) (hl : 4152 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  replay_split checked4152_4156 checked4156_4160 i hl hh
private theorem checked4144_4160 (i : Nat) (hl : 4144 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  replay_split checked4144_4152 checked4152_4160 i hl hh
private theorem checked4128_4160 (i : Nat) (hl : 4128 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  replay_split checked4128_4144 checked4144_4160 i hl hh
private theorem checked4096_4160 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  replay_split checked4096_4128 checked4128_4160 i hl hh
private theorem checked4160_4164 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4164) :
    checkRoot i = true :=
  checkBlock_sound (start := 4160) (count := 4) rfl i hl hh
private theorem checked4164_4168 (i : Nat) (hl : 4164 ≤ i) (hh : i < 4168) :
    checkRoot i = true :=
  checkBlock_sound (start := 4164) (count := 4) rfl i hl hh
private theorem checked4160_4168 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4168) :
    checkRoot i = true :=
  replay_split checked4160_4164 checked4164_4168 i hl hh
private theorem checked4168_4172 (i : Nat) (hl : 4168 ≤ i) (hh : i < 4172) :
    checkRoot i = true :=
  checkBlock_sound (start := 4168) (count := 4) rfl i hl hh
private theorem checked4172_4176 (i : Nat) (hl : 4172 ≤ i) (hh : i < 4176) :
    checkRoot i = true :=
  checkBlock_sound (start := 4172) (count := 4) rfl i hl hh
private theorem checked4168_4176 (i : Nat) (hl : 4168 ≤ i) (hh : i < 4176) :
    checkRoot i = true :=
  replay_split checked4168_4172 checked4172_4176 i hl hh
private theorem checked4160_4176 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4176) :
    checkRoot i = true :=
  replay_split checked4160_4168 checked4168_4176 i hl hh
private theorem checked4176_4180 (i : Nat) (hl : 4176 ≤ i) (hh : i < 4180) :
    checkRoot i = true :=
  checkBlock_sound (start := 4176) (count := 4) rfl i hl hh
private theorem checked4180_4184 (i : Nat) (hl : 4180 ≤ i) (hh : i < 4184) :
    checkRoot i = true :=
  checkBlock_sound (start := 4180) (count := 4) rfl i hl hh
private theorem checked4176_4184 (i : Nat) (hl : 4176 ≤ i) (hh : i < 4184) :
    checkRoot i = true :=
  replay_split checked4176_4180 checked4180_4184 i hl hh
private theorem checked4184_4188 (i : Nat) (hl : 4184 ≤ i) (hh : i < 4188) :
    checkRoot i = true :=
  checkBlock_sound (start := 4184) (count := 4) rfl i hl hh
private theorem checked4188_4192 (i : Nat) (hl : 4188 ≤ i) (hh : i < 4192) :
    checkRoot i = true :=
  checkBlock_sound (start := 4188) (count := 4) rfl i hl hh
private theorem checked4184_4192 (i : Nat) (hl : 4184 ≤ i) (hh : i < 4192) :
    checkRoot i = true :=
  replay_split checked4184_4188 checked4188_4192 i hl hh
private theorem checked4176_4192 (i : Nat) (hl : 4176 ≤ i) (hh : i < 4192) :
    checkRoot i = true :=
  replay_split checked4176_4184 checked4184_4192 i hl hh
private theorem checked4160_4192 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4192) :
    checkRoot i = true :=
  replay_split checked4160_4176 checked4176_4192 i hl hh
private theorem checked4192_4196 (i : Nat) (hl : 4192 ≤ i) (hh : i < 4196) :
    checkRoot i = true :=
  checkBlock_sound (start := 4192) (count := 4) rfl i hl hh
private theorem checked4196_4200 (i : Nat) (hl : 4196 ≤ i) (hh : i < 4200) :
    checkRoot i = true :=
  checkBlock_sound (start := 4196) (count := 4) rfl i hl hh
private theorem checked4192_4200 (i : Nat) (hl : 4192 ≤ i) (hh : i < 4200) :
    checkRoot i = true :=
  replay_split checked4192_4196 checked4196_4200 i hl hh
private theorem checked4200_4204 (i : Nat) (hl : 4200 ≤ i) (hh : i < 4204) :
    checkRoot i = true :=
  checkBlock_sound (start := 4200) (count := 4) rfl i hl hh
private theorem checked4204_4208 (i : Nat) (hl : 4204 ≤ i) (hh : i < 4208) :
    checkRoot i = true :=
  checkBlock_sound (start := 4204) (count := 4) rfl i hl hh
private theorem checked4200_4208 (i : Nat) (hl : 4200 ≤ i) (hh : i < 4208) :
    checkRoot i = true :=
  replay_split checked4200_4204 checked4204_4208 i hl hh
private theorem checked4192_4208 (i : Nat) (hl : 4192 ≤ i) (hh : i < 4208) :
    checkRoot i = true :=
  replay_split checked4192_4200 checked4200_4208 i hl hh
private theorem checked4208_4212 (i : Nat) (hl : 4208 ≤ i) (hh : i < 4212) :
    checkRoot i = true :=
  checkBlock_sound (start := 4208) (count := 4) rfl i hl hh
private theorem checked4212_4216 (i : Nat) (hl : 4212 ≤ i) (hh : i < 4216) :
    checkRoot i = true :=
  checkBlock_sound (start := 4212) (count := 4) rfl i hl hh
private theorem checked4208_4216 (i : Nat) (hl : 4208 ≤ i) (hh : i < 4216) :
    checkRoot i = true :=
  replay_split checked4208_4212 checked4212_4216 i hl hh
private theorem checked4216_4220 (i : Nat) (hl : 4216 ≤ i) (hh : i < 4220) :
    checkRoot i = true :=
  checkBlock_sound (start := 4216) (count := 4) rfl i hl hh
private theorem checked4220_4224 (i : Nat) (hl : 4220 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  checkBlock_sound (start := 4220) (count := 4) rfl i hl hh
private theorem checked4216_4224 (i : Nat) (hl : 4216 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4216_4220 checked4220_4224 i hl hh
private theorem checked4208_4224 (i : Nat) (hl : 4208 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4208_4216 checked4216_4224 i hl hh
private theorem checked4192_4224 (i : Nat) (hl : 4192 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4192_4208 checked4208_4224 i hl hh
private theorem checked4160_4224 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4160_4192 checked4192_4224 i hl hh
private theorem checked4096_4224 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4096_4160 checked4160_4224 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4096 ≤ i)
    (hh : i < 4224) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4096_4224 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4096
