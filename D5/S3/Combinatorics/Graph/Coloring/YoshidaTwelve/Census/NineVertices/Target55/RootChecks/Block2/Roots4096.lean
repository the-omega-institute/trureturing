/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4096
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4096.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4096

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4572), (1, leaf 4573)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4572), (1, leaf 4573)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4572), (1, leaf 4573)],
  branch [(0, leaf 4572), (1, leaf 4574)],
  branch [(0, leaf 4575), (1, leaf 4563)],
  branch [(0, leaf 4562), (1, leaf 4563)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4562), (1, leaf 4563)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4572), (1, leaf 4573)],
  branch [(0, leaf 4576), (1, leaf 4563)],
  branch [(0, leaf 4575), (1, leaf 4563)],
  branch [(0, leaf 4562), (1, leaf 4563)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4577), (128, leaf 4578)],
  branch [(0, leaf 4579), (1, leaf 4580)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4585), (1, leaf 4580)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4586), (1, leaf 4587)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4588), (1, leaf 4589)],
  branch [(0, leaf 4586), (1, leaf 4587)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4588), (1, leaf 4589)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4588), (1, leaf 4589)],
  branch [(0, leaf 4590), (1, leaf 4580)],
  branch [(0, leaf 4579), (1, leaf 4580)],
  branch [(0, leaf 4585), (1, leaf 4580)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4585), (1, leaf 4580)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4586), (1, leaf 4587)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4588), (1, leaf 4589)],
  branch [(0, leaf 4591), (1, leaf 4580)],
  branch [(0, leaf 4579), (1, leaf 4580)],
  branch [(0, leaf 4585), (1, leaf 4580)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4592), (128, leaf 4593)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4598), (1, leaf 4595)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4599), (1, leaf 4600)],
  branch [(0, leaf 4601), (1, leaf 4602)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4599), (1, leaf 4600)],
  branch [(0, leaf 4603), (1, leaf 4604)],
  branch [(0, leaf 4601), (1, leaf 4602)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4603), (1, leaf 4604)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4603), (1, leaf 4604)],
  branch [(0, leaf 4605), (1, leaf 4595)],
  branch [(0, leaf 4598), (1, leaf 4595)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4599), (1, leaf 4600)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4601), (1, leaf 4602)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4603), (1, leaf 4604)],
  branch [(0, leaf 4606), (1, leaf 4595)],
  branch [(0, leaf 4598), (1, leaf 4595)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4607), (128, leaf 4608)],
  branch [(0, leaf 4609), (1, leaf 4610)],
  branch [(0, leaf 4609), (1, leaf 4610)],
  branch [(0, leaf 4611), (1, leaf 4595)],
  branch [(0, leaf 4612), (1, leaf 4595)],
  branch [(0, leaf 4613), (1, leaf 4595)],
  branch [(0, leaf 4614), (1, leaf 4615)],
  branch [(0, leaf 4609), (1, leaf 4610)],
  branch [(0, leaf 4612), (1, leaf 4595)],
  branch [(0, leaf 4613), (1, leaf 4595)],
  branch [(0, leaf 4614), (1, leaf 4615)],
  branch [(0, leaf 4609), (1, leaf 4610)],
  branch [(0, leaf 4614), (1, leaf 4615)],
  branch [(0, leaf 4616), (1, leaf 4617)],
  branch [(0, leaf 4614), (1, leaf 4615)],
  branch [(0, leaf 4609), (1, leaf 4610)],
  branch [(0, leaf 4618), (1, leaf 4619)]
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

theorem covered (i : Nat) (hl : 4096 ≤ i)
    (hh : i < 4224) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4096_4224 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4096
