/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3968
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3968.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3968

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4481), (1, leaf 4482)],
  branch [(0, leaf 4483), (1, leaf 4484), (3, leaf 4485), (7, leaf 4486), (15, leaf 4480)],
  branch [(0, leaf 4487), (1, leaf 4488), (3, leaf 4489), (7, leaf 4490), (15, leaf 4491)],
  branch [(0, leaf 4492), (1, leaf 4493), (3, leaf 4494), (7, leaf 4495), (15, leaf 4496)],
  branch [(0, leaf 4497), (1, leaf 4498)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4499), (1, leaf 4500), (3, leaf 4501), (7, leaf 4502), (15, leaf 4480)],
  branch [(0, leaf 4481), (1, leaf 4482)],
  branch [(0, leaf 4503), (1, leaf 4504)],
  branch [(0, leaf 4483), (1, leaf 4484), (3, leaf 4485), (7, leaf 4486), (15, leaf 4480)],
  branch [(0, leaf 4481), (1, leaf 4482)],
  branch [(0, leaf 4505), (1, leaf 4506)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4507), (1, leaf 4508), (2, leaf 4509), (3, leaf 4510), (7, leaf 4511), (15, leaf 4480)],
  branch [(0, leaf 4512), (128, leaf 4513), (129, leaf 4514), (131, leaf 4515)],
  branch [(0, leaf 4516), (1, leaf 4517)],
  branch [(0, leaf 4518), (1, leaf 4519)],
  branch [(0, leaf 4518), (1, leaf 4519)],
  branch [(0, leaf 4520), (1, leaf 4521)],
  branch [(0, leaf 4522), (1, leaf 4523)],
  branch [(0, leaf 4520), (1, leaf 4521)],
  branch [(0, leaf 4524), (1, leaf 4525)],
  branch [(0, leaf 4522), (1, leaf 4523)],
  branch [(0, leaf 4524), (1, leaf 4525)],
  branch [(0, leaf 4526), (1, leaf 4517)],
  branch [(0, leaf 4516), (1, leaf 4517)],
  branch [(0, leaf 4518), (1, leaf 4519)],
  branch [(0, leaf 4520), (1, leaf 4521)],
  branch [(0, leaf 4522), (1, leaf 4523)],
  branch [(0, leaf 4518), (1, leaf 4519)],
  branch [(0, leaf 4522), (1, leaf 4523)],
  branch [(0, leaf 4520), (1, leaf 4521)],
  branch [(0, leaf 4522), (1, leaf 4523)],
  branch [(0, leaf 4524), (1, leaf 4525)],
  branch [(0, leaf 4527), (1, leaf 4517)],
  branch [(0, leaf 4516), (1, leaf 4517)],
  branch [(0, leaf 4518), (1, leaf 4519)],
  branch [(0, leaf 4522), (1, leaf 4523)],
  branch [(0, leaf 4528), (128, leaf 4529)],
  branch [(0, leaf 4530), (1, leaf 4531)],
  branch [(0, leaf 4532), (1, leaf 4533)],
  branch [(0, leaf 4534), (1, leaf 4535)],
  branch [(0, leaf 4536), (1, leaf 4531)],
  branch [(0, leaf 4530), (1, leaf 4531)],
  branch [(0, leaf 4532), (1, leaf 4533)],
  branch [(0, leaf 4534), (1, leaf 4535)],
  branch [(0, leaf 4537), (1, leaf 4538)],
  branch [(0, leaf 4530), (1, leaf 4531)],
  branch [(0, leaf 4532), (1, leaf 4533)],
  branch [(0, leaf 4534), (1, leaf 4535)],
  branch [(0, leaf 4534), (1, leaf 4535)],
  branch [(0, leaf 4534), (1, leaf 4535)],
  branch [(0, leaf 4537), (1, leaf 4538)],
  branch [(0, leaf 4527), (1, leaf 4531)],
  branch [(0, leaf 4536), (1, leaf 4531)],
  branch [(0, leaf 4530), (1, leaf 4531)],
  branch [(0, leaf 4532), (1, leaf 4533)],
  branch [(0, leaf 4534), (1, leaf 4535)],
  branch [(0, leaf 4537), (1, leaf 4538)],
  branch [(0, leaf 4539), (128, leaf 4529)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4540), (1, leaf 4541), (3, leaf 4542), (7, leaf 4486), (15, leaf 4480)],
  branch [(0, leaf 4497), (1, leaf 4498)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4499), (1, leaf 4500), (3, leaf 4501), (7, leaf 4543), (15, leaf 4480)],
  branch [(0, leaf 4481), (1, leaf 4482)],
  branch [(0, leaf 4503), (1, leaf 4504)],
  branch [(0, leaf 4481), (1, leaf 4482)],
  branch [(0, leaf 4505), (1, leaf 4506)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4516), (1, leaf 4517)],
  branch [(0, leaf 4518), (1, leaf 4519)],
  branch [(0, leaf 4520), (1, leaf 4521)],
  branch [(0, leaf 4526), (1, leaf 4517)],
  branch [(0, leaf 4516), (1, leaf 4517)],
  branch [(0, leaf 4518), (1, leaf 4519)],
  branch [(0, leaf 4520), (1, leaf 4521)],
  branch [(0, leaf 4522), (1, leaf 4523)],
  branch [(0, leaf 4527), (1, leaf 4517)],
  branch [(0, leaf 4516), (1, leaf 4517)],
  branch [(0, leaf 4544), (1, leaf 4545)],
  branch [(0, leaf 4546), (1, leaf 4547)],
  branch [(0, leaf 4548), (1, leaf 4549)],
  branch [(0, leaf 4550), (1, leaf 4549)],
  branch [(0, leaf 4551), (1, leaf 4552)],
  branch [(0, leaf 4553), (1, leaf 4554)],
  branch [(0, leaf 4555), (1, leaf 4556)],
  branch [(0, leaf 4544), (1, leaf 4545)],
  branch [(0, leaf 4550), (1, leaf 4549)],
  branch [(0, leaf 4551), (1, leaf 4552)],
  branch [(0, leaf 4553), (1, leaf 4554)],
  branch [(0, leaf 4555), (1, leaf 4556)],
  branch [(0, leaf 4544), (1, leaf 4545)],
  branch [(0, leaf 4551), (1, leaf 4552)],
  branch [(0, leaf 4553), (1, leaf 4554)],
  branch [(0, leaf 4555), (1, leaf 4556)],
  branch [(0, leaf 4544), (1, leaf 4545)],
  branch [(0, leaf 4557), (1, leaf 4549)],
  branch [(0, leaf 4548), (1, leaf 4549)],
  branch [(0, leaf 4550), (1, leaf 4549)],
  branch [(0, leaf 4544), (1, leaf 4545)],
  branch [(0, leaf 4497), (1, leaf 4498)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4499), (1, leaf 4500), (3, leaf 4501), (7, leaf 4558), (15, leaf 4480)],
  branch [(0, leaf 4481), (1, leaf 4482)],
  branch [(0, leaf 4505), (1, leaf 4506)],
  branch [(0, leaf 4526), (1, leaf 4517)],
  branch [(0, leaf 4518), (1, leaf 4519)],
  branch [(0, leaf 4527), (1, leaf 4517)],
  branch [(0, leaf 4559), (1, leaf 4531)],
  branch [(0, leaf 4560), (1, leaf 4561)],
  branch [(0, leaf 4527), (1, leaf 4531)],
  branch [(0, leaf 4536), (1, leaf 4531)],
  branch [(0, leaf 4527), (1, leaf 4531)],
  branch [(0, leaf 4536), (1, leaf 4531)],
  branch [(0, leaf 4497), (1, leaf 4498)],
  branch [(0, leaf 4505), (1, leaf 4506)],
  branch [(0, leaf 4527), (1, leaf 4517)],
  branch [(0, leaf 4548), (1, leaf 4549)],
  branch [(0, leaf 4557), (1, leaf 4549)],
  branch [(0, leaf 4544), (1, leaf 4545)],
  branch [(0, leaf 4527), (1, leaf 4531)],
  branch [(0, leaf 4562), (1, leaf 4563)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4568), (1, leaf 4569)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3968) (leaf 0))

private theorem checked3968_3972 (i : Nat) (hl : 3968 ≤ i) (hh : i < 3972) :
    checkRoot i = true :=
  checkBlock_sound (start := 3968) (count := 4) rfl i hl hh
private theorem checked3972_3976 (i : Nat) (hl : 3972 ≤ i) (hh : i < 3976) :
    checkRoot i = true :=
  checkBlock_sound (start := 3972) (count := 4) rfl i hl hh
private theorem checked3968_3976 (i : Nat) (hl : 3968 ≤ i) (hh : i < 3976) :
    checkRoot i = true :=
  replay_split checked3968_3972 checked3972_3976 i hl hh
private theorem checked3976_3980 (i : Nat) (hl : 3976 ≤ i) (hh : i < 3980) :
    checkRoot i = true :=
  checkBlock_sound (start := 3976) (count := 4) rfl i hl hh
private theorem checked3980_3984 (i : Nat) (hl : 3980 ≤ i) (hh : i < 3984) :
    checkRoot i = true :=
  checkBlock_sound (start := 3980) (count := 4) rfl i hl hh
private theorem checked3976_3984 (i : Nat) (hl : 3976 ≤ i) (hh : i < 3984) :
    checkRoot i = true :=
  replay_split checked3976_3980 checked3980_3984 i hl hh
private theorem checked3968_3984 (i : Nat) (hl : 3968 ≤ i) (hh : i < 3984) :
    checkRoot i = true :=
  replay_split checked3968_3976 checked3976_3984 i hl hh
private theorem checked3984_3988 (i : Nat) (hl : 3984 ≤ i) (hh : i < 3988) :
    checkRoot i = true :=
  checkBlock_sound (start := 3984) (count := 4) rfl i hl hh
private theorem checked3988_3992 (i : Nat) (hl : 3988 ≤ i) (hh : i < 3992) :
    checkRoot i = true :=
  checkBlock_sound (start := 3988) (count := 4) rfl i hl hh
private theorem checked3984_3992 (i : Nat) (hl : 3984 ≤ i) (hh : i < 3992) :
    checkRoot i = true :=
  replay_split checked3984_3988 checked3988_3992 i hl hh
private theorem checked3992_3996 (i : Nat) (hl : 3992 ≤ i) (hh : i < 3996) :
    checkRoot i = true :=
  checkBlock_sound (start := 3992) (count := 4) rfl i hl hh
private theorem checked3996_4000 (i : Nat) (hl : 3996 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  checkBlock_sound (start := 3996) (count := 4) rfl i hl hh
private theorem checked3992_4000 (i : Nat) (hl : 3992 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  replay_split checked3992_3996 checked3996_4000 i hl hh
private theorem checked3984_4000 (i : Nat) (hl : 3984 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  replay_split checked3984_3992 checked3992_4000 i hl hh
private theorem checked3968_4000 (i : Nat) (hl : 3968 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  replay_split checked3968_3984 checked3984_4000 i hl hh
private theorem checked4000_4004 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4004) :
    checkRoot i = true :=
  checkBlock_sound (start := 4000) (count := 4) rfl i hl hh
private theorem checked4004_4008 (i : Nat) (hl : 4004 ≤ i) (hh : i < 4008) :
    checkRoot i = true :=
  checkBlock_sound (start := 4004) (count := 4) rfl i hl hh
private theorem checked4000_4008 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4008) :
    checkRoot i = true :=
  replay_split checked4000_4004 checked4004_4008 i hl hh
private theorem checked4008_4012 (i : Nat) (hl : 4008 ≤ i) (hh : i < 4012) :
    checkRoot i = true :=
  checkBlock_sound (start := 4008) (count := 4) rfl i hl hh
private theorem checked4012_4016 (i : Nat) (hl : 4012 ≤ i) (hh : i < 4016) :
    checkRoot i = true :=
  checkBlock_sound (start := 4012) (count := 4) rfl i hl hh
private theorem checked4008_4016 (i : Nat) (hl : 4008 ≤ i) (hh : i < 4016) :
    checkRoot i = true :=
  replay_split checked4008_4012 checked4012_4016 i hl hh
private theorem checked4000_4016 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4016) :
    checkRoot i = true :=
  replay_split checked4000_4008 checked4008_4016 i hl hh
private theorem checked4016_4020 (i : Nat) (hl : 4016 ≤ i) (hh : i < 4020) :
    checkRoot i = true :=
  checkBlock_sound (start := 4016) (count := 4) rfl i hl hh
private theorem checked4020_4024 (i : Nat) (hl : 4020 ≤ i) (hh : i < 4024) :
    checkRoot i = true :=
  checkBlock_sound (start := 4020) (count := 4) rfl i hl hh
private theorem checked4016_4024 (i : Nat) (hl : 4016 ≤ i) (hh : i < 4024) :
    checkRoot i = true :=
  replay_split checked4016_4020 checked4020_4024 i hl hh
private theorem checked4024_4028 (i : Nat) (hl : 4024 ≤ i) (hh : i < 4028) :
    checkRoot i = true :=
  checkBlock_sound (start := 4024) (count := 4) rfl i hl hh
private theorem checked4028_4032 (i : Nat) (hl : 4028 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  checkBlock_sound (start := 4028) (count := 4) rfl i hl hh
private theorem checked4024_4032 (i : Nat) (hl : 4024 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked4024_4028 checked4028_4032 i hl hh
private theorem checked4016_4032 (i : Nat) (hl : 4016 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked4016_4024 checked4024_4032 i hl hh
private theorem checked4000_4032 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked4000_4016 checked4016_4032 i hl hh
private theorem checked3968_4032 (i : Nat) (hl : 3968 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked3968_4000 checked4000_4032 i hl hh
private theorem checked4032_4036 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4036) :
    checkRoot i = true :=
  checkBlock_sound (start := 4032) (count := 4) rfl i hl hh
private theorem checked4036_4040 (i : Nat) (hl : 4036 ≤ i) (hh : i < 4040) :
    checkRoot i = true :=
  checkBlock_sound (start := 4036) (count := 4) rfl i hl hh
private theorem checked4032_4040 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4040) :
    checkRoot i = true :=
  replay_split checked4032_4036 checked4036_4040 i hl hh
private theorem checked4040_4044 (i : Nat) (hl : 4040 ≤ i) (hh : i < 4044) :
    checkRoot i = true :=
  checkBlock_sound (start := 4040) (count := 4) rfl i hl hh
private theorem checked4044_4048 (i : Nat) (hl : 4044 ≤ i) (hh : i < 4048) :
    checkRoot i = true :=
  checkBlock_sound (start := 4044) (count := 4) rfl i hl hh
private theorem checked4040_4048 (i : Nat) (hl : 4040 ≤ i) (hh : i < 4048) :
    checkRoot i = true :=
  replay_split checked4040_4044 checked4044_4048 i hl hh
private theorem checked4032_4048 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4048) :
    checkRoot i = true :=
  replay_split checked4032_4040 checked4040_4048 i hl hh
private theorem checked4048_4052 (i : Nat) (hl : 4048 ≤ i) (hh : i < 4052) :
    checkRoot i = true :=
  checkBlock_sound (start := 4048) (count := 4) rfl i hl hh
private theorem checked4052_4056 (i : Nat) (hl : 4052 ≤ i) (hh : i < 4056) :
    checkRoot i = true :=
  checkBlock_sound (start := 4052) (count := 4) rfl i hl hh
private theorem checked4048_4056 (i : Nat) (hl : 4048 ≤ i) (hh : i < 4056) :
    checkRoot i = true :=
  replay_split checked4048_4052 checked4052_4056 i hl hh
private theorem checked4056_4060 (i : Nat) (hl : 4056 ≤ i) (hh : i < 4060) :
    checkRoot i = true :=
  checkBlock_sound (start := 4056) (count := 4) rfl i hl hh
private theorem checked4060_4064 (i : Nat) (hl : 4060 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  checkBlock_sound (start := 4060) (count := 4) rfl i hl hh
private theorem checked4056_4064 (i : Nat) (hl : 4056 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  replay_split checked4056_4060 checked4060_4064 i hl hh
private theorem checked4048_4064 (i : Nat) (hl : 4048 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  replay_split checked4048_4056 checked4056_4064 i hl hh
private theorem checked4032_4064 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  replay_split checked4032_4048 checked4048_4064 i hl hh
private theorem checked4064_4068 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4068) :
    checkRoot i = true :=
  checkBlock_sound (start := 4064) (count := 4) rfl i hl hh
private theorem checked4068_4072 (i : Nat) (hl : 4068 ≤ i) (hh : i < 4072) :
    checkRoot i = true :=
  checkBlock_sound (start := 4068) (count := 4) rfl i hl hh
private theorem checked4064_4072 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4072) :
    checkRoot i = true :=
  replay_split checked4064_4068 checked4068_4072 i hl hh
private theorem checked4072_4076 (i : Nat) (hl : 4072 ≤ i) (hh : i < 4076) :
    checkRoot i = true :=
  checkBlock_sound (start := 4072) (count := 4) rfl i hl hh
private theorem checked4076_4080 (i : Nat) (hl : 4076 ≤ i) (hh : i < 4080) :
    checkRoot i = true :=
  checkBlock_sound (start := 4076) (count := 4) rfl i hl hh
private theorem checked4072_4080 (i : Nat) (hl : 4072 ≤ i) (hh : i < 4080) :
    checkRoot i = true :=
  replay_split checked4072_4076 checked4076_4080 i hl hh
private theorem checked4064_4080 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4080) :
    checkRoot i = true :=
  replay_split checked4064_4072 checked4072_4080 i hl hh
private theorem checked4080_4084 (i : Nat) (hl : 4080 ≤ i) (hh : i < 4084) :
    checkRoot i = true :=
  checkBlock_sound (start := 4080) (count := 4) rfl i hl hh
private theorem checked4084_4088 (i : Nat) (hl : 4084 ≤ i) (hh : i < 4088) :
    checkRoot i = true :=
  checkBlock_sound (start := 4084) (count := 4) rfl i hl hh
private theorem checked4080_4088 (i : Nat) (hl : 4080 ≤ i) (hh : i < 4088) :
    checkRoot i = true :=
  replay_split checked4080_4084 checked4084_4088 i hl hh
private theorem checked4088_4092 (i : Nat) (hl : 4088 ≤ i) (hh : i < 4092) :
    checkRoot i = true :=
  checkBlock_sound (start := 4088) (count := 4) rfl i hl hh
private theorem checked4092_4096 (i : Nat) (hl : 4092 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  checkBlock_sound (start := 4092) (count := 4) rfl i hl hh
private theorem checked4088_4096 (i : Nat) (hl : 4088 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4088_4092 checked4092_4096 i hl hh
private theorem checked4080_4096 (i : Nat) (hl : 4080 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4080_4088 checked4088_4096 i hl hh
private theorem checked4064_4096 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4064_4080 checked4080_4096 i hl hh
private theorem checked4032_4096 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4032_4064 checked4064_4096 i hl hh
private theorem checked3968_4096 (i : Nat) (hl : 3968 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked3968_4032 checked4032_4096 i hl hh

theorem covered (i : Nat) (hl : 3968 ≤ i)
    (hh : i < 4096) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3968_4096 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3968
