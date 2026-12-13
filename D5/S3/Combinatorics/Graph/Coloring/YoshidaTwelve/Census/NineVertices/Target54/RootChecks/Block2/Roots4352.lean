/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4352
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4352.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4352

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5505), (1, leaf 5506)],
  branch [(0, leaf 5507), (1, leaf 5508)],
  branch [(0, leaf 5509), (1, leaf 5510)],
  branch [(0, leaf 5511), (1, leaf 5512)],
  branch [(0, leaf 5509), (1, leaf 5513)],
  branch [(0, leaf 5507), (1, leaf 5508)],
  branch [(0, leaf 5514), (1, leaf 5515)],
  branch [(0, leaf 5507), (1, leaf 5508)],
  branch [(0, leaf 5516), (1, leaf 5517)],
  branch [(0, leaf 5505), (1, leaf 5506)],
  branch [(0, leaf 5509), (1, leaf 5513)],
  branch [(0, leaf 5518), (1, leaf 5519)],
  branch [(0, leaf 5520), (1, leaf 5521)],
  branch [(0, leaf 5505), (1, leaf 5506)],
  branch [(0, leaf 5509), (1, leaf 5513)],
  branch [(0, leaf 5505), (1, leaf 5506)],
  branch [(0, leaf 5507), (1, leaf 5508)],
  branch [(0, leaf 5516), (1, leaf 5517)],
  branch [(0, leaf 5505), (1, leaf 5506)],
  branch [(0, leaf 5522), (1, leaf 5523)],
  branch [(0, leaf 5524), (1, leaf 5525)],
  branch [(0, leaf 5526), (1, leaf 5527)],
  branch [(0, leaf 5522), (1, leaf 5523)],
  branch [(0, leaf 5524), (1, leaf 5525)],
  branch [(0, leaf 5528), (1, leaf 4483)],
  branch [(0, leaf 5529), (1, leaf 5530), (3, leaf 5531), (7, leaf 5532), (15, leaf 5482)],
  branch [(0, leaf 5533), (1, leaf 4492)],
  branch [(0, leaf 5528), (1, leaf 4483)],
  branch [(0, leaf 5534), (1, leaf 5535)],
  branch [(0, leaf 5534), (1, leaf 5535)],
  branch [(0, leaf 5536), (1, leaf 5537), (3, leaf 5538), (7, leaf 5539), (15, leaf 5540)],
  branch [(0, leaf 5541), (1, leaf 5542), (3, leaf 5543), (7, leaf 5544), (15, leaf 5545)],
  branch [(0, leaf 5546), (1, leaf 5547)],
  branch [(0, leaf 5548), (1, leaf 5549), (3, leaf 5550), (7, leaf 5551), (15, leaf 5552)],
  branch [(0, leaf 5536), (1, leaf 5537), (3, leaf 5538), (7, leaf 5539), (15, leaf 5540)],
  branch [(0, leaf 5553), (1, leaf 5547)],
  branch [(0, leaf 5554), (1, leaf 5555)],
  branch [(0, leaf 5553), (1, leaf 5556), (3, leaf 5557), (7, leaf 5558), (15, leaf 5540)],
  branch [(0, leaf 5559), (1, leaf 5555)],
  branch [(0, leaf 5560), (1, leaf 5561)],
  branch [(0, leaf 5562), (1, leaf 5563), (3, leaf 5564), (7, leaf 5565), (15, leaf 4656)],
  branch [(0, leaf 5566), (1, leaf 4627)],
  branch [(0, leaf 5567), (1, leaf 5568)],
  branch [(0, leaf 5569), (1, leaf 5570), (3, leaf 5571), (7, leaf 5572), (15, leaf 4656)],
  branch [(0, leaf 5573), (1, leaf 4658)],
  branch [(0, leaf 5574), (1, leaf 4667)],
  branch [(0, leaf 5566), (1, leaf 4627)],
  branch [(0, leaf 5536), (1, leaf 5537), (3, leaf 5538), (7, leaf 5539), (15, leaf 5540)],
  branch [(0, leaf 5553), (1, leaf 5575)],
  branch [(0, leaf 5576), (1, leaf 4669)],
  branch [(0, leaf 5560), (1, leaf 5561)],
  branch [(0, leaf 5566), (1, leaf 4627)],
  branch [(0, leaf 5577), (1, leaf 5578)],
  branch [(0, leaf 5579), (1, leaf 5580)],
  branch [(0, leaf 5581), (1, leaf 5582)],
  branch [(0, leaf 5583), (1, leaf 5584)],
  branch [(0, leaf 5585), (1, leaf 5578)],
  branch [(0, leaf 5579), (1, leaf 5586)],
  branch [(0, leaf 5579), (1, leaf 5580)],
  branch [(0, leaf 5579), (1, leaf 5580)],
  branch [(0, leaf 5587), (1, leaf 5588)],
  branch [(0, leaf 5583), (1, leaf 5589)],
  branch [(0, leaf 5579), (1, leaf 5586)],
  branch [(0, leaf 5579), (1, leaf 5586)],
  branch [(0, leaf 5587), (1, leaf 5588)],
  branch [(0, leaf 5579), (1, leaf 5580)],
  branch [(0, leaf 5587), (1, leaf 5588)],
  branch [(0, leaf 5587), (1, leaf 5590)],
  branch [(0, leaf 5591), (1, leaf 5592)],
  branch [(0, leaf 5593), (1, leaf 5592)],
  branch [(0, leaf 5581), (1, leaf 5594)],
  branch [(0, leaf 5585), (1, leaf 5578)],
  branch [(0, leaf 5579), (1, leaf 5580)],
  branch [(0, leaf 5593), (1, leaf 5592)],
  branch [(0, leaf 5581), (1, leaf 5594)],
  branch [(0, leaf 5583), (1, leaf 5595)],
  branch [(0, leaf 5585), (1, leaf 5578)],
  branch [(0, leaf 5579), (1, leaf 5580)],
  branch [(0, leaf 5581), (1, leaf 5596)],
  branch [(0, leaf 5583), (1, leaf 5589)],
  branch [(0, leaf 5585), (1, leaf 5578)],
  branch [(0, leaf 5579), (1, leaf 5597)],
  branch [(0, leaf 5585), (1, leaf 5578)],
  branch [(0, leaf 5579), (1, leaf 5580)],
  branch [(0, leaf 5579), (1, leaf 5580)],
  branch [(0, leaf 5587), (1, leaf 5588)],
  branch [(0, leaf 5598), (1, leaf 5592)],
  branch [(0, leaf 5591), (1, leaf 5592)],
  branch [(0, leaf 5593), (1, leaf 5592)],
  branch [(0, leaf 5585), (1, leaf 5578)],
  branch [(0, leaf 5579), (1, leaf 5580)],
  branch [(0, leaf 5599), (1, leaf 5600)],
  branch [(0, leaf 5601), (1, leaf 5602)],
  branch [(0, leaf 5603), (1, leaf 5604)],
  branch [(0, leaf 5605), (1, leaf 5606)],
  branch [(0, leaf 5603), (1, leaf 5604)],
  branch [(0, leaf 5607), (1, leaf 5608)],
  branch [(0, leaf 5603), (1, leaf 5609)],
  branch [(0, leaf 5603), (1, leaf 5610)],
  branch [(0, leaf 5605), (1, leaf 5611)],
  branch [(0, leaf 5612), (1, leaf 5613)],
  branch [(0, leaf 5603), (1, leaf 5604)],
  branch [(0, leaf 5607), (1, leaf 5608)],
  branch [(0, leaf 5603), (1, leaf 5609)],
  branch [(0, leaf 5614), (1, leaf 5615)],
  branch [(0, leaf 5607), (1, leaf 5608)],
  branch [(0, leaf 5603), (1, leaf 5609)],
  branch [(0, leaf 5616), (1, leaf 5617)],
  branch [(0, leaf 5618), (1, leaf 4709)],
  branch [(0, leaf 5619), (1, leaf 4694)],
  branch [(0, leaf 5605), (1, leaf 4696)],
  branch [(0, leaf 5603), (1, leaf 5604)],
  branch [(0, leaf 5601), (1, leaf 5602)],
  branch [(0, leaf 5619), (1, leaf 4694)],
  branch [(0, leaf 5605), (1, leaf 4696)],
  branch [(0, leaf 5612), (1, leaf 4698)],
  branch [(0, leaf 5603), (1, leaf 5604)],
  branch [(0, leaf 5603), (1, leaf 5604)],
  branch [(0, leaf 5607), (1, leaf 5608)],
  branch [(0, leaf 5603), (1, leaf 5609)],
  branch [(0, leaf 5620), (1, leaf 4709)],
  branch [(0, leaf 5618), (1, leaf 4709)],
  branch [(0, leaf 5603), (1, leaf 5604)],
  branch [(0, leaf 5621), (1, leaf 4832)],
  branch [(0, leaf 5621), (1, leaf 4832)],
  branch [(0, leaf 5622), (1, leaf 5623)],
  branch [(0, leaf 5621), (1, leaf 4832)],
  branch [(0, leaf 5624), (1, leaf 5623)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4352) (leaf 0))

private theorem checked4352_4356 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4356) :
    checkRoot i = true :=
  checkBlock_sound (start := 4352) (count := 4) rfl i hl hh
private theorem checked4356_4360 (i : Nat) (hl : 4356 ≤ i) (hh : i < 4360) :
    checkRoot i = true :=
  checkBlock_sound (start := 4356) (count := 4) rfl i hl hh
private theorem checked4352_4360 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4360) :
    checkRoot i = true :=
  replay_split checked4352_4356 checked4356_4360 i hl hh
private theorem checked4360_4364 (i : Nat) (hl : 4360 ≤ i) (hh : i < 4364) :
    checkRoot i = true :=
  checkBlock_sound (start := 4360) (count := 4) rfl i hl hh
private theorem checked4364_4368 (i : Nat) (hl : 4364 ≤ i) (hh : i < 4368) :
    checkRoot i = true :=
  checkBlock_sound (start := 4364) (count := 4) rfl i hl hh
private theorem checked4360_4368 (i : Nat) (hl : 4360 ≤ i) (hh : i < 4368) :
    checkRoot i = true :=
  replay_split checked4360_4364 checked4364_4368 i hl hh
private theorem checked4352_4368 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4368) :
    checkRoot i = true :=
  replay_split checked4352_4360 checked4360_4368 i hl hh
private theorem checked4368_4372 (i : Nat) (hl : 4368 ≤ i) (hh : i < 4372) :
    checkRoot i = true :=
  checkBlock_sound (start := 4368) (count := 4) rfl i hl hh
private theorem checked4372_4376 (i : Nat) (hl : 4372 ≤ i) (hh : i < 4376) :
    checkRoot i = true :=
  checkBlock_sound (start := 4372) (count := 4) rfl i hl hh
private theorem checked4368_4376 (i : Nat) (hl : 4368 ≤ i) (hh : i < 4376) :
    checkRoot i = true :=
  replay_split checked4368_4372 checked4372_4376 i hl hh
private theorem checked4376_4380 (i : Nat) (hl : 4376 ≤ i) (hh : i < 4380) :
    checkRoot i = true :=
  checkBlock_sound (start := 4376) (count := 4) rfl i hl hh
private theorem checked4380_4384 (i : Nat) (hl : 4380 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  checkBlock_sound (start := 4380) (count := 4) rfl i hl hh
private theorem checked4376_4384 (i : Nat) (hl : 4376 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  replay_split checked4376_4380 checked4380_4384 i hl hh
private theorem checked4368_4384 (i : Nat) (hl : 4368 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  replay_split checked4368_4376 checked4376_4384 i hl hh
private theorem checked4352_4384 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  replay_split checked4352_4368 checked4368_4384 i hl hh
private theorem checked4384_4388 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4388) :
    checkRoot i = true :=
  checkBlock_sound (start := 4384) (count := 4) rfl i hl hh
private theorem checked4388_4392 (i : Nat) (hl : 4388 ≤ i) (hh : i < 4392) :
    checkRoot i = true :=
  checkBlock_sound (start := 4388) (count := 4) rfl i hl hh
private theorem checked4384_4392 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4392) :
    checkRoot i = true :=
  replay_split checked4384_4388 checked4388_4392 i hl hh
private theorem checked4392_4396 (i : Nat) (hl : 4392 ≤ i) (hh : i < 4396) :
    checkRoot i = true :=
  checkBlock_sound (start := 4392) (count := 4) rfl i hl hh
private theorem checked4396_4400 (i : Nat) (hl : 4396 ≤ i) (hh : i < 4400) :
    checkRoot i = true :=
  checkBlock_sound (start := 4396) (count := 4) rfl i hl hh
private theorem checked4392_4400 (i : Nat) (hl : 4392 ≤ i) (hh : i < 4400) :
    checkRoot i = true :=
  replay_split checked4392_4396 checked4396_4400 i hl hh
private theorem checked4384_4400 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4400) :
    checkRoot i = true :=
  replay_split checked4384_4392 checked4392_4400 i hl hh
private theorem checked4400_4404 (i : Nat) (hl : 4400 ≤ i) (hh : i < 4404) :
    checkRoot i = true :=
  checkBlock_sound (start := 4400) (count := 4) rfl i hl hh
private theorem checked4404_4408 (i : Nat) (hl : 4404 ≤ i) (hh : i < 4408) :
    checkRoot i = true :=
  checkBlock_sound (start := 4404) (count := 4) rfl i hl hh
private theorem checked4400_4408 (i : Nat) (hl : 4400 ≤ i) (hh : i < 4408) :
    checkRoot i = true :=
  replay_split checked4400_4404 checked4404_4408 i hl hh
private theorem checked4408_4412 (i : Nat) (hl : 4408 ≤ i) (hh : i < 4412) :
    checkRoot i = true :=
  checkBlock_sound (start := 4408) (count := 4) rfl i hl hh
private theorem checked4412_4416 (i : Nat) (hl : 4412 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  checkBlock_sound (start := 4412) (count := 4) rfl i hl hh
private theorem checked4408_4416 (i : Nat) (hl : 4408 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4408_4412 checked4412_4416 i hl hh
private theorem checked4400_4416 (i : Nat) (hl : 4400 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4400_4408 checked4408_4416 i hl hh
private theorem checked4384_4416 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4384_4400 checked4400_4416 i hl hh
private theorem checked4352_4416 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4352_4384 checked4384_4416 i hl hh
private theorem checked4416_4420 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4420) :
    checkRoot i = true :=
  checkBlock_sound (start := 4416) (count := 4) rfl i hl hh
private theorem checked4420_4424 (i : Nat) (hl : 4420 ≤ i) (hh : i < 4424) :
    checkRoot i = true :=
  checkBlock_sound (start := 4420) (count := 4) rfl i hl hh
private theorem checked4416_4424 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4424) :
    checkRoot i = true :=
  replay_split checked4416_4420 checked4420_4424 i hl hh
private theorem checked4424_4428 (i : Nat) (hl : 4424 ≤ i) (hh : i < 4428) :
    checkRoot i = true :=
  checkBlock_sound (start := 4424) (count := 4) rfl i hl hh
private theorem checked4428_4432 (i : Nat) (hl : 4428 ≤ i) (hh : i < 4432) :
    checkRoot i = true :=
  checkBlock_sound (start := 4428) (count := 4) rfl i hl hh
private theorem checked4424_4432 (i : Nat) (hl : 4424 ≤ i) (hh : i < 4432) :
    checkRoot i = true :=
  replay_split checked4424_4428 checked4428_4432 i hl hh
private theorem checked4416_4432 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4432) :
    checkRoot i = true :=
  replay_split checked4416_4424 checked4424_4432 i hl hh
private theorem checked4432_4436 (i : Nat) (hl : 4432 ≤ i) (hh : i < 4436) :
    checkRoot i = true :=
  checkBlock_sound (start := 4432) (count := 4) rfl i hl hh
private theorem checked4436_4440 (i : Nat) (hl : 4436 ≤ i) (hh : i < 4440) :
    checkRoot i = true :=
  checkBlock_sound (start := 4436) (count := 4) rfl i hl hh
private theorem checked4432_4440 (i : Nat) (hl : 4432 ≤ i) (hh : i < 4440) :
    checkRoot i = true :=
  replay_split checked4432_4436 checked4436_4440 i hl hh
private theorem checked4440_4444 (i : Nat) (hl : 4440 ≤ i) (hh : i < 4444) :
    checkRoot i = true :=
  checkBlock_sound (start := 4440) (count := 4) rfl i hl hh
private theorem checked4444_4448 (i : Nat) (hl : 4444 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  checkBlock_sound (start := 4444) (count := 4) rfl i hl hh
private theorem checked4440_4448 (i : Nat) (hl : 4440 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  replay_split checked4440_4444 checked4444_4448 i hl hh
private theorem checked4432_4448 (i : Nat) (hl : 4432 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  replay_split checked4432_4440 checked4440_4448 i hl hh
private theorem checked4416_4448 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  replay_split checked4416_4432 checked4432_4448 i hl hh
private theorem checked4448_4452 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4452) :
    checkRoot i = true :=
  checkBlock_sound (start := 4448) (count := 4) rfl i hl hh
private theorem checked4452_4456 (i : Nat) (hl : 4452 ≤ i) (hh : i < 4456) :
    checkRoot i = true :=
  checkBlock_sound (start := 4452) (count := 4) rfl i hl hh
private theorem checked4448_4456 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4456) :
    checkRoot i = true :=
  replay_split checked4448_4452 checked4452_4456 i hl hh
private theorem checked4456_4460 (i : Nat) (hl : 4456 ≤ i) (hh : i < 4460) :
    checkRoot i = true :=
  checkBlock_sound (start := 4456) (count := 4) rfl i hl hh
private theorem checked4460_4464 (i : Nat) (hl : 4460 ≤ i) (hh : i < 4464) :
    checkRoot i = true :=
  checkBlock_sound (start := 4460) (count := 4) rfl i hl hh
private theorem checked4456_4464 (i : Nat) (hl : 4456 ≤ i) (hh : i < 4464) :
    checkRoot i = true :=
  replay_split checked4456_4460 checked4460_4464 i hl hh
private theorem checked4448_4464 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4464) :
    checkRoot i = true :=
  replay_split checked4448_4456 checked4456_4464 i hl hh
private theorem checked4464_4468 (i : Nat) (hl : 4464 ≤ i) (hh : i < 4468) :
    checkRoot i = true :=
  checkBlock_sound (start := 4464) (count := 4) rfl i hl hh
private theorem checked4468_4472 (i : Nat) (hl : 4468 ≤ i) (hh : i < 4472) :
    checkRoot i = true :=
  checkBlock_sound (start := 4468) (count := 4) rfl i hl hh
private theorem checked4464_4472 (i : Nat) (hl : 4464 ≤ i) (hh : i < 4472) :
    checkRoot i = true :=
  replay_split checked4464_4468 checked4468_4472 i hl hh
private theorem checked4472_4476 (i : Nat) (hl : 4472 ≤ i) (hh : i < 4476) :
    checkRoot i = true :=
  checkBlock_sound (start := 4472) (count := 4) rfl i hl hh
private theorem checked4476_4480 (i : Nat) (hl : 4476 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  checkBlock_sound (start := 4476) (count := 4) rfl i hl hh
private theorem checked4472_4480 (i : Nat) (hl : 4472 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4472_4476 checked4476_4480 i hl hh
private theorem checked4464_4480 (i : Nat) (hl : 4464 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4464_4472 checked4472_4480 i hl hh
private theorem checked4448_4480 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4448_4464 checked4464_4480 i hl hh
private theorem checked4416_4480 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4416_4448 checked4448_4480 i hl hh
private theorem checked4352_4480 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4352_4416 checked4416_4480 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4352 ≤ i)
    (hh : i < 4480) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4352_4480 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4352
