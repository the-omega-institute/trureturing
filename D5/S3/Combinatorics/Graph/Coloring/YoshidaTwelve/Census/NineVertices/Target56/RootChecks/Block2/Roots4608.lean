/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4608
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4608.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4608

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 8450), (1, leaf 8451)],
  branch [(0, leaf 8473), (1, leaf 8474)],
  branch [(0, leaf 8475), (1, leaf 8476)],
  branch [(0, leaf 8473), (1, leaf 8474)],
  branch [(0, leaf 8477), (1, leaf 8478)],
  branch [(0, leaf 8479), (128, leaf 8480), (129, leaf 8481), (131, leaf 7829)],
  branch [(0, leaf 8410), (1, leaf 8411)],
  branch [(0, leaf 8482), (1, leaf 8483)],
  branch [(0, leaf 8484), (1, leaf 8485)],
  branch [(0, leaf 8486), (1, leaf 8487)],
  branch [(0, leaf 8488), (1, leaf 8489)],
  branch [(0, leaf 8488), (1, leaf 8489)],
  branch [(0, leaf 8490), (1, leaf 8491)],
  branch [(0, leaf 8492), (1, leaf 8493)],
  branch [(0, leaf 8490), (1, leaf 8491)],
  branch [(0, leaf 8494), (1, leaf 8495)],
  branch [(0, leaf 8496), (1, leaf 8497)],
  branch [(0, leaf 8486), (1, leaf 8487)],
  branch [(0, leaf 8488), (1, leaf 8489)],
  branch [(0, leaf 8490), (1, leaf 8491)],
  branch [(0, leaf 8498), (128, leaf 8499), (129, leaf 8500), (131, leaf 8501)],
  branch [(0, leaf 8496), (1, leaf 8497)],
  branch [(0, leaf 8502), (1, leaf 8503)],
  branch [(0, leaf 8496), (1, leaf 8497)],
  branch [(0, leaf 8504), (1, leaf 8505)],
  branch [(0, leaf 8506), (1, leaf 8507)],
  branch [(0, leaf 8508), (1, leaf 8509)],
  branch [(0, leaf 8510), (1, leaf 8511)],
  branch [(0, leaf 8512), (1, leaf 8513)],
  branch [(0, leaf 8510), (1, leaf 8511)],
  branch [(0, leaf 8514), (1, leaf 8515)],
  branch [(0, leaf 8516), (1, leaf 8517)],
  branch [(0, leaf 8506), (1, leaf 8507)],
  branch [(0, leaf 8508), (1, leaf 8509)],
  branch [(0, leaf 8518), (1, leaf 8519)],
  branch [(0, leaf 8520), (1, leaf 8521)],
  branch [(0, leaf 8522), (1, leaf 8350), (2, leaf 8523), (3, leaf 8524), (7, leaf 8525), (15, leaf
    8526)],
  branch [(0, leaf 8527), (1, leaf 8528)],
  branch [(0, leaf 8529), (1, leaf 8530)],
  branch [(0, leaf 8520), (1, leaf 8521)],
  branch [(0, leaf 8531), (1, leaf 8532)],
  branch [(0, leaf 8533), (1, leaf 8534)],
  branch [(0, leaf 8535), (1, leaf 8536)],
  branch [(0, leaf 8537), (1, leaf 8538)],
  branch [(0, leaf 8539), (1, leaf 8540)],
  branch [(0, leaf 8539), (1, leaf 8540)],
  branch [(0, leaf 8541), (1, leaf 8542)],
  branch [(0, leaf 8543), (1, leaf 8544)],
  branch [(0, leaf 8545), (1, leaf 8546)],
  branch [(0, leaf 8547), (1, leaf 8548)],
  branch [(0, leaf 8549), (1, leaf 8542)],
  branch [(0, leaf 8550), (1, leaf 8542)],
  branch [(0, leaf 8551), (1, leaf 8552)],
  branch [(0, leaf 8539), (1, leaf 8540)],
  branch [(0, leaf 8553), (2, leaf 8554)],
  branch [(0, leaf 8555), (1, leaf 8556)],
  branch [(0, leaf 8555), (1, leaf 8556)],
  branch [(0, leaf 8557), (1, leaf 8558)],
  branch [(0, leaf 8559), (1, leaf 8560)],
  branch [(0, leaf 8561), (1, leaf 8562)],
  branch [(0, leaf 8559), (1, leaf 8560)],
  branch [(0, leaf 8563), (1, leaf 8562)],
  branch [(0, leaf 8564), (1, leaf 8565)],
  branch [(0, leaf 8566), (1, leaf 8567)],
  branch [(0, leaf 8568), (1, leaf 8562)],
  branch [(0, leaf 8569), (1, leaf 8562)],
  branch [(0, leaf 8570), (1, leaf 8571)],
  branch [(0, leaf 8557), (1, leaf 8558)],
  branch [(0, leaf 8559), (1, leaf 8560)],
  branch [(0, leaf 8566), (1, leaf 8567)],
  branch [(0, leaf 8572), (2, leaf 8573)],
  branch [(0, leaf 8574), (128, leaf 8575), (129, leaf 8576), (131, leaf 8086)],
  branch [(0, leaf 8577), (1, leaf 8578)],
  branch [(0, leaf 8579), (1, leaf 8580)],
  branch [(0, leaf 8581), (1, leaf 8582)],
  branch [(0, leaf 8583), (1, leaf 8584)],
  branch [(0, leaf 8585), (1, leaf 8586)],
  branch [(0, leaf 8587), (1, leaf 8586)],
  branch [(0, leaf 8588), (1, leaf 8589)],
  branch [(0, leaf 8579), (1, leaf 8580)],
  branch [(0, leaf 8590), (2, leaf 8591)],
  branch [(0, leaf 8127), (1, leaf 8592)],
  branch [(0, leaf 8593), (1, leaf 8594)],
  branch [(0, leaf 8595), (1, leaf 8596)],
  branch [(0, leaf 8597), (1, leaf 8598)],
  branch [(0, leaf 8599), (1, leaf 8600)],
  branch [(0, leaf 8601), (1, leaf 8602)],
  branch [(0, leaf 8597), (1, leaf 8598)],
  branch [(0, leaf 8603), (128, leaf 8604), (129, leaf 8605), (131, leaf 8065)],
  branch [(0, leaf 8606), (1, leaf 8607)],
  branch [(0, leaf 8606), (1, leaf 8607)],
  branch [(0, leaf 8608), (2, leaf 8609)],
  branch [(0, leaf 8610), (1, leaf 8611), (2, leaf 8612)],
  branch [(0, leaf 8606), (1, leaf 8607)],
  branch [(0, leaf 8613), (1, leaf 8614)],
  branch [(0, leaf 8615), (1, leaf 8616), (2, leaf 8617), (3, leaf 8618), (7, leaf 8619), (15, leaf
    8620)],
  branch [(0, leaf 8621), (1, leaf 8622)],
  branch [(0, leaf 8623), (1, leaf 8624), (2, leaf 8625), (3, leaf 8618), (7, leaf 8626), (15, leaf
    8627)],
  branch [(0, leaf 8628), (1, leaf 8629)],
  branch [(0, leaf 8615), (1, leaf 8616), (2, leaf 8617), (3, leaf 8618), (7, leaf 8630), (15, leaf
    8631)],
  branch [(0, leaf 8621), (1, leaf 8622)],
  branch [(0, leaf 8632), (1, leaf 8633)],
  branch [(0, leaf 8615), (1, leaf 8616), (2, leaf 8617), (3, leaf 8618), (7, leaf 8634), (23, leaf 8635),
    (55, leaf 8636), (119, leaf 8637), (247, branch [(0, leaf 2984), (1, leaf 2985)]), (255, leaf 8638)],
  branch [(0, leaf 8639), (128, branch [(0, leaf 2986), (1, leaf 2987)]), (129, leaf 8640), (130, leaf
    8641), (131, leaf 8642), (132, leaf 8643), (136, leaf 8644), (144, leaf 8645), (160, leaf 8646), (192,
    leaf 8647)],
  branch [(0, leaf 8648), (1, leaf 8649)],
  branch [(0, leaf 8650), (1, leaf 8651)],
  branch [(0, leaf 8652), (1, leaf 8653)],
  branch [(0, leaf 8652), (1, leaf 8653)],
  branch [(0, leaf 8654), (1, leaf 8655)],
  branch [(0, leaf 8654), (1, leaf 8656)],
  branch [(0, leaf 8657), (1, leaf 8658)],
  branch [(0, leaf 8652), (1, leaf 8653)],
  branch [(0, leaf 8652), (1, leaf 8653)],
  branch [(0, leaf 8654), (1, leaf 8655)],
  branch [(0, leaf 8654), (1, leaf 8656)],
  branch [(0, leaf 8657), (1, leaf 8658)],
  branch [(0, leaf 8654), (1, leaf 8659)],
  branch [(0, leaf 8657), (1, leaf 8658)],
  branch [(0, leaf 8657), (1, leaf 8660)],
  branch [(0, leaf 8661), (1, leaf 8649)],
  branch [(0, leaf 8650), (1, leaf 8651)],
  branch [(0, leaf 8652), (1, leaf 8653)],
  branch [(0, leaf 8654), (1, leaf 8655)],
  branch [(0, leaf 8648), (1, leaf 8649)],
  branch [(0, leaf 8650), (1, leaf 8651)],
  branch [(0, leaf 8652), (1, leaf 8653)],
  branch [(0, leaf 8654), (1, leaf 8655)],
  branch [(0, leaf 8652), (1, leaf 8653)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4608) (leaf 0))

private theorem checked4608_4612 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4612) :
    checkRoot i = true :=
  checkBlock_sound (start := 4608) (count := 4) rfl i hl hh
private theorem checked4612_4616 (i : Nat) (hl : 4612 ≤ i) (hh : i < 4616) :
    checkRoot i = true :=
  checkBlock_sound (start := 4612) (count := 4) rfl i hl hh
private theorem checked4608_4616 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4616) :
    checkRoot i = true :=
  replay_split checked4608_4612 checked4612_4616 i hl hh
private theorem checked4616_4620 (i : Nat) (hl : 4616 ≤ i) (hh : i < 4620) :
    checkRoot i = true :=
  checkBlock_sound (start := 4616) (count := 4) rfl i hl hh
private theorem checked4620_4624 (i : Nat) (hl : 4620 ≤ i) (hh : i < 4624) :
    checkRoot i = true :=
  checkBlock_sound (start := 4620) (count := 4) rfl i hl hh
private theorem checked4616_4624 (i : Nat) (hl : 4616 ≤ i) (hh : i < 4624) :
    checkRoot i = true :=
  replay_split checked4616_4620 checked4620_4624 i hl hh
private theorem checked4608_4624 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4624) :
    checkRoot i = true :=
  replay_split checked4608_4616 checked4616_4624 i hl hh
private theorem checked4624_4628 (i : Nat) (hl : 4624 ≤ i) (hh : i < 4628) :
    checkRoot i = true :=
  checkBlock_sound (start := 4624) (count := 4) rfl i hl hh
private theorem checked4628_4632 (i : Nat) (hl : 4628 ≤ i) (hh : i < 4632) :
    checkRoot i = true :=
  checkBlock_sound (start := 4628) (count := 4) rfl i hl hh
private theorem checked4624_4632 (i : Nat) (hl : 4624 ≤ i) (hh : i < 4632) :
    checkRoot i = true :=
  replay_split checked4624_4628 checked4628_4632 i hl hh
private theorem checked4632_4636 (i : Nat) (hl : 4632 ≤ i) (hh : i < 4636) :
    checkRoot i = true :=
  checkBlock_sound (start := 4632) (count := 4) rfl i hl hh
private theorem checked4636_4640 (i : Nat) (hl : 4636 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  checkBlock_sound (start := 4636) (count := 4) rfl i hl hh
private theorem checked4632_4640 (i : Nat) (hl : 4632 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  replay_split checked4632_4636 checked4636_4640 i hl hh
private theorem checked4624_4640 (i : Nat) (hl : 4624 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  replay_split checked4624_4632 checked4632_4640 i hl hh
private theorem checked4608_4640 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  replay_split checked4608_4624 checked4624_4640 i hl hh
private theorem checked4640_4644 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4644) :
    checkRoot i = true :=
  checkBlock_sound (start := 4640) (count := 4) rfl i hl hh
private theorem checked4644_4648 (i : Nat) (hl : 4644 ≤ i) (hh : i < 4648) :
    checkRoot i = true :=
  checkBlock_sound (start := 4644) (count := 4) rfl i hl hh
private theorem checked4640_4648 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4648) :
    checkRoot i = true :=
  replay_split checked4640_4644 checked4644_4648 i hl hh
private theorem checked4648_4652 (i : Nat) (hl : 4648 ≤ i) (hh : i < 4652) :
    checkRoot i = true :=
  checkBlock_sound (start := 4648) (count := 4) rfl i hl hh
private theorem checked4652_4656 (i : Nat) (hl : 4652 ≤ i) (hh : i < 4656) :
    checkRoot i = true :=
  checkBlock_sound (start := 4652) (count := 4) rfl i hl hh
private theorem checked4648_4656 (i : Nat) (hl : 4648 ≤ i) (hh : i < 4656) :
    checkRoot i = true :=
  replay_split checked4648_4652 checked4652_4656 i hl hh
private theorem checked4640_4656 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4656) :
    checkRoot i = true :=
  replay_split checked4640_4648 checked4648_4656 i hl hh
private theorem checked4656_4660 (i : Nat) (hl : 4656 ≤ i) (hh : i < 4660) :
    checkRoot i = true :=
  checkBlock_sound (start := 4656) (count := 4) rfl i hl hh
private theorem checked4660_4664 (i : Nat) (hl : 4660 ≤ i) (hh : i < 4664) :
    checkRoot i = true :=
  checkBlock_sound (start := 4660) (count := 4) rfl i hl hh
private theorem checked4656_4664 (i : Nat) (hl : 4656 ≤ i) (hh : i < 4664) :
    checkRoot i = true :=
  replay_split checked4656_4660 checked4660_4664 i hl hh
private theorem checked4664_4668 (i : Nat) (hl : 4664 ≤ i) (hh : i < 4668) :
    checkRoot i = true :=
  checkBlock_sound (start := 4664) (count := 4) rfl i hl hh
private theorem checked4668_4672 (i : Nat) (hl : 4668 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  checkBlock_sound (start := 4668) (count := 4) rfl i hl hh
private theorem checked4664_4672 (i : Nat) (hl : 4664 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4664_4668 checked4668_4672 i hl hh
private theorem checked4656_4672 (i : Nat) (hl : 4656 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4656_4664 checked4664_4672 i hl hh
private theorem checked4640_4672 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4640_4656 checked4656_4672 i hl hh
private theorem checked4608_4672 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4608_4640 checked4640_4672 i hl hh
private theorem checked4672_4676 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4676) :
    checkRoot i = true :=
  checkBlock_sound (start := 4672) (count := 4) rfl i hl hh
private theorem checked4676_4680 (i : Nat) (hl : 4676 ≤ i) (hh : i < 4680) :
    checkRoot i = true :=
  checkBlock_sound (start := 4676) (count := 4) rfl i hl hh
private theorem checked4672_4680 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4680) :
    checkRoot i = true :=
  replay_split checked4672_4676 checked4676_4680 i hl hh
private theorem checked4680_4684 (i : Nat) (hl : 4680 ≤ i) (hh : i < 4684) :
    checkRoot i = true :=
  checkBlock_sound (start := 4680) (count := 4) rfl i hl hh
private theorem checked4684_4688 (i : Nat) (hl : 4684 ≤ i) (hh : i < 4688) :
    checkRoot i = true :=
  checkBlock_sound (start := 4684) (count := 4) rfl i hl hh
private theorem checked4680_4688 (i : Nat) (hl : 4680 ≤ i) (hh : i < 4688) :
    checkRoot i = true :=
  replay_split checked4680_4684 checked4684_4688 i hl hh
private theorem checked4672_4688 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4688) :
    checkRoot i = true :=
  replay_split checked4672_4680 checked4680_4688 i hl hh
private theorem checked4688_4692 (i : Nat) (hl : 4688 ≤ i) (hh : i < 4692) :
    checkRoot i = true :=
  checkBlock_sound (start := 4688) (count := 4) rfl i hl hh
private theorem checked4692_4696 (i : Nat) (hl : 4692 ≤ i) (hh : i < 4696) :
    checkRoot i = true :=
  checkBlock_sound (start := 4692) (count := 4) rfl i hl hh
private theorem checked4688_4696 (i : Nat) (hl : 4688 ≤ i) (hh : i < 4696) :
    checkRoot i = true :=
  replay_split checked4688_4692 checked4692_4696 i hl hh
private theorem checked4696_4700 (i : Nat) (hl : 4696 ≤ i) (hh : i < 4700) :
    checkRoot i = true :=
  checkBlock_sound (start := 4696) (count := 4) rfl i hl hh
private theorem checked4700_4704 (i : Nat) (hl : 4700 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  checkBlock_sound (start := 4700) (count := 4) rfl i hl hh
private theorem checked4696_4704 (i : Nat) (hl : 4696 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  replay_split checked4696_4700 checked4700_4704 i hl hh
private theorem checked4688_4704 (i : Nat) (hl : 4688 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  replay_split checked4688_4696 checked4696_4704 i hl hh
private theorem checked4672_4704 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  replay_split checked4672_4688 checked4688_4704 i hl hh
private theorem checked4704_4708 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4708) :
    checkRoot i = true :=
  checkBlock_sound (start := 4704) (count := 4) rfl i hl hh
private theorem checked4708_4712 (i : Nat) (hl : 4708 ≤ i) (hh : i < 4712) :
    checkRoot i = true :=
  checkBlock_sound (start := 4708) (count := 4) rfl i hl hh
private theorem checked4704_4712 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4712) :
    checkRoot i = true :=
  replay_split checked4704_4708 checked4708_4712 i hl hh
private theorem checked4712_4716 (i : Nat) (hl : 4712 ≤ i) (hh : i < 4716) :
    checkRoot i = true :=
  checkBlock_sound (start := 4712) (count := 4) rfl i hl hh
private theorem checked4716_4720 (i : Nat) (hl : 4716 ≤ i) (hh : i < 4720) :
    checkRoot i = true :=
  checkBlock_sound (start := 4716) (count := 4) rfl i hl hh
private theorem checked4712_4720 (i : Nat) (hl : 4712 ≤ i) (hh : i < 4720) :
    checkRoot i = true :=
  replay_split checked4712_4716 checked4716_4720 i hl hh
private theorem checked4704_4720 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4720) :
    checkRoot i = true :=
  replay_split checked4704_4712 checked4712_4720 i hl hh
private theorem checked4720_4724 (i : Nat) (hl : 4720 ≤ i) (hh : i < 4724) :
    checkRoot i = true :=
  checkBlock_sound (start := 4720) (count := 4) rfl i hl hh
private theorem checked4724_4728 (i : Nat) (hl : 4724 ≤ i) (hh : i < 4728) :
    checkRoot i = true :=
  checkBlock_sound (start := 4724) (count := 4) rfl i hl hh
private theorem checked4720_4728 (i : Nat) (hl : 4720 ≤ i) (hh : i < 4728) :
    checkRoot i = true :=
  replay_split checked4720_4724 checked4724_4728 i hl hh
private theorem checked4728_4732 (i : Nat) (hl : 4728 ≤ i) (hh : i < 4732) :
    checkRoot i = true :=
  checkBlock_sound (start := 4728) (count := 4) rfl i hl hh
private theorem checked4732_4736 (i : Nat) (hl : 4732 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  checkBlock_sound (start := 4732) (count := 4) rfl i hl hh
private theorem checked4728_4736 (i : Nat) (hl : 4728 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4728_4732 checked4732_4736 i hl hh
private theorem checked4720_4736 (i : Nat) (hl : 4720 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4720_4728 checked4728_4736 i hl hh
private theorem checked4704_4736 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4704_4720 checked4720_4736 i hl hh
private theorem checked4672_4736 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4672_4704 checked4704_4736 i hl hh
private theorem checked4608_4736 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4608_4672 checked4672_4736 i hl hh

theorem covered (i : Nat) (hl : 4608 ≤ i)
    (hh : i < 4736) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4608_4736 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4608
