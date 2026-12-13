/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5376
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5376.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5376

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6412), (1, leaf 6413)],
  branch [(0, leaf 6414), (1, leaf 6415)],
  branch [(0, leaf 6416), (1, leaf 6417)],
  branch [(0, leaf 6418), (1, leaf 6417)],
  branch [(0, leaf 6419), (1, leaf 6420)],
  branch [(0, leaf 6421), (1, leaf 6422)],
  branch [(0, leaf 6423), (1, leaf 6424)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6421), (1, leaf 6422)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6427), (1, leaf 6428)],
  branch [(0, leaf 6423), (1, leaf 6424)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6429), (1, leaf 6430)],
  branch [(0, leaf 6427), (1, leaf 6431)],
  branch [(0, leaf 6432), (1, leaf 6433)],
  branch [(0, leaf 6419), (1, leaf 6420)],
  branch [(0, leaf 6421), (1, leaf 6422)],
  branch [(0, leaf 6423), (1, leaf 6424)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6434), (1, leaf 6435)],
  branch [(0, leaf 6421), (1, leaf 6422)],
  branch [(0, leaf 6423), (1, leaf 6424)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6423), (1, leaf 6424)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6436), (1, leaf 6437)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6438), (1, leaf 6433)],
  branch [(0, leaf 6419), (1, leaf 6420)],
  branch [(0, leaf 6421), (1, leaf 6422)],
  branch [(0, leaf 6423), (1, leaf 6424)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6439), (128, leaf 6440)],
  branch [(0, leaf 6441), (1, leaf 6442)],
  branch [(0, leaf 6443), (1, leaf 6444)],
  branch [(0, leaf 6445), (1, leaf 6446)],
  branch [(0, leaf 6447), (1, leaf 6442)],
  branch [(0, leaf 6448), (1, leaf 6449)],
  branch [(0, leaf 6450), (1, leaf 6442)],
  branch [(0, leaf 6451), (1, leaf 6452)],
  branch [(0, leaf 6453), (1, leaf 6454)],
  branch [(0, leaf 6455), (1, leaf 6444)],
  branch [(0, leaf 6451), (1, leaf 6452)],
  branch [(0, leaf 6456), (1, leaf 6457)],
  branch [(0, leaf 6458), (1, leaf 6442)],
  branch [(0, leaf 6451), (1, leaf 6452)],
  branch [(0, leaf 6456), (1, leaf 6457)],
  branch [(0, leaf 6459), (1, leaf 6442)],
  branch [(0, leaf 6450), (1, leaf 6442)],
  branch [(0, leaf 6460), (1, leaf 6454)],
  branch [(0, leaf 6456), (1, leaf 6457)],
  branch [(0, leaf 6459), (1, leaf 6442)],
  branch [(0, leaf 6461), (1, leaf 6454)],
  branch [(0, leaf 6462), (1, leaf 6463)],
  branch [(0, leaf 6464), (1, leaf 6465)],
  branch [(0, leaf 6466), (1, leaf 6465)],
  branch [(0, leaf 6443), (1, leaf 6444)],
  branch [(0, leaf 6445), (1, leaf 6446)],
  branch [(0, leaf 6467), (1, leaf 6457)],
  branch [(0, leaf 6447), (1, leaf 6442)],
  branch [(0, leaf 6443), (1, leaf 6444)],
  branch [(0, leaf 6447), (1, leaf 6442)],
  branch [(0, leaf 6455), (1, leaf 6444)],
  branch [(0, leaf 6450), (1, leaf 6442)],
  branch [(0, leaf 6451), (1, leaf 6452)],
  branch [(0, leaf 6456), (1, leaf 6457)],
  branch [(0, leaf 6459), (1, leaf 6442)],
  branch [(0, leaf 6468), (1, leaf 6442)],
  branch [(0, leaf 6453), (1, leaf 6454)],
  branch [(0, leaf 6469), (1, leaf 6465)],
  branch [(0, leaf 6443), (1, leaf 6444)],
  branch [(0, leaf 6447), (1, leaf 6442)],
  branch [(0, leaf 6470), (1, leaf 6471)],
  branch [(0, leaf 6472), (1, leaf 6473)],
  branch [(0, leaf 6474), (1, leaf 6475)],
  branch [(0, leaf 6476), (1, leaf 6465)],
  branch [(0, leaf 6477), (1, leaf 6478)],
  branch [(0, leaf 6470), (1, leaf 6471)],
  branch [(0, leaf 6472), (1, leaf 6473)],
  branch [(0, leaf 6479), (1, leaf 6480)],
  branch [(0, leaf 6474), (1, leaf 6481)],
  branch [(0, leaf 6482), (1, leaf 6483)],
  branch [(0, leaf 6484), (1, leaf 6485)],
  branch [(0, leaf 6486), (1, leaf 6487)],
  branch [(0, leaf 6488), (1, leaf 6489)],
  branch [(0, leaf 6479), (1, leaf 6483)],
  branch [(0, leaf 6474), (1, leaf 6430)],
  branch [(0, leaf 6490), (1, leaf 6465)],
  branch [(0, leaf 6476), (1, leaf 6465)],
  branch [(0, leaf 6477), (1, leaf 6478)],
  branch [(0, leaf 6491), (1, leaf 6492)],
  branch [(0, leaf 6470), (1, leaf 6471)],
  branch [(0, leaf 6472), (1, leaf 6473)],
  branch [(0, leaf 6479), (1, leaf 6480)],
  branch [(0, leaf 6474), (1, leaf 6481)],
  branch [(0, leaf 6493), (1, leaf 6465)],
  branch [(0, leaf 6476), (1, leaf 6465)],
  branch [(0, leaf 6477), (1, leaf 6478)],
  branch [(0, leaf 6494), (128, leaf 6495)],
  branch [(0, leaf 6496), (1, leaf 6497)],
  branch [(0, leaf 6496), (1, leaf 6497)],
  branch [(0, leaf 6498), (1, leaf 6499)],
  branch [(0, leaf 6500), (1, leaf 6433)],
  branch [(0, leaf 6501), (1, leaf 6502)],
  branch [(0, leaf 6496), (1, leaf 6497)],
  branch [(0, leaf 6498), (1, leaf 6499)],
  branch [(0, leaf 6503), (1, leaf 6504)],
  branch [(0, leaf 6505), (1, leaf 6506)],
  branch [(0, leaf 6496), (1, leaf 6497)],
  branch [(0, leaf 6507), (1, leaf 6433)],
  branch [(0, leaf 6505), (1, leaf 6506)],
  branch [(0, leaf 6508), (1, leaf 6465)],
  branch [(0, leaf 6509), (1, leaf 6510)],
  branch [(0, leaf 6511), (1, leaf 6512)],
  branch [(0, leaf 6513), (1, leaf 6514)],
  branch [(0, leaf 6515), (1, leaf 6465)],
  branch [(0, leaf 6508), (1, leaf 6465)],
  branch [(0, leaf 6511), (1, leaf 6512)],
  branch [(0, leaf 6516), (1, leaf 6517)],
  branch [(0, leaf 6518), (1, leaf 6465)],
  branch [(0, leaf 6519), (1, leaf 6442)],
  branch [(0, leaf 6519), (1, leaf 6442)],
  branch [(0, leaf 6519), (1, leaf 6442)],
  branch [(0, leaf 6520), (1, leaf 6521)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 5376) (leaf 0))

private theorem checked5376_5380 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5380) :
    checkRoot i = true :=
  checkBlock_sound (start := 5376) (count := 4) rfl i hl hh
private theorem checked5380_5384 (i : Nat) (hl : 5380 ≤ i) (hh : i < 5384) :
    checkRoot i = true :=
  checkBlock_sound (start := 5380) (count := 4) rfl i hl hh
private theorem checked5376_5384 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5384) :
    checkRoot i = true :=
  replay_split checked5376_5380 checked5380_5384 i hl hh
private theorem checked5384_5388 (i : Nat) (hl : 5384 ≤ i) (hh : i < 5388) :
    checkRoot i = true :=
  checkBlock_sound (start := 5384) (count := 4) rfl i hl hh
private theorem checked5388_5392 (i : Nat) (hl : 5388 ≤ i) (hh : i < 5392) :
    checkRoot i = true :=
  checkBlock_sound (start := 5388) (count := 4) rfl i hl hh
private theorem checked5384_5392 (i : Nat) (hl : 5384 ≤ i) (hh : i < 5392) :
    checkRoot i = true :=
  replay_split checked5384_5388 checked5388_5392 i hl hh
private theorem checked5376_5392 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5392) :
    checkRoot i = true :=
  replay_split checked5376_5384 checked5384_5392 i hl hh
private theorem checked5392_5396 (i : Nat) (hl : 5392 ≤ i) (hh : i < 5396) :
    checkRoot i = true :=
  checkBlock_sound (start := 5392) (count := 4) rfl i hl hh
private theorem checked5396_5400 (i : Nat) (hl : 5396 ≤ i) (hh : i < 5400) :
    checkRoot i = true :=
  checkBlock_sound (start := 5396) (count := 4) rfl i hl hh
private theorem checked5392_5400 (i : Nat) (hl : 5392 ≤ i) (hh : i < 5400) :
    checkRoot i = true :=
  replay_split checked5392_5396 checked5396_5400 i hl hh
private theorem checked5400_5404 (i : Nat) (hl : 5400 ≤ i) (hh : i < 5404) :
    checkRoot i = true :=
  checkBlock_sound (start := 5400) (count := 4) rfl i hl hh
private theorem checked5404_5408 (i : Nat) (hl : 5404 ≤ i) (hh : i < 5408) :
    checkRoot i = true :=
  checkBlock_sound (start := 5404) (count := 4) rfl i hl hh
private theorem checked5400_5408 (i : Nat) (hl : 5400 ≤ i) (hh : i < 5408) :
    checkRoot i = true :=
  replay_split checked5400_5404 checked5404_5408 i hl hh
private theorem checked5392_5408 (i : Nat) (hl : 5392 ≤ i) (hh : i < 5408) :
    checkRoot i = true :=
  replay_split checked5392_5400 checked5400_5408 i hl hh
private theorem checked5376_5408 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5408) :
    checkRoot i = true :=
  replay_split checked5376_5392 checked5392_5408 i hl hh
private theorem checked5408_5412 (i : Nat) (hl : 5408 ≤ i) (hh : i < 5412) :
    checkRoot i = true :=
  checkBlock_sound (start := 5408) (count := 4) rfl i hl hh
private theorem checked5412_5416 (i : Nat) (hl : 5412 ≤ i) (hh : i < 5416) :
    checkRoot i = true :=
  checkBlock_sound (start := 5412) (count := 4) rfl i hl hh
private theorem checked5408_5416 (i : Nat) (hl : 5408 ≤ i) (hh : i < 5416) :
    checkRoot i = true :=
  replay_split checked5408_5412 checked5412_5416 i hl hh
private theorem checked5416_5420 (i : Nat) (hl : 5416 ≤ i) (hh : i < 5420) :
    checkRoot i = true :=
  checkBlock_sound (start := 5416) (count := 4) rfl i hl hh
private theorem checked5420_5424 (i : Nat) (hl : 5420 ≤ i) (hh : i < 5424) :
    checkRoot i = true :=
  checkBlock_sound (start := 5420) (count := 4) rfl i hl hh
private theorem checked5416_5424 (i : Nat) (hl : 5416 ≤ i) (hh : i < 5424) :
    checkRoot i = true :=
  replay_split checked5416_5420 checked5420_5424 i hl hh
private theorem checked5408_5424 (i : Nat) (hl : 5408 ≤ i) (hh : i < 5424) :
    checkRoot i = true :=
  replay_split checked5408_5416 checked5416_5424 i hl hh
private theorem checked5424_5428 (i : Nat) (hl : 5424 ≤ i) (hh : i < 5428) :
    checkRoot i = true :=
  checkBlock_sound (start := 5424) (count := 4) rfl i hl hh
private theorem checked5428_5432 (i : Nat) (hl : 5428 ≤ i) (hh : i < 5432) :
    checkRoot i = true :=
  checkBlock_sound (start := 5428) (count := 4) rfl i hl hh
private theorem checked5424_5432 (i : Nat) (hl : 5424 ≤ i) (hh : i < 5432) :
    checkRoot i = true :=
  replay_split checked5424_5428 checked5428_5432 i hl hh
private theorem checked5432_5436 (i : Nat) (hl : 5432 ≤ i) (hh : i < 5436) :
    checkRoot i = true :=
  checkBlock_sound (start := 5432) (count := 4) rfl i hl hh
private theorem checked5436_5440 (i : Nat) (hl : 5436 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  checkBlock_sound (start := 5436) (count := 4) rfl i hl hh
private theorem checked5432_5440 (i : Nat) (hl : 5432 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  replay_split checked5432_5436 checked5436_5440 i hl hh
private theorem checked5424_5440 (i : Nat) (hl : 5424 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  replay_split checked5424_5432 checked5432_5440 i hl hh
private theorem checked5408_5440 (i : Nat) (hl : 5408 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  replay_split checked5408_5424 checked5424_5440 i hl hh
private theorem checked5376_5440 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  replay_split checked5376_5408 checked5408_5440 i hl hh
private theorem checked5440_5444 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5444) :
    checkRoot i = true :=
  checkBlock_sound (start := 5440) (count := 4) rfl i hl hh
private theorem checked5444_5448 (i : Nat) (hl : 5444 ≤ i) (hh : i < 5448) :
    checkRoot i = true :=
  checkBlock_sound (start := 5444) (count := 4) rfl i hl hh
private theorem checked5440_5448 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5448) :
    checkRoot i = true :=
  replay_split checked5440_5444 checked5444_5448 i hl hh
private theorem checked5448_5452 (i : Nat) (hl : 5448 ≤ i) (hh : i < 5452) :
    checkRoot i = true :=
  checkBlock_sound (start := 5448) (count := 4) rfl i hl hh
private theorem checked5452_5456 (i : Nat) (hl : 5452 ≤ i) (hh : i < 5456) :
    checkRoot i = true :=
  checkBlock_sound (start := 5452) (count := 4) rfl i hl hh
private theorem checked5448_5456 (i : Nat) (hl : 5448 ≤ i) (hh : i < 5456) :
    checkRoot i = true :=
  replay_split checked5448_5452 checked5452_5456 i hl hh
private theorem checked5440_5456 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5456) :
    checkRoot i = true :=
  replay_split checked5440_5448 checked5448_5456 i hl hh
private theorem checked5456_5460 (i : Nat) (hl : 5456 ≤ i) (hh : i < 5460) :
    checkRoot i = true :=
  checkBlock_sound (start := 5456) (count := 4) rfl i hl hh
private theorem checked5460_5464 (i : Nat) (hl : 5460 ≤ i) (hh : i < 5464) :
    checkRoot i = true :=
  checkBlock_sound (start := 5460) (count := 4) rfl i hl hh
private theorem checked5456_5464 (i : Nat) (hl : 5456 ≤ i) (hh : i < 5464) :
    checkRoot i = true :=
  replay_split checked5456_5460 checked5460_5464 i hl hh
private theorem checked5464_5468 (i : Nat) (hl : 5464 ≤ i) (hh : i < 5468) :
    checkRoot i = true :=
  checkBlock_sound (start := 5464) (count := 4) rfl i hl hh
private theorem checked5468_5472 (i : Nat) (hl : 5468 ≤ i) (hh : i < 5472) :
    checkRoot i = true :=
  checkBlock_sound (start := 5468) (count := 4) rfl i hl hh
private theorem checked5464_5472 (i : Nat) (hl : 5464 ≤ i) (hh : i < 5472) :
    checkRoot i = true :=
  replay_split checked5464_5468 checked5468_5472 i hl hh
private theorem checked5456_5472 (i : Nat) (hl : 5456 ≤ i) (hh : i < 5472) :
    checkRoot i = true :=
  replay_split checked5456_5464 checked5464_5472 i hl hh
private theorem checked5440_5472 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5472) :
    checkRoot i = true :=
  replay_split checked5440_5456 checked5456_5472 i hl hh
private theorem checked5472_5476 (i : Nat) (hl : 5472 ≤ i) (hh : i < 5476) :
    checkRoot i = true :=
  checkBlock_sound (start := 5472) (count := 4) rfl i hl hh
private theorem checked5476_5480 (i : Nat) (hl : 5476 ≤ i) (hh : i < 5480) :
    checkRoot i = true :=
  checkBlock_sound (start := 5476) (count := 4) rfl i hl hh
private theorem checked5472_5480 (i : Nat) (hl : 5472 ≤ i) (hh : i < 5480) :
    checkRoot i = true :=
  replay_split checked5472_5476 checked5476_5480 i hl hh
private theorem checked5480_5484 (i : Nat) (hl : 5480 ≤ i) (hh : i < 5484) :
    checkRoot i = true :=
  checkBlock_sound (start := 5480) (count := 4) rfl i hl hh
private theorem checked5484_5488 (i : Nat) (hl : 5484 ≤ i) (hh : i < 5488) :
    checkRoot i = true :=
  checkBlock_sound (start := 5484) (count := 4) rfl i hl hh
private theorem checked5480_5488 (i : Nat) (hl : 5480 ≤ i) (hh : i < 5488) :
    checkRoot i = true :=
  replay_split checked5480_5484 checked5484_5488 i hl hh
private theorem checked5472_5488 (i : Nat) (hl : 5472 ≤ i) (hh : i < 5488) :
    checkRoot i = true :=
  replay_split checked5472_5480 checked5480_5488 i hl hh
private theorem checked5488_5492 (i : Nat) (hl : 5488 ≤ i) (hh : i < 5492) :
    checkRoot i = true :=
  checkBlock_sound (start := 5488) (count := 4) rfl i hl hh
private theorem checked5492_5496 (i : Nat) (hl : 5492 ≤ i) (hh : i < 5496) :
    checkRoot i = true :=
  checkBlock_sound (start := 5492) (count := 4) rfl i hl hh
private theorem checked5488_5496 (i : Nat) (hl : 5488 ≤ i) (hh : i < 5496) :
    checkRoot i = true :=
  replay_split checked5488_5492 checked5492_5496 i hl hh
private theorem checked5496_5500 (i : Nat) (hl : 5496 ≤ i) (hh : i < 5500) :
    checkRoot i = true :=
  checkBlock_sound (start := 5496) (count := 4) rfl i hl hh
private theorem checked5500_5504 (i : Nat) (hl : 5500 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  checkBlock_sound (start := 5500) (count := 4) rfl i hl hh
private theorem checked5496_5504 (i : Nat) (hl : 5496 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5496_5500 checked5500_5504 i hl hh
private theorem checked5488_5504 (i : Nat) (hl : 5488 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5488_5496 checked5496_5504 i hl hh
private theorem checked5472_5504 (i : Nat) (hl : 5472 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5472_5488 checked5488_5504 i hl hh
private theorem checked5440_5504 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5440_5472 checked5472_5504 i hl hh
private theorem checked5376_5504 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5376_5440 checked5440_5504 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5376 ≤ i)
    (hh : i < 5504) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5376_5504 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5376
