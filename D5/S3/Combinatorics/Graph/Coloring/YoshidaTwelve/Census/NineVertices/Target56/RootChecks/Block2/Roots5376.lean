/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5376
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5376.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5376

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 9244), (1, leaf 9245)],
  branch [(0, leaf 9246), (1, leaf 9247)],
  branch [(0, leaf 9248), (1, leaf 9249)],
  branch [(0, leaf 9250), (1, leaf 9251)],
  branch [(0, leaf 9252), (1, leaf 9253)],
  branch [(0, leaf 9254), (1, leaf 9255)],
  branch [(0, leaf 9256), (1, leaf 9257)],
  branch [(0, leaf 9258), (1, leaf 9259)],
  branch [(0, leaf 9254), (1, leaf 9255)],
  branch [(0, leaf 9258), (1, leaf 9259)],
  branch [(0, leaf 9258), (1, leaf 9260)],
  branch [(0, leaf 9261), (1, leaf 9262)],
  branch [(0, leaf 9256), (1, leaf 9257)],
  branch [(0, leaf 9258), (1, leaf 9259)],
  branch [(0, leaf 9258), (1, leaf 9260)],
  branch [(0, leaf 9258), (1, leaf 9263)],
  branch [(0, leaf 9264), (1, leaf 9265)],
  branch [(0, leaf 9261), (1, leaf 9262)],
  branch [(0, leaf 9266), (1, leaf 9267)],
  branch [(0, leaf 9252), (1, leaf 9253)],
  branch [(0, leaf 9254), (1, leaf 9255)],
  branch [(0, leaf 9256), (1, leaf 9257)],
  branch [(0, leaf 9258), (1, leaf 9259)],
  branch [(0, leaf 9268), (1, leaf 9262)],
  branch [(0, leaf 9254), (1, leaf 9255)],
  branch [(0, leaf 9256), (1, leaf 9257)],
  branch [(0, leaf 9258), (1, leaf 9259)],
  branch [(0, leaf 9256), (1, leaf 9257)],
  branch [(0, leaf 9258), (1, leaf 9259)],
  branch [(0, leaf 9269), (1, leaf 9262)],
  branch [(0, leaf 9258), (1, leaf 9260)],
  branch [(0, leaf 9270), (1, leaf 9267)],
  branch [(0, leaf 9252), (1, leaf 9253)],
  branch [(0, leaf 9254), (1, leaf 9255)],
  branch [(0, leaf 9256), (1, leaf 9257)],
  branch [(0, leaf 9258), (1, leaf 9259)],
  branch [(0, leaf 9271), (128, leaf 9272), (129, leaf 9267)],
  branch [(0, leaf 9273), (1, leaf 9274)],
  branch [(0, leaf 9275), (1, leaf 9276)],
  branch [(0, leaf 9277), (1, leaf 9278)],
  branch [(0, leaf 9279), (1, leaf 9274)],
  branch [(0, leaf 9277), (1, leaf 9278)],
  branch [(0, leaf 9280), (1, leaf 9274)],
  branch [(0, leaf 9277), (1, leaf 9278)],
  branch [(0, leaf 9281), (1, leaf 9282)],
  branch [(0, leaf 9275), (1, leaf 9276)],
  branch [(0, leaf 9277), (1, leaf 9278)],
  branch [(0, leaf 9283), (1, leaf 9284)],
  branch [(0, leaf 9273), (1, leaf 9274)],
  branch [(0, leaf 9277), (1, leaf 9278)],
  branch [(0, leaf 9283), (1, leaf 9284)],
  branch [(0, leaf 9285), (1, leaf 9274)],
  branch [(0, leaf 9273), (1, leaf 9274)],
  branch [(0, leaf 9281), (1, leaf 9282)],
  branch [(0, leaf 9283), (1, leaf 9286)],
  branch [(0, leaf 9273), (1, leaf 9274)],
  branch [(0, leaf 9281), (1, leaf 9282)],
  branch [(0, leaf 9281), (1, leaf 9287)],
  branch [(0, leaf 9288), (1, leaf 9289)],
  branch [(0, leaf 9290), (1, leaf 9291)],
  branch [(0, leaf 9275), (1, leaf 9276)],
  branch [(0, leaf 9277), (1, leaf 9278)],
  branch [(0, leaf 9283), (1, leaf 9284)],
  branch [(0, leaf 9292), (1, leaf 9274)],
  branch [(0, leaf 9275), (1, leaf 9276)],
  branch [(0, leaf 9279), (1, leaf 9274)],
  branch [(0, leaf 9275), (1, leaf 9276)],
  branch [(0, leaf 9280), (1, leaf 9274)],
  branch [(0, leaf 9277), (1, leaf 9278)],
  branch [(0, leaf 9283), (1, leaf 9284)],
  branch [(0, leaf 9285), (1, leaf 9274)],
  branch [(0, leaf 9273), (1, leaf 9274)],
  branch [(0, leaf 9281), (1, leaf 9282)],
  branch [(0, leaf 9293), (1, leaf 9294)],
  branch [(0, leaf 9275), (1, leaf 9276)],
  branch [(0, leaf 9295), (2, leaf 9296)],
  branch [(0, leaf 9297), (1, leaf 9298)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9301), (1, leaf 9302)],
  branch [(0, leaf 9303), (1, leaf 9304)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9297), (1, leaf 9298)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9305), (1, leaf 9306)],
  branch [(0, leaf 9301), (1, leaf 9302)],
  branch [(0, leaf 9305), (1, leaf 9307)],
  branch [(0, leaf 9308), (1, leaf 9309)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9305), (1, leaf 9306)],
  branch [(0, leaf 9305), (1, leaf 9307)],
  branch [(0, leaf 9310), (1, leaf 9302)],
  branch [(0, leaf 9311), (1, leaf 9304)],
  branch [(0, leaf 9303), (1, leaf 9304)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9305), (1, leaf 9306)],
  branch [(0, leaf 9297), (1, leaf 9298)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9305), (1, leaf 9306)],
  branch [(0, leaf 9301), (1, leaf 9302)],
  branch [(0, leaf 9312), (1, leaf 9304)],
  branch [(0, leaf 9303), (1, leaf 9304)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9313), (128, leaf 9314), (129, leaf 9304)],
  branch [(0, leaf 9254), (1, leaf 9315)],
  branch [(0, leaf 9254), (1, leaf 9315)],
  branch [(0, leaf 9316), (1, leaf 9317)],
  branch [(0, leaf 9318), (1, leaf 9319)],
  branch [(0, leaf 9320), (1, leaf 9321)],
  branch [(0, leaf 9254), (1, leaf 9315)],
  branch [(0, leaf 9316), (1, leaf 9317)],
  branch [(0, leaf 9322), (1, leaf 9323)],
  branch [(0, leaf 9324), (1, leaf 9325)],
  branch [(0, leaf 9254), (1, leaf 9315)],
  branch [(0, leaf 9326), (1, leaf 9319)],
  branch [(0, leaf 9327), (2, leaf 9328)],
  branch [(0, leaf 9329), (1, leaf 9330)],
  branch [(0, leaf 9331), (1, leaf 9332)],
  branch [(0, leaf 9333), (1, leaf 9334)],
  branch [(0, leaf 9335), (1, leaf 9336)],
  branch [(0, leaf 9337), (1, leaf 9338)],
  branch [(0, leaf 9329), (1, leaf 9330)],
  branch [(0, leaf 9333), (1, leaf 9334)],
  branch [(0, leaf 9339), (1, leaf 9340)],
  branch [(0, leaf 9341), (1, leaf 9342)],
  branch [(0, leaf 9279), (1, leaf 9343)],
  branch [(0, leaf 9344), (1, leaf 9343)],
  branch [(0, leaf 9345), (1, leaf 9343)],
  branch [(0, leaf 9346), (1, leaf 9347)]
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

theorem covered (i : Nat) (hl : 5376 ≤ i)
    (hh : i < 5504) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked5376_5504 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5376
