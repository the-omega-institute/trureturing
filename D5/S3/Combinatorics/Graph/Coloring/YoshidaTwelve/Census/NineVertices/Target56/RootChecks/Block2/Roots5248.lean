/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5248
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5248.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5248

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 9114), (1, leaf 9115)],
  branch [(0, leaf 9116), (1, leaf 9117)],
  branch [(0, leaf 9112), (1, leaf 9113)],
  branch [(0, leaf 9118), (1, leaf 9119)],
  branch [(0, leaf 9114), (1, leaf 9115)],
  branch [(0, leaf 9120), (1, leaf 9111)],
  branch [(0, leaf 9110), (1, leaf 9111)],
  branch [(0, leaf 9112), (1, leaf 9113)],
  branch [(0, leaf 9110), (1, leaf 9111)],
  branch [(0, leaf 9112), (1, leaf 9113)],
  branch [(0, leaf 9118), (1, leaf 9119)],
  branch [(0, leaf 8992), (1, leaf 9111)],
  branch [(0, leaf 9110), (1, leaf 9111)],
  branch [(0, leaf 9121), (128, leaf 9122), (129, leaf 9111)],
  branch [(0, leaf 9123), (1, leaf 8928)],
  branch [(0, leaf 9124), (1, leaf 8930)],
  branch [(0, leaf 9125), (1, leaf 9126), (3, leaf 8903)],
  branch [(0, leaf 8904), (1, leaf 8905)],
  branch [(0, leaf 9127), (1, leaf 8907)],
  branch [(0, leaf 8931), (1, leaf 8909)],
  branch [(0, leaf 9128), (1, leaf 8933)],
  branch [(0, leaf 9123), (1, leaf 8928)],
  branch [(0, leaf 8969), (1, leaf 8970)],
  branch [(0, leaf 8971), (1, leaf 8972)],
  branch [(0, leaf 8965), (1, leaf 8966)],
  branch [(0, leaf 8974), (1, leaf 8975)],
  branch [(0, leaf 9016), (1, leaf 9017)],
  branch [(0, leaf 9001), (1, leaf 9002)],
  branch [(0, leaf 9003), (1, leaf 9129), (3, leaf 9005)],
  branch [(0, leaf 9019), (1, leaf 9020)],
  branch [(0, leaf 9130), (1, leaf 9131)],
  branch [(0, leaf 9132), (1, leaf 9131)],
  branch [(0, leaf 9133), (1, leaf 9134)],
  branch [(0, leaf 9135), (1, leaf 9136)],
  branch [(0, leaf 9137), (1, leaf 9138)],
  branch [(0, leaf 9130), (1, leaf 9131)],
  branch [(0, leaf 9139), (2, leaf 9140)],
  branch [(0, leaf 9141), (1, leaf 9142)],
  branch [(0, leaf 9143), (1, leaf 9144)],
  branch [(0, leaf 9096), (1, leaf 9145), (3, leaf 9146)],
  branch [(0, leaf 9147), (1, leaf 9148)],
  branch [(0, leaf 9096), (1, leaf 8933)],
  branch [(0, leaf 9149), (1, leaf 9150)],
  branch [(0, leaf 9151), (1, leaf 9152)],
  branch [(0, leaf 9153), (1, leaf 9154)],
  branch [(0, leaf 9155), (1, leaf 9156)],
  branch [(0, leaf 9157), (1, leaf 9158)],
  branch [(0, leaf 9155), (1, leaf 9156)],
  branch [(0, leaf 9157), (1, leaf 9158)],
  branch [(0, leaf 9159), (1, leaf 9152)],
  branch [(0, leaf 9155), (1, leaf 9156)],
  branch [(0, leaf 9160), (1, leaf 9161)],
  branch [(0, leaf 9153), (1, leaf 9154)],
  branch [(0, leaf 9155), (1, leaf 9156)],
  branch [(0, leaf 9157), (1, leaf 9158)],
  branch [(0, leaf 9153), (1, leaf 9154)],
  branch [(0, leaf 9155), (1, leaf 9156)],
  branch [(0, leaf 9159), (1, leaf 9152)],
  branch [(0, leaf 9162), (1, leaf 9163)],
  branch [(0, leaf 9160), (1, leaf 9161)],
  branch [(0, leaf 9153), (1, leaf 9154)],
  branch [(0, leaf 9162), (1, leaf 9163)],
  branch [(0, leaf 9164), (1, leaf 9165)],
  branch [(0, leaf 9166), (1, leaf 9167), (3, leaf 9168), (7, leaf 9169)],
  branch [(0, leaf 9170), (1, leaf 9171), (3, leaf 9172)],
  branch [(0, leaf 9173), (1, leaf 9174)],
  branch [(0, leaf 9175), (1, leaf 9176), (3, leaf 9177), (7, leaf 9169)],
  branch [(0, leaf 9178), (1, leaf 9179)],
  branch [(0, leaf 9180), (1, leaf 9181)],
  branch [(0, leaf 9182), (1, leaf 9183)],
  branch [(0, leaf 9180), (1, leaf 9181)],
  branch [(0, leaf 9184), (1, leaf 9185), (3, leaf 9186), (7, leaf 9187)],
  branch [(0, leaf 9182), (1, leaf 9183)],
  branch [(0, leaf 9188), (1, leaf 9189)],
  branch [(0, leaf 9188), (1, leaf 9189)],
  branch [(0, leaf 9190), (1, leaf 9191), (3, leaf 9192), (7, leaf 9193)],
  branch [(0, leaf 9194), (1, leaf 9195)],
  branch [(0, leaf 9180), (1, leaf 9181)],
  branch [(0, leaf 9180), (1, leaf 9181)],
  branch [(0, leaf 9180), (1, leaf 9181)],
  branch [(0, leaf 9184), (1, leaf 9185), (3, leaf 9186), (7, leaf 9187)],
  branch [(0, leaf 9182), (1, leaf 9183)],
  branch [(0, leaf 9188), (1, leaf 9189)],
  branch [(0, leaf 9180), (1, leaf 9181)],
  branch [(0, leaf 9196), (1, leaf 9197)],
  branch [(0, leaf 9198), (1, leaf 9199)],
  branch [(0, leaf 9200), (1, leaf 9201)],
  branch [(0, leaf 9198), (1, leaf 9199)],
  branch [(0, leaf 9200), (1, leaf 9201)],
  branch [(0, leaf 9198), (1, leaf 9199)],
  branch [(0, leaf 9200), (1, leaf 9201)],
  branch [(0, leaf 9202), (1, leaf 9203)],
  branch [(0, leaf 9204), (1, leaf 9205)],
  branch [(0, leaf 9206), (1, leaf 9207)],
  branch [(0, leaf 9206), (1, leaf 9207)],
  branch [(0, leaf 9206), (1, leaf 9207)],
  branch [(0, leaf 9198), (1, leaf 9199)],
  branch [(0, leaf 9200), (1, leaf 9201)],
  branch [(0, leaf 9206), (1, leaf 9207)],
  branch [(0, leaf 9208), (1, leaf 9209), (3, leaf 9210), (7, leaf 9211)],
  branch [(0, leaf 9212), (1, leaf 9213)],
  branch [(0, leaf 9208), (1, leaf 9209), (3, leaf 9210), (7, leaf 9211)],
  branch [(0, leaf 9214), (1, leaf 9215), (3, leaf 9216), (7, leaf 9217)],
  branch [(0, leaf 9218), (1, leaf 9219)],
  branch [(0, leaf 9220), (1, leaf 9213)],
  branch [(0, leaf 9221), (1, leaf 9222)],
  branch [(0, leaf 9223), (1, leaf 9224)],
  branch [(0, leaf 9155), (1, leaf 9225)],
  branch [(0, leaf 9157), (1, leaf 9158)],
  branch [(0, leaf 9155), (1, leaf 9225)],
  branch [(0, leaf 9160), (1, leaf 9226)],
  branch [(0, leaf 9223), (1, leaf 9224)],
  branch [(0, leaf 9155), (1, leaf 9225)],
  branch [(0, leaf 9162), (1, leaf 9227)],
  branch [(0, leaf 9160), (1, leaf 9226)],
  branch [(0, leaf 9228), (1, leaf 9229)],
  branch [(0, leaf 9230), (1, leaf 9231)],
  branch [(0, leaf 9232), (1, leaf 9233)],
  branch [(0, leaf 9232), (1, leaf 9233)],
  branch [(0, leaf 9232), (1, leaf 9233)],
  branch [(0, leaf 9234), (1, leaf 9235)],
  branch [(0, leaf 9236), (1, leaf 9237)],
  branch [(0, leaf 9228), (1, leaf 9229)],
  branch [(0, leaf 9232), (1, leaf 9233)],
  branch [(0, leaf 9238), (1, leaf 9239)],
  branch [(0, leaf 9240), (1, leaf 9239)],
  branch [(0, leaf 9241), (1, leaf 9242)],
  branch [(0, leaf 9243), (1, leaf 9239)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 5248) (leaf 0))

private theorem checked5248_5252 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5252) :
    checkRoot i = true :=
  checkBlock_sound (start := 5248) (count := 4) rfl i hl hh
private theorem checked5252_5256 (i : Nat) (hl : 5252 ≤ i) (hh : i < 5256) :
    checkRoot i = true :=
  checkBlock_sound (start := 5252) (count := 4) rfl i hl hh
private theorem checked5248_5256 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5256) :
    checkRoot i = true :=
  replay_split checked5248_5252 checked5252_5256 i hl hh
private theorem checked5256_5260 (i : Nat) (hl : 5256 ≤ i) (hh : i < 5260) :
    checkRoot i = true :=
  checkBlock_sound (start := 5256) (count := 4) rfl i hl hh
private theorem checked5260_5264 (i : Nat) (hl : 5260 ≤ i) (hh : i < 5264) :
    checkRoot i = true :=
  checkBlock_sound (start := 5260) (count := 4) rfl i hl hh
private theorem checked5256_5264 (i : Nat) (hl : 5256 ≤ i) (hh : i < 5264) :
    checkRoot i = true :=
  replay_split checked5256_5260 checked5260_5264 i hl hh
private theorem checked5248_5264 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5264) :
    checkRoot i = true :=
  replay_split checked5248_5256 checked5256_5264 i hl hh
private theorem checked5264_5268 (i : Nat) (hl : 5264 ≤ i) (hh : i < 5268) :
    checkRoot i = true :=
  checkBlock_sound (start := 5264) (count := 4) rfl i hl hh
private theorem checked5268_5272 (i : Nat) (hl : 5268 ≤ i) (hh : i < 5272) :
    checkRoot i = true :=
  checkBlock_sound (start := 5268) (count := 4) rfl i hl hh
private theorem checked5264_5272 (i : Nat) (hl : 5264 ≤ i) (hh : i < 5272) :
    checkRoot i = true :=
  replay_split checked5264_5268 checked5268_5272 i hl hh
private theorem checked5272_5276 (i : Nat) (hl : 5272 ≤ i) (hh : i < 5276) :
    checkRoot i = true :=
  checkBlock_sound (start := 5272) (count := 4) rfl i hl hh
private theorem checked5276_5280 (i : Nat) (hl : 5276 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  checkBlock_sound (start := 5276) (count := 4) rfl i hl hh
private theorem checked5272_5280 (i : Nat) (hl : 5272 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  replay_split checked5272_5276 checked5276_5280 i hl hh
private theorem checked5264_5280 (i : Nat) (hl : 5264 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  replay_split checked5264_5272 checked5272_5280 i hl hh
private theorem checked5248_5280 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  replay_split checked5248_5264 checked5264_5280 i hl hh
private theorem checked5280_5284 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5284) :
    checkRoot i = true :=
  checkBlock_sound (start := 5280) (count := 4) rfl i hl hh
private theorem checked5284_5288 (i : Nat) (hl : 5284 ≤ i) (hh : i < 5288) :
    checkRoot i = true :=
  checkBlock_sound (start := 5284) (count := 4) rfl i hl hh
private theorem checked5280_5288 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5288) :
    checkRoot i = true :=
  replay_split checked5280_5284 checked5284_5288 i hl hh
private theorem checked5288_5292 (i : Nat) (hl : 5288 ≤ i) (hh : i < 5292) :
    checkRoot i = true :=
  checkBlock_sound (start := 5288) (count := 4) rfl i hl hh
private theorem checked5292_5296 (i : Nat) (hl : 5292 ≤ i) (hh : i < 5296) :
    checkRoot i = true :=
  checkBlock_sound (start := 5292) (count := 4) rfl i hl hh
private theorem checked5288_5296 (i : Nat) (hl : 5288 ≤ i) (hh : i < 5296) :
    checkRoot i = true :=
  replay_split checked5288_5292 checked5292_5296 i hl hh
private theorem checked5280_5296 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5296) :
    checkRoot i = true :=
  replay_split checked5280_5288 checked5288_5296 i hl hh
private theorem checked5296_5300 (i : Nat) (hl : 5296 ≤ i) (hh : i < 5300) :
    checkRoot i = true :=
  checkBlock_sound (start := 5296) (count := 4) rfl i hl hh
private theorem checked5300_5304 (i : Nat) (hl : 5300 ≤ i) (hh : i < 5304) :
    checkRoot i = true :=
  checkBlock_sound (start := 5300) (count := 4) rfl i hl hh
private theorem checked5296_5304 (i : Nat) (hl : 5296 ≤ i) (hh : i < 5304) :
    checkRoot i = true :=
  replay_split checked5296_5300 checked5300_5304 i hl hh
private theorem checked5304_5308 (i : Nat) (hl : 5304 ≤ i) (hh : i < 5308) :
    checkRoot i = true :=
  checkBlock_sound (start := 5304) (count := 4) rfl i hl hh
private theorem checked5308_5312 (i : Nat) (hl : 5308 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  checkBlock_sound (start := 5308) (count := 4) rfl i hl hh
private theorem checked5304_5312 (i : Nat) (hl : 5304 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5304_5308 checked5308_5312 i hl hh
private theorem checked5296_5312 (i : Nat) (hl : 5296 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5296_5304 checked5304_5312 i hl hh
private theorem checked5280_5312 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5280_5296 checked5296_5312 i hl hh
private theorem checked5248_5312 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5248_5280 checked5280_5312 i hl hh
private theorem checked5312_5316 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5316) :
    checkRoot i = true :=
  checkBlock_sound (start := 5312) (count := 4) rfl i hl hh
private theorem checked5316_5320 (i : Nat) (hl : 5316 ≤ i) (hh : i < 5320) :
    checkRoot i = true :=
  checkBlock_sound (start := 5316) (count := 4) rfl i hl hh
private theorem checked5312_5320 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5320) :
    checkRoot i = true :=
  replay_split checked5312_5316 checked5316_5320 i hl hh
private theorem checked5320_5324 (i : Nat) (hl : 5320 ≤ i) (hh : i < 5324) :
    checkRoot i = true :=
  checkBlock_sound (start := 5320) (count := 4) rfl i hl hh
private theorem checked5324_5328 (i : Nat) (hl : 5324 ≤ i) (hh : i < 5328) :
    checkRoot i = true :=
  checkBlock_sound (start := 5324) (count := 4) rfl i hl hh
private theorem checked5320_5328 (i : Nat) (hl : 5320 ≤ i) (hh : i < 5328) :
    checkRoot i = true :=
  replay_split checked5320_5324 checked5324_5328 i hl hh
private theorem checked5312_5328 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5328) :
    checkRoot i = true :=
  replay_split checked5312_5320 checked5320_5328 i hl hh
private theorem checked5328_5332 (i : Nat) (hl : 5328 ≤ i) (hh : i < 5332) :
    checkRoot i = true :=
  checkBlock_sound (start := 5328) (count := 4) rfl i hl hh
private theorem checked5332_5336 (i : Nat) (hl : 5332 ≤ i) (hh : i < 5336) :
    checkRoot i = true :=
  checkBlock_sound (start := 5332) (count := 4) rfl i hl hh
private theorem checked5328_5336 (i : Nat) (hl : 5328 ≤ i) (hh : i < 5336) :
    checkRoot i = true :=
  replay_split checked5328_5332 checked5332_5336 i hl hh
private theorem checked5336_5340 (i : Nat) (hl : 5336 ≤ i) (hh : i < 5340) :
    checkRoot i = true :=
  checkBlock_sound (start := 5336) (count := 4) rfl i hl hh
private theorem checked5340_5344 (i : Nat) (hl : 5340 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  checkBlock_sound (start := 5340) (count := 4) rfl i hl hh
private theorem checked5336_5344 (i : Nat) (hl : 5336 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  replay_split checked5336_5340 checked5340_5344 i hl hh
private theorem checked5328_5344 (i : Nat) (hl : 5328 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  replay_split checked5328_5336 checked5336_5344 i hl hh
private theorem checked5312_5344 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  replay_split checked5312_5328 checked5328_5344 i hl hh
private theorem checked5344_5348 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5348) :
    checkRoot i = true :=
  checkBlock_sound (start := 5344) (count := 4) rfl i hl hh
private theorem checked5348_5352 (i : Nat) (hl : 5348 ≤ i) (hh : i < 5352) :
    checkRoot i = true :=
  checkBlock_sound (start := 5348) (count := 4) rfl i hl hh
private theorem checked5344_5352 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5352) :
    checkRoot i = true :=
  replay_split checked5344_5348 checked5348_5352 i hl hh
private theorem checked5352_5356 (i : Nat) (hl : 5352 ≤ i) (hh : i < 5356) :
    checkRoot i = true :=
  checkBlock_sound (start := 5352) (count := 4) rfl i hl hh
private theorem checked5356_5360 (i : Nat) (hl : 5356 ≤ i) (hh : i < 5360) :
    checkRoot i = true :=
  checkBlock_sound (start := 5356) (count := 4) rfl i hl hh
private theorem checked5352_5360 (i : Nat) (hl : 5352 ≤ i) (hh : i < 5360) :
    checkRoot i = true :=
  replay_split checked5352_5356 checked5356_5360 i hl hh
private theorem checked5344_5360 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5360) :
    checkRoot i = true :=
  replay_split checked5344_5352 checked5352_5360 i hl hh
private theorem checked5360_5364 (i : Nat) (hl : 5360 ≤ i) (hh : i < 5364) :
    checkRoot i = true :=
  checkBlock_sound (start := 5360) (count := 4) rfl i hl hh
private theorem checked5364_5368 (i : Nat) (hl : 5364 ≤ i) (hh : i < 5368) :
    checkRoot i = true :=
  checkBlock_sound (start := 5364) (count := 4) rfl i hl hh
private theorem checked5360_5368 (i : Nat) (hl : 5360 ≤ i) (hh : i < 5368) :
    checkRoot i = true :=
  replay_split checked5360_5364 checked5364_5368 i hl hh
private theorem checked5368_5372 (i : Nat) (hl : 5368 ≤ i) (hh : i < 5372) :
    checkRoot i = true :=
  checkBlock_sound (start := 5368) (count := 4) rfl i hl hh
private theorem checked5372_5376 (i : Nat) (hl : 5372 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  checkBlock_sound (start := 5372) (count := 4) rfl i hl hh
private theorem checked5368_5376 (i : Nat) (hl : 5368 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5368_5372 checked5372_5376 i hl hh
private theorem checked5360_5376 (i : Nat) (hl : 5360 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5360_5368 checked5368_5376 i hl hh
private theorem checked5344_5376 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5344_5360 checked5360_5376 i hl hh
private theorem checked5312_5376 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5312_5344 checked5344_5376 i hl hh
private theorem checked5248_5376 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5248_5312 checked5312_5376 i hl hh

theorem covered (i : Nat) (hl : 5248 ≤ i)
    (hh : i < 5376) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked5248_5376 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5248
