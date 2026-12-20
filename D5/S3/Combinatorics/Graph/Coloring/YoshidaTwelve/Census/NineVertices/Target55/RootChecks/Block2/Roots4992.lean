/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4992
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4992.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4992

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5191), (1, leaf 5192)],
  branch [(0, leaf 5197), (1, leaf 5198)],
  branch [(0, leaf 5191), (1, leaf 5199)],
  branch [(0, leaf 5203), (1, leaf 5199)],
  branch [(0, leaf 5193), (1, leaf 5204)],
  branch [(0, leaf 5195), (1, leaf 5201)],
  branch [(0, leaf 5197), (1, leaf 5202)],
  branch [(0, leaf 5191), (1, leaf 5205)],
  branch [(0, leaf 5191), (1, leaf 5199)],
  branch [(0, leaf 5203), (1, leaf 5199)],
  branch [(0, leaf 5203), (1, leaf 5192)],
  branch [(0, leaf 5203), (1, leaf 5199)],
  branch [(0, leaf 5206), (1, leaf 5207)],
  branch [(0, leaf 5208), (1, leaf 5209)],
  branch [(0, leaf 5193), (1, leaf 5194)],
  branch [(0, leaf 5195), (1, leaf 5196)],
  branch [(0, leaf 5197), (1, leaf 5198)],
  branch [(0, leaf 5191), (1, leaf 5199)],
  branch [(0, leaf 5208), (1, leaf 5209)],
  branch [(0, leaf 5193), (1, leaf 5194)],
  branch [(0, leaf 5195), (1, leaf 5196)],
  branch [(0, leaf 5197), (1, leaf 5198)],
  branch [(0, leaf 5191), (1, leaf 5199)],
  branch [(0, leaf 5193), (1, leaf 5200)],
  branch [(0, leaf 5195), (1, leaf 5196)],
  branch [(0, leaf 5197), (1, leaf 5198)],
  branch [(0, leaf 5191), (1, leaf 5199)],
  branch [(0, leaf 5195), (1, leaf 5201)],
  branch [(0, leaf 5197), (1, leaf 5202)],
  branch [(0, leaf 5191), (1, leaf 5192)],
  branch [(0, leaf 5197), (1, leaf 5198)],
  branch [(0, leaf 5191), (1, leaf 5199)],
  branch [(0, leaf 5203), (1, leaf 5199)],
  branch [(0, leaf 5210), (1, leaf 5211)],
  branch [(0, leaf 5206), (1, leaf 5207)],
  branch [(0, leaf 5208), (1, leaf 5209)],
  branch [(0, leaf 5193), (1, leaf 5194)],
  branch [(0, leaf 5195), (1, leaf 5196)],
  branch [(0, leaf 5197), (1, leaf 5198)],
  branch [(0, leaf 5191), (1, leaf 5199)],
  branch [(0, leaf 5212), (128, leaf 5213), (129, leaf 5214), (131, leaf 5215)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5218), (1, leaf 5219)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5218), (1, leaf 5219)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5222), (1, leaf 5223)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5224), (1, leaf 5225)],
  branch [(0, leaf 5226), (1, leaf 5227)],
  branch [(0, leaf 5218), (1, leaf 5219)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5222), (1, leaf 5223)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5218), (1, leaf 5219)],
  branch [(0, leaf 5218), (1, leaf 5219)],
  branch [(0, leaf 5228), (1, leaf 5229)],
  branch [(0, leaf 5218), (1, leaf 5219)],
  branch [(0, leaf 5230), (1, leaf 5231)],
  branch [(0, leaf 5232), (1, leaf 5233)],
  branch [(0, leaf 5234), (1, leaf 5235)],
  branch [(0, leaf 5232), (1, leaf 5233)],
  branch [(0, leaf 5232), (1, leaf 5233)],
  branch [(0, leaf 5236), (1, leaf 5237)],
  branch [(0, leaf 5238), (1, leaf 5239)],
  branch [(0, leaf 5234), (1, leaf 5235)],
  branch [(0, leaf 5240), (1, leaf 5241)],
  branch [(0, leaf 5242), (1, leaf 5243)],
  branch [(0, leaf 5236), (1, leaf 5237)],
  branch [(0, leaf 5238), (1, leaf 5239)],
  branch [(0, leaf 5232), (1, leaf 5233)],
  branch [(0, leaf 5236), (1, leaf 5237)],
  branch [(0, leaf 5236), (1, leaf 5237)],
  branch [(0, leaf 5244), (1, leaf 5245)],
  branch [(0, leaf 5236), (1, leaf 5237)],
  branch [(0, leaf 5246), (1, leaf 5247)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5250), (1, leaf 5251)],
  branch [(0, leaf 5252), (1, leaf 5253)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5254), (1, leaf 5255)],
  branch [(0, leaf 5252), (1, leaf 5253)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5256), (1, leaf 5257)],
  branch [(0, leaf 5246), (1, leaf 5247)],
  branch [(0, leaf 5252), (1, leaf 5253)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5250), (1, leaf 5251)],
  branch [(0, leaf 5246), (1, leaf 5247)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5252), (1, leaf 5253)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5246), (1, leaf 5247)],
  branch [(0, leaf 5252), (1, leaf 5253)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5250), (1, leaf 5251)],
  branch [(0, leaf 5252), (1, leaf 5253)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5254), (1, leaf 5255)],
  branch [(0, leaf 5252), (1, leaf 5253)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5258), (1, leaf 5259)],
  branch [(0, leaf 5256), (1, leaf 5257)],
  branch [(0, leaf 5246), (1, leaf 5247)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5256), (1, leaf 5257)],
  branch [(0, leaf 5246), (1, leaf 5247)],
  branch [(0, leaf 5252), (1, leaf 5253)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5250), (1, leaf 5251)],
  branch [(0, leaf 5246), (1, leaf 5247)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5252), (1, leaf 5253)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5260), (1, leaf 5259)],
  branch [(0, leaf 5258), (1, leaf 5259)],
  branch [(0, leaf 5256), (1, leaf 5257)],
  branch [(0, leaf 5246), (1, leaf 5247)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5261), (128, leaf 5262), (129, leaf 5259)],
  branch [(0, leaf 5263), (1, leaf 5264)],
  branch [(0, leaf 5263), (1, leaf 5264)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4992) (leaf 0))

private theorem checked4992_4996 (i : Nat) (hl : 4992 ≤ i) (hh : i < 4996) :
    checkRoot i = true :=
  checkBlock_sound (start := 4992) (count := 4) rfl i hl hh
private theorem checked4996_5000 (i : Nat) (hl : 4996 ≤ i) (hh : i < 5000) :
    checkRoot i = true :=
  checkBlock_sound (start := 4996) (count := 4) rfl i hl hh
private theorem checked4992_5000 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5000) :
    checkRoot i = true :=
  replay_split checked4992_4996 checked4996_5000 i hl hh
private theorem checked5000_5004 (i : Nat) (hl : 5000 ≤ i) (hh : i < 5004) :
    checkRoot i = true :=
  checkBlock_sound (start := 5000) (count := 4) rfl i hl hh
private theorem checked5004_5008 (i : Nat) (hl : 5004 ≤ i) (hh : i < 5008) :
    checkRoot i = true :=
  checkBlock_sound (start := 5004) (count := 4) rfl i hl hh
private theorem checked5000_5008 (i : Nat) (hl : 5000 ≤ i) (hh : i < 5008) :
    checkRoot i = true :=
  replay_split checked5000_5004 checked5004_5008 i hl hh
private theorem checked4992_5008 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5008) :
    checkRoot i = true :=
  replay_split checked4992_5000 checked5000_5008 i hl hh
private theorem checked5008_5012 (i : Nat) (hl : 5008 ≤ i) (hh : i < 5012) :
    checkRoot i = true :=
  checkBlock_sound (start := 5008) (count := 4) rfl i hl hh
private theorem checked5012_5016 (i : Nat) (hl : 5012 ≤ i) (hh : i < 5016) :
    checkRoot i = true :=
  checkBlock_sound (start := 5012) (count := 4) rfl i hl hh
private theorem checked5008_5016 (i : Nat) (hl : 5008 ≤ i) (hh : i < 5016) :
    checkRoot i = true :=
  replay_split checked5008_5012 checked5012_5016 i hl hh
private theorem checked5016_5020 (i : Nat) (hl : 5016 ≤ i) (hh : i < 5020) :
    checkRoot i = true :=
  checkBlock_sound (start := 5016) (count := 4) rfl i hl hh
private theorem checked5020_5024 (i : Nat) (hl : 5020 ≤ i) (hh : i < 5024) :
    checkRoot i = true :=
  checkBlock_sound (start := 5020) (count := 4) rfl i hl hh
private theorem checked5016_5024 (i : Nat) (hl : 5016 ≤ i) (hh : i < 5024) :
    checkRoot i = true :=
  replay_split checked5016_5020 checked5020_5024 i hl hh
private theorem checked5008_5024 (i : Nat) (hl : 5008 ≤ i) (hh : i < 5024) :
    checkRoot i = true :=
  replay_split checked5008_5016 checked5016_5024 i hl hh
private theorem checked4992_5024 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5024) :
    checkRoot i = true :=
  replay_split checked4992_5008 checked5008_5024 i hl hh
private theorem checked5024_5028 (i : Nat) (hl : 5024 ≤ i) (hh : i < 5028) :
    checkRoot i = true :=
  checkBlock_sound (start := 5024) (count := 4) rfl i hl hh
private theorem checked5028_5032 (i : Nat) (hl : 5028 ≤ i) (hh : i < 5032) :
    checkRoot i = true :=
  checkBlock_sound (start := 5028) (count := 4) rfl i hl hh
private theorem checked5024_5032 (i : Nat) (hl : 5024 ≤ i) (hh : i < 5032) :
    checkRoot i = true :=
  replay_split checked5024_5028 checked5028_5032 i hl hh
private theorem checked5032_5036 (i : Nat) (hl : 5032 ≤ i) (hh : i < 5036) :
    checkRoot i = true :=
  checkBlock_sound (start := 5032) (count := 4) rfl i hl hh
private theorem checked5036_5040 (i : Nat) (hl : 5036 ≤ i) (hh : i < 5040) :
    checkRoot i = true :=
  checkBlock_sound (start := 5036) (count := 4) rfl i hl hh
private theorem checked5032_5040 (i : Nat) (hl : 5032 ≤ i) (hh : i < 5040) :
    checkRoot i = true :=
  replay_split checked5032_5036 checked5036_5040 i hl hh
private theorem checked5024_5040 (i : Nat) (hl : 5024 ≤ i) (hh : i < 5040) :
    checkRoot i = true :=
  replay_split checked5024_5032 checked5032_5040 i hl hh
private theorem checked5040_5044 (i : Nat) (hl : 5040 ≤ i) (hh : i < 5044) :
    checkRoot i = true :=
  checkBlock_sound (start := 5040) (count := 4) rfl i hl hh
private theorem checked5044_5048 (i : Nat) (hl : 5044 ≤ i) (hh : i < 5048) :
    checkRoot i = true :=
  checkBlock_sound (start := 5044) (count := 4) rfl i hl hh
private theorem checked5040_5048 (i : Nat) (hl : 5040 ≤ i) (hh : i < 5048) :
    checkRoot i = true :=
  replay_split checked5040_5044 checked5044_5048 i hl hh
private theorem checked5048_5052 (i : Nat) (hl : 5048 ≤ i) (hh : i < 5052) :
    checkRoot i = true :=
  checkBlock_sound (start := 5048) (count := 4) rfl i hl hh
private theorem checked5052_5056 (i : Nat) (hl : 5052 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  checkBlock_sound (start := 5052) (count := 4) rfl i hl hh
private theorem checked5048_5056 (i : Nat) (hl : 5048 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  replay_split checked5048_5052 checked5052_5056 i hl hh
private theorem checked5040_5056 (i : Nat) (hl : 5040 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  replay_split checked5040_5048 checked5048_5056 i hl hh
private theorem checked5024_5056 (i : Nat) (hl : 5024 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  replay_split checked5024_5040 checked5040_5056 i hl hh
private theorem checked4992_5056 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  replay_split checked4992_5024 checked5024_5056 i hl hh
private theorem checked5056_5060 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5060) :
    checkRoot i = true :=
  checkBlock_sound (start := 5056) (count := 4) rfl i hl hh
private theorem checked5060_5064 (i : Nat) (hl : 5060 ≤ i) (hh : i < 5064) :
    checkRoot i = true :=
  checkBlock_sound (start := 5060) (count := 4) rfl i hl hh
private theorem checked5056_5064 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5064) :
    checkRoot i = true :=
  replay_split checked5056_5060 checked5060_5064 i hl hh
private theorem checked5064_5068 (i : Nat) (hl : 5064 ≤ i) (hh : i < 5068) :
    checkRoot i = true :=
  checkBlock_sound (start := 5064) (count := 4) rfl i hl hh
private theorem checked5068_5072 (i : Nat) (hl : 5068 ≤ i) (hh : i < 5072) :
    checkRoot i = true :=
  checkBlock_sound (start := 5068) (count := 4) rfl i hl hh
private theorem checked5064_5072 (i : Nat) (hl : 5064 ≤ i) (hh : i < 5072) :
    checkRoot i = true :=
  replay_split checked5064_5068 checked5068_5072 i hl hh
private theorem checked5056_5072 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5072) :
    checkRoot i = true :=
  replay_split checked5056_5064 checked5064_5072 i hl hh
private theorem checked5072_5076 (i : Nat) (hl : 5072 ≤ i) (hh : i < 5076) :
    checkRoot i = true :=
  checkBlock_sound (start := 5072) (count := 4) rfl i hl hh
private theorem checked5076_5080 (i : Nat) (hl : 5076 ≤ i) (hh : i < 5080) :
    checkRoot i = true :=
  checkBlock_sound (start := 5076) (count := 4) rfl i hl hh
private theorem checked5072_5080 (i : Nat) (hl : 5072 ≤ i) (hh : i < 5080) :
    checkRoot i = true :=
  replay_split checked5072_5076 checked5076_5080 i hl hh
private theorem checked5080_5084 (i : Nat) (hl : 5080 ≤ i) (hh : i < 5084) :
    checkRoot i = true :=
  checkBlock_sound (start := 5080) (count := 4) rfl i hl hh
private theorem checked5084_5088 (i : Nat) (hl : 5084 ≤ i) (hh : i < 5088) :
    checkRoot i = true :=
  checkBlock_sound (start := 5084) (count := 4) rfl i hl hh
private theorem checked5080_5088 (i : Nat) (hl : 5080 ≤ i) (hh : i < 5088) :
    checkRoot i = true :=
  replay_split checked5080_5084 checked5084_5088 i hl hh
private theorem checked5072_5088 (i : Nat) (hl : 5072 ≤ i) (hh : i < 5088) :
    checkRoot i = true :=
  replay_split checked5072_5080 checked5080_5088 i hl hh
private theorem checked5056_5088 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5088) :
    checkRoot i = true :=
  replay_split checked5056_5072 checked5072_5088 i hl hh
private theorem checked5088_5092 (i : Nat) (hl : 5088 ≤ i) (hh : i < 5092) :
    checkRoot i = true :=
  checkBlock_sound (start := 5088) (count := 4) rfl i hl hh
private theorem checked5092_5096 (i : Nat) (hl : 5092 ≤ i) (hh : i < 5096) :
    checkRoot i = true :=
  checkBlock_sound (start := 5092) (count := 4) rfl i hl hh
private theorem checked5088_5096 (i : Nat) (hl : 5088 ≤ i) (hh : i < 5096) :
    checkRoot i = true :=
  replay_split checked5088_5092 checked5092_5096 i hl hh
private theorem checked5096_5100 (i : Nat) (hl : 5096 ≤ i) (hh : i < 5100) :
    checkRoot i = true :=
  checkBlock_sound (start := 5096) (count := 4) rfl i hl hh
private theorem checked5100_5104 (i : Nat) (hl : 5100 ≤ i) (hh : i < 5104) :
    checkRoot i = true :=
  checkBlock_sound (start := 5100) (count := 4) rfl i hl hh
private theorem checked5096_5104 (i : Nat) (hl : 5096 ≤ i) (hh : i < 5104) :
    checkRoot i = true :=
  replay_split checked5096_5100 checked5100_5104 i hl hh
private theorem checked5088_5104 (i : Nat) (hl : 5088 ≤ i) (hh : i < 5104) :
    checkRoot i = true :=
  replay_split checked5088_5096 checked5096_5104 i hl hh
private theorem checked5104_5108 (i : Nat) (hl : 5104 ≤ i) (hh : i < 5108) :
    checkRoot i = true :=
  checkBlock_sound (start := 5104) (count := 4) rfl i hl hh
private theorem checked5108_5112 (i : Nat) (hl : 5108 ≤ i) (hh : i < 5112) :
    checkRoot i = true :=
  checkBlock_sound (start := 5108) (count := 4) rfl i hl hh
private theorem checked5104_5112 (i : Nat) (hl : 5104 ≤ i) (hh : i < 5112) :
    checkRoot i = true :=
  replay_split checked5104_5108 checked5108_5112 i hl hh
private theorem checked5112_5116 (i : Nat) (hl : 5112 ≤ i) (hh : i < 5116) :
    checkRoot i = true :=
  checkBlock_sound (start := 5112) (count := 4) rfl i hl hh
private theorem checked5116_5120 (i : Nat) (hl : 5116 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  checkBlock_sound (start := 5116) (count := 4) rfl i hl hh
private theorem checked5112_5120 (i : Nat) (hl : 5112 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked5112_5116 checked5116_5120 i hl hh
private theorem checked5104_5120 (i : Nat) (hl : 5104 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked5104_5112 checked5112_5120 i hl hh
private theorem checked5088_5120 (i : Nat) (hl : 5088 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked5088_5104 checked5104_5120 i hl hh
private theorem checked5056_5120 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked5056_5088 checked5088_5120 i hl hh
private theorem checked4992_5120 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked4992_5056 checked5056_5120 i hl hh

theorem covered (i : Nat) (hl : 4992 ≤ i)
    (hh : i < 5120) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4992_5120 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4992
