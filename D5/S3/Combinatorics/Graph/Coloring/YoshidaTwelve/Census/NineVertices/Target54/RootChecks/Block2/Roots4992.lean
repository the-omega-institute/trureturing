/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4992
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4992.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4992

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6142), (1, leaf 6143)],
  branch [(0, leaf 6148), (1, leaf 6149)],
  branch [(0, leaf 6142), (1, leaf 6150)],
  branch [(0, leaf 6154), (1, leaf 6150)],
  branch [(0, leaf 6144), (1, leaf 6155)],
  branch [(0, leaf 6146), (1, leaf 6152)],
  branch [(0, leaf 6148), (1, leaf 6153)],
  branch [(0, leaf 6142), (1, leaf 6156)],
  branch [(0, leaf 6142), (1, leaf 6150)],
  branch [(0, leaf 6154), (1, leaf 6150)],
  branch [(0, leaf 6154), (1, leaf 6143)],
  branch [(0, leaf 6154), (1, leaf 6150)],
  branch [(0, leaf 6157), (1, leaf 6158)],
  branch [(0, leaf 6159), (1, leaf 6160)],
  branch [(0, leaf 6144), (1, leaf 6145)],
  branch [(0, leaf 6146), (1, leaf 6147)],
  branch [(0, leaf 6148), (1, leaf 6149)],
  branch [(0, leaf 6142), (1, leaf 6150)],
  branch [(0, leaf 6159), (1, leaf 6160)],
  branch [(0, leaf 6144), (1, leaf 6145)],
  branch [(0, leaf 6146), (1, leaf 6147)],
  branch [(0, leaf 6148), (1, leaf 6149)],
  branch [(0, leaf 6142), (1, leaf 6150)],
  branch [(0, leaf 6144), (1, leaf 6151)],
  branch [(0, leaf 6146), (1, leaf 6147)],
  branch [(0, leaf 6148), (1, leaf 6149)],
  branch [(0, leaf 6142), (1, leaf 6150)],
  branch [(0, leaf 6146), (1, leaf 6152)],
  branch [(0, leaf 6148), (1, leaf 6153)],
  branch [(0, leaf 6142), (1, leaf 6143)],
  branch [(0, leaf 6148), (1, leaf 6149)],
  branch [(0, leaf 6142), (1, leaf 6150)],
  branch [(0, leaf 6154), (1, leaf 6150)],
  branch [(0, leaf 6161), (1, leaf 6162)],
  branch [(0, leaf 6157), (1, leaf 6158)],
  branch [(0, leaf 6159), (1, leaf 6160)],
  branch [(0, leaf 6144), (1, leaf 6145)],
  branch [(0, leaf 6146), (1, leaf 6147)],
  branch [(0, leaf 6148), (1, leaf 6149)],
  branch [(0, leaf 6142), (1, leaf 6150)],
  branch [(0, leaf 6163), (128, leaf 6164), (129, leaf 6165), (131, leaf 6166)],
  branch [(0, leaf 6167), (1, leaf 6168)],
  branch [(0, leaf 6169), (1, leaf 6170)],
  branch [(0, leaf 6171), (1, leaf 6172)],
  branch [(0, leaf 6167), (1, leaf 6168)],
  branch [(0, leaf 6167), (1, leaf 6168)],
  branch [(0, leaf 6171), (1, leaf 6172)],
  branch [(0, leaf 6167), (1, leaf 6168)],
  branch [(0, leaf 6169), (1, leaf 6170)],
  branch [(0, leaf 6171), (1, leaf 6172)],
  branch [(0, leaf 6173), (1, leaf 6174)],
  branch [(0, leaf 6171), (1, leaf 6172)],
  branch [(0, leaf 6175), (1, leaf 6176)],
  branch [(0, leaf 6177), (1, leaf 6178)],
  branch [(0, leaf 6169), (1, leaf 6170)],
  branch [(0, leaf 6171), (1, leaf 6172)],
  branch [(0, leaf 6173), (1, leaf 6174)],
  branch [(0, leaf 6167), (1, leaf 6168)],
  branch [(0, leaf 6169), (1, leaf 6170)],
  branch [(0, leaf 6169), (1, leaf 6170)],
  branch [(0, leaf 6179), (1, leaf 6176)],
  branch [(0, leaf 6169), (1, leaf 6170)],
  branch [(0, leaf 6180), (1, leaf 6181)],
  branch [(0, leaf 6182), (1, leaf 6181)],
  branch [(0, leaf 6183), (1, leaf 6184)],
  branch [(0, leaf 6182), (1, leaf 6181)],
  branch [(0, leaf 6182), (1, leaf 6181)],
  branch [(0, leaf 6185), (1, leaf 6186)],
  branch [(0, leaf 6187), (1, leaf 6188)],
  branch [(0, leaf 6183), (1, leaf 6184)],
  branch [(0, leaf 6189), (1, leaf 6138)],
  branch [(0, leaf 6190), (1, leaf 6191)],
  branch [(0, leaf 6185), (1, leaf 6186)],
  branch [(0, leaf 6187), (1, leaf 6188)],
  branch [(0, leaf 6182), (1, leaf 6181)],
  branch [(0, leaf 6185), (1, leaf 6186)],
  branch [(0, leaf 6185), (1, leaf 6186)],
  branch [(0, leaf 6192), (1, leaf 6138)],
  branch [(0, leaf 6185), (1, leaf 6186)],
  branch [(0, leaf 6129), (1, leaf 6193)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6194), (1, leaf 6195)],
  branch [(0, leaf 6196), (1, leaf 6197)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6198), (1, leaf 6199)],
  branch [(0, leaf 6196), (1, leaf 6197)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6200), (1, leaf 6201)],
  branch [(0, leaf 6129), (1, leaf 6193)],
  branch [(0, leaf 6196), (1, leaf 6197)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6194), (1, leaf 6195)],
  branch [(0, leaf 6129), (1, leaf 6193)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6196), (1, leaf 6197)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6129), (1, leaf 6193)],
  branch [(0, leaf 6196), (1, leaf 6197)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6194), (1, leaf 6195)],
  branch [(0, leaf 6196), (1, leaf 6197)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6198), (1, leaf 6199)],
  branch [(0, leaf 6196), (1, leaf 6197)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6137), (1, leaf 6138)],
  branch [(0, leaf 6200), (1, leaf 6201)],
  branch [(0, leaf 6129), (1, leaf 6193)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6200), (1, leaf 6201)],
  branch [(0, leaf 6129), (1, leaf 6193)],
  branch [(0, leaf 6196), (1, leaf 6197)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6194), (1, leaf 6195)],
  branch [(0, leaf 6129), (1, leaf 6193)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6196), (1, leaf 6197)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6202), (1, leaf 6138)],
  branch [(0, leaf 6137), (1, leaf 6138)],
  branch [(0, leaf 6200), (1, leaf 6201)],
  branch [(0, leaf 6129), (1, leaf 6193)],
  branch [(0, leaf 6133), (1, leaf 6134)],
  branch [(0, leaf 6203), (128, leaf 6204)],
  branch [(0, leaf 6167), (1, leaf 6205)],
  branch [(0, leaf 6167), (1, leaf 6205)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4992 ≤ i)
    (hh : i < 5120) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4992_5120 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4992
