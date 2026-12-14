/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots6016
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots6016.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots6016

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5874), (1, leaf 5875)],
  branch [(0, leaf 5876), (1, leaf 5877)],
  branch [(0, leaf 5878), (1, leaf 5879)],
  branch [(0, leaf 5880), (1, leaf 5881)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5880), (1, leaf 5881)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5874), (1, leaf 5875)],
  branch [(0, leaf 5882), (1, leaf 5883)],
  branch [(0, leaf 5880), (1, leaf 5881)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5880), (1, leaf 5881)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5884), (1, leaf 5883)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5885), (1, leaf 5886)],
  branch [(0, leaf 5887), (1, leaf 5888)],
  branch [(0, leaf 5889), (1, leaf 5883)],
  branch [(0, leaf 5890), (1, leaf 5891)],
  branch [(0, leaf 5890), (1, leaf 5891)],
  branch [(0, leaf 5887), (1, leaf 5888)],
  branch [(0, leaf 5892), (1, leaf 5883)],
  branch [(0, leaf 5893), (1, leaf 5894)],
  branch [(0, leaf 5895), (1, leaf 5896)],
  branch [(0, leaf 5897), (1, leaf 5898)],
  branch [(0, leaf 5893), (1, leaf 5894)],
  branch [(0, leaf 5899), (1, leaf 5873)],
  branch [(0, leaf 5876), (1, leaf 5900)],
  branch [(0, leaf 5899), (1, leaf 5873)],
  branch [(0, leaf 5901), (1, leaf 5900)],
  branch [(0, leaf 5902), (1, leaf 5903)],
  branch [(0, leaf 5904), (1, leaf 5905)],
  branch [(0, leaf 5906), (1, leaf 5907)],
  branch [(0, leaf 5904), (1, leaf 5905)],
  branch [(0, leaf 5908), (1, leaf 5909)],
  branch [(0, leaf 5906), (1, leaf 5907)],
  branch [(0, leaf 5910), (1, leaf 5911)],
  branch [(0, leaf 5908), (1, leaf 5909)],
  branch [(0, leaf 5912), (1, leaf 5913)],
  branch [(0, leaf 5906), (1, leaf 5907)],
  branch [(0, leaf 5910), (1, leaf 5911)],
  branch [(0, leaf 5914), (1, leaf 5915)],
  branch [(0, leaf 5916), (1, leaf 5917)],
  branch [(0, leaf 5918), (1, leaf 5919)],
  branch [(0, leaf 5916), (1, leaf 5917)],
  branch [(0, leaf 5920), (1, leaf 5913)],
  branch [(0, leaf 5914), (1, leaf 5915)],
  branch [(0, leaf 5921), (1, leaf 5922)],
  branch [(0, leaf 5916), (1, leaf 5917)],
  branch [(0, leaf 5923), (1, leaf 5924)],
  branch [(0, leaf 5925), (1, leaf 5926)],
  branch [(0, leaf 5927), (1, leaf 5928)],
  branch [(0, leaf 5929), (1, leaf 5930)],
  branch [(0, leaf 5931), (1, leaf 5928)],
  branch [(0, leaf 5932), (1, leaf 5928)],
  branch [(0, leaf 5933), (1, leaf 5934)],
  branch [(0, leaf 5935), (1, leaf 5936)],
  branch [(0, leaf 5932), (1, leaf 5928)],
  branch [(0, leaf 5910), (1, leaf 5911)],
  branch [(0, leaf 5931), (1, leaf 5937)],
  branch [(0, leaf 5933), (1, leaf 5934)],
  branch [(0, leaf 5912), (1, leaf 5913)],
  branch [(0, leaf 5938), (1, leaf 5939)],
  branch [(0, leaf 5940), (1, leaf 5941)],
  branch [(0, leaf 5942), (1, leaf 5943)],
  branch [(0, leaf 5944), (1, leaf 5945)],
  branch [(0, leaf 5946), (1, leaf 5947)],
  branch [(0, leaf 5940), (1, leaf 5941)],
  branch [(0, leaf 5942), (1, leaf 5943)],
  branch [(0, leaf 5948), (1, leaf 5949)],
  branch [(0, leaf 5944), (1, leaf 5945)],
  branch [(0, leaf 5946), (1, leaf 5947)],
  branch [(0, leaf 5950), (1, leaf 5951)],
  branch [(0, leaf 5952), (1, leaf 5953)],
  branch [(0, leaf 5954), (1, leaf 5955)],
  branch [(0, leaf 5956), (1, leaf 5957)],
  branch [(0, leaf 5958), (1, leaf 5959)],
  branch [(0, leaf 5960), (1, leaf 5961)],
  branch [(0, leaf 5962), (1, leaf 5963)],
  branch [(0, leaf 5964), (1, leaf 5965)],
  branch [(0, leaf 5944), (1, leaf 5945)],
  branch [(0, leaf 5966), (1, leaf 5967)],
  branch [(0, leaf 5968), (1, leaf 5969)],
  branch [(0, leaf 5970), (1, leaf 5971)],
  branch [(0, leaf 5972), (1, leaf 5973)],
  branch [(0, leaf 5974), (1, leaf 5973)],
  branch [(0, leaf 5975), (1, leaf 5976)],
  branch [(0, leaf 5977), (1, leaf 5973)],
  branch [(0, leaf 5972), (1, leaf 5973)],
  branch [(0, leaf 5975), (1, leaf 5976)],
  branch [(0, leaf 5975), (1, leaf 5976)],
  branch [(0, leaf 5978), (1, leaf 5979)],
  branch [(0, leaf 5980), (1, leaf 5981)],
  branch [(0, leaf 5982), (1, leaf 5983)],
  branch [(0, leaf 5978), (1, leaf 5979)],
  branch [(0, leaf 5982), (1, leaf 5983)],
  branch [(0, leaf 5978), (1, leaf 5979)],
  branch [(0, leaf 5978), (1, leaf 5979)],
  branch [(0, leaf 5978), (1, leaf 5979)],
  branch [(0, leaf 5984), (1, leaf 5985)],
  branch [(0, leaf 5986), (1, leaf 5987)],
  branch [(0, leaf 5978), (1, leaf 5979)],
  branch [(0, leaf 5986), (1, leaf 5987)],
  branch [(0, leaf 5978), (1, leaf 5979)],
  branch [(0, leaf 5978), (1, leaf 5979)],
  branch [(0, leaf 5988), (1, leaf 5989)],
  branch [(0, leaf 5990), (1, leaf 5973)],
  branch [(0, leaf 5991), (1, leaf 5992)],
  branch [(0, leaf 5993), (1, leaf 5994)],
  branch [(0, leaf 5995), (1, leaf 5996)],
  branch [(0, leaf 5997), (1, leaf 5998)],
  branch [(0, leaf 5995), (1, leaf 5999)],
  branch [(0, leaf 6000), (1, leaf 6001)],
  branch [(0, leaf 6002), (1, leaf 6003)],
  branch [(0, leaf 6000), (1, leaf 6001)],
  branch [(0, leaf 6000), (1, leaf 6001)],
  branch [(0, leaf 6000), (1, leaf 6001)],
  branch [(0, leaf 6000), (1, leaf 6001)],
  branch [(0, leaf 6000), (1, leaf 6001)],
  branch [(0, leaf 6004), (1, leaf 6003)],
  branch [(0, leaf 5995), (1, leaf 6005)],
  branch [(0, leaf 6006), (1, leaf 6007)],
  branch [(0, leaf 6008), (1, leaf 6009)],
  branch [(0, leaf 6006), (1, leaf 6007)],
  branch [(0, leaf 6010), (1, leaf 6009)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 6016) (leaf 0))

private theorem checked6016_6020 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6020) :
    checkRoot i = true :=
  checkBlock_sound (start := 6016) (count := 4) rfl i hl hh
private theorem checked6020_6024 (i : Nat) (hl : 6020 ≤ i) (hh : i < 6024) :
    checkRoot i = true :=
  checkBlock_sound (start := 6020) (count := 4) rfl i hl hh
private theorem checked6016_6024 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6024) :
    checkRoot i = true :=
  replay_split checked6016_6020 checked6020_6024 i hl hh
private theorem checked6024_6028 (i : Nat) (hl : 6024 ≤ i) (hh : i < 6028) :
    checkRoot i = true :=
  checkBlock_sound (start := 6024) (count := 4) rfl i hl hh
private theorem checked6028_6032 (i : Nat) (hl : 6028 ≤ i) (hh : i < 6032) :
    checkRoot i = true :=
  checkBlock_sound (start := 6028) (count := 4) rfl i hl hh
private theorem checked6024_6032 (i : Nat) (hl : 6024 ≤ i) (hh : i < 6032) :
    checkRoot i = true :=
  replay_split checked6024_6028 checked6028_6032 i hl hh
private theorem checked6016_6032 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6032) :
    checkRoot i = true :=
  replay_split checked6016_6024 checked6024_6032 i hl hh
private theorem checked6032_6036 (i : Nat) (hl : 6032 ≤ i) (hh : i < 6036) :
    checkRoot i = true :=
  checkBlock_sound (start := 6032) (count := 4) rfl i hl hh
private theorem checked6036_6040 (i : Nat) (hl : 6036 ≤ i) (hh : i < 6040) :
    checkRoot i = true :=
  checkBlock_sound (start := 6036) (count := 4) rfl i hl hh
private theorem checked6032_6040 (i : Nat) (hl : 6032 ≤ i) (hh : i < 6040) :
    checkRoot i = true :=
  replay_split checked6032_6036 checked6036_6040 i hl hh
private theorem checked6040_6044 (i : Nat) (hl : 6040 ≤ i) (hh : i < 6044) :
    checkRoot i = true :=
  checkBlock_sound (start := 6040) (count := 4) rfl i hl hh
private theorem checked6044_6048 (i : Nat) (hl : 6044 ≤ i) (hh : i < 6048) :
    checkRoot i = true :=
  checkBlock_sound (start := 6044) (count := 4) rfl i hl hh
private theorem checked6040_6048 (i : Nat) (hl : 6040 ≤ i) (hh : i < 6048) :
    checkRoot i = true :=
  replay_split checked6040_6044 checked6044_6048 i hl hh
private theorem checked6032_6048 (i : Nat) (hl : 6032 ≤ i) (hh : i < 6048) :
    checkRoot i = true :=
  replay_split checked6032_6040 checked6040_6048 i hl hh
private theorem checked6016_6048 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6048) :
    checkRoot i = true :=
  replay_split checked6016_6032 checked6032_6048 i hl hh
private theorem checked6048_6052 (i : Nat) (hl : 6048 ≤ i) (hh : i < 6052) :
    checkRoot i = true :=
  checkBlock_sound (start := 6048) (count := 4) rfl i hl hh
private theorem checked6052_6056 (i : Nat) (hl : 6052 ≤ i) (hh : i < 6056) :
    checkRoot i = true :=
  checkBlock_sound (start := 6052) (count := 4) rfl i hl hh
private theorem checked6048_6056 (i : Nat) (hl : 6048 ≤ i) (hh : i < 6056) :
    checkRoot i = true :=
  replay_split checked6048_6052 checked6052_6056 i hl hh
private theorem checked6056_6060 (i : Nat) (hl : 6056 ≤ i) (hh : i < 6060) :
    checkRoot i = true :=
  checkBlock_sound (start := 6056) (count := 4) rfl i hl hh
private theorem checked6060_6064 (i : Nat) (hl : 6060 ≤ i) (hh : i < 6064) :
    checkRoot i = true :=
  checkBlock_sound (start := 6060) (count := 4) rfl i hl hh
private theorem checked6056_6064 (i : Nat) (hl : 6056 ≤ i) (hh : i < 6064) :
    checkRoot i = true :=
  replay_split checked6056_6060 checked6060_6064 i hl hh
private theorem checked6048_6064 (i : Nat) (hl : 6048 ≤ i) (hh : i < 6064) :
    checkRoot i = true :=
  replay_split checked6048_6056 checked6056_6064 i hl hh
private theorem checked6064_6068 (i : Nat) (hl : 6064 ≤ i) (hh : i < 6068) :
    checkRoot i = true :=
  checkBlock_sound (start := 6064) (count := 4) rfl i hl hh
private theorem checked6068_6072 (i : Nat) (hl : 6068 ≤ i) (hh : i < 6072) :
    checkRoot i = true :=
  checkBlock_sound (start := 6068) (count := 4) rfl i hl hh
private theorem checked6064_6072 (i : Nat) (hl : 6064 ≤ i) (hh : i < 6072) :
    checkRoot i = true :=
  replay_split checked6064_6068 checked6068_6072 i hl hh
private theorem checked6072_6076 (i : Nat) (hl : 6072 ≤ i) (hh : i < 6076) :
    checkRoot i = true :=
  checkBlock_sound (start := 6072) (count := 4) rfl i hl hh
private theorem checked6076_6080 (i : Nat) (hl : 6076 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  checkBlock_sound (start := 6076) (count := 4) rfl i hl hh
private theorem checked6072_6080 (i : Nat) (hl : 6072 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  replay_split checked6072_6076 checked6076_6080 i hl hh
private theorem checked6064_6080 (i : Nat) (hl : 6064 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  replay_split checked6064_6072 checked6072_6080 i hl hh
private theorem checked6048_6080 (i : Nat) (hl : 6048 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  replay_split checked6048_6064 checked6064_6080 i hl hh
private theorem checked6016_6080 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  replay_split checked6016_6048 checked6048_6080 i hl hh
private theorem checked6080_6084 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6084) :
    checkRoot i = true :=
  checkBlock_sound (start := 6080) (count := 4) rfl i hl hh
private theorem checked6084_6088 (i : Nat) (hl : 6084 ≤ i) (hh : i < 6088) :
    checkRoot i = true :=
  checkBlock_sound (start := 6084) (count := 4) rfl i hl hh
private theorem checked6080_6088 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6088) :
    checkRoot i = true :=
  replay_split checked6080_6084 checked6084_6088 i hl hh
private theorem checked6088_6092 (i : Nat) (hl : 6088 ≤ i) (hh : i < 6092) :
    checkRoot i = true :=
  checkBlock_sound (start := 6088) (count := 4) rfl i hl hh
private theorem checked6092_6096 (i : Nat) (hl : 6092 ≤ i) (hh : i < 6096) :
    checkRoot i = true :=
  checkBlock_sound (start := 6092) (count := 4) rfl i hl hh
private theorem checked6088_6096 (i : Nat) (hl : 6088 ≤ i) (hh : i < 6096) :
    checkRoot i = true :=
  replay_split checked6088_6092 checked6092_6096 i hl hh
private theorem checked6080_6096 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6096) :
    checkRoot i = true :=
  replay_split checked6080_6088 checked6088_6096 i hl hh
private theorem checked6096_6100 (i : Nat) (hl : 6096 ≤ i) (hh : i < 6100) :
    checkRoot i = true :=
  checkBlock_sound (start := 6096) (count := 4) rfl i hl hh
private theorem checked6100_6104 (i : Nat) (hl : 6100 ≤ i) (hh : i < 6104) :
    checkRoot i = true :=
  checkBlock_sound (start := 6100) (count := 4) rfl i hl hh
private theorem checked6096_6104 (i : Nat) (hl : 6096 ≤ i) (hh : i < 6104) :
    checkRoot i = true :=
  replay_split checked6096_6100 checked6100_6104 i hl hh
private theorem checked6104_6108 (i : Nat) (hl : 6104 ≤ i) (hh : i < 6108) :
    checkRoot i = true :=
  checkBlock_sound (start := 6104) (count := 4) rfl i hl hh
private theorem checked6108_6112 (i : Nat) (hl : 6108 ≤ i) (hh : i < 6112) :
    checkRoot i = true :=
  checkBlock_sound (start := 6108) (count := 4) rfl i hl hh
private theorem checked6104_6112 (i : Nat) (hl : 6104 ≤ i) (hh : i < 6112) :
    checkRoot i = true :=
  replay_split checked6104_6108 checked6108_6112 i hl hh
private theorem checked6096_6112 (i : Nat) (hl : 6096 ≤ i) (hh : i < 6112) :
    checkRoot i = true :=
  replay_split checked6096_6104 checked6104_6112 i hl hh
private theorem checked6080_6112 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6112) :
    checkRoot i = true :=
  replay_split checked6080_6096 checked6096_6112 i hl hh
private theorem checked6112_6116 (i : Nat) (hl : 6112 ≤ i) (hh : i < 6116) :
    checkRoot i = true :=
  checkBlock_sound (start := 6112) (count := 4) rfl i hl hh
private theorem checked6116_6120 (i : Nat) (hl : 6116 ≤ i) (hh : i < 6120) :
    checkRoot i = true :=
  checkBlock_sound (start := 6116) (count := 4) rfl i hl hh
private theorem checked6112_6120 (i : Nat) (hl : 6112 ≤ i) (hh : i < 6120) :
    checkRoot i = true :=
  replay_split checked6112_6116 checked6116_6120 i hl hh
private theorem checked6120_6124 (i : Nat) (hl : 6120 ≤ i) (hh : i < 6124) :
    checkRoot i = true :=
  checkBlock_sound (start := 6120) (count := 4) rfl i hl hh
private theorem checked6124_6128 (i : Nat) (hl : 6124 ≤ i) (hh : i < 6128) :
    checkRoot i = true :=
  checkBlock_sound (start := 6124) (count := 4) rfl i hl hh
private theorem checked6120_6128 (i : Nat) (hl : 6120 ≤ i) (hh : i < 6128) :
    checkRoot i = true :=
  replay_split checked6120_6124 checked6124_6128 i hl hh
private theorem checked6112_6128 (i : Nat) (hl : 6112 ≤ i) (hh : i < 6128) :
    checkRoot i = true :=
  replay_split checked6112_6120 checked6120_6128 i hl hh
private theorem checked6128_6132 (i : Nat) (hl : 6128 ≤ i) (hh : i < 6132) :
    checkRoot i = true :=
  checkBlock_sound (start := 6128) (count := 4) rfl i hl hh
private theorem checked6132_6136 (i : Nat) (hl : 6132 ≤ i) (hh : i < 6136) :
    checkRoot i = true :=
  checkBlock_sound (start := 6132) (count := 4) rfl i hl hh
private theorem checked6128_6136 (i : Nat) (hl : 6128 ≤ i) (hh : i < 6136) :
    checkRoot i = true :=
  replay_split checked6128_6132 checked6132_6136 i hl hh
private theorem checked6136_6140 (i : Nat) (hl : 6136 ≤ i) (hh : i < 6140) :
    checkRoot i = true :=
  checkBlock_sound (start := 6136) (count := 4) rfl i hl hh
private theorem checked6140_6144 (i : Nat) (hl : 6140 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  checkBlock_sound (start := 6140) (count := 4) rfl i hl hh
private theorem checked6136_6144 (i : Nat) (hl : 6136 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6136_6140 checked6140_6144 i hl hh
private theorem checked6128_6144 (i : Nat) (hl : 6128 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6128_6136 checked6136_6144 i hl hh
private theorem checked6112_6144 (i : Nat) (hl : 6112 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6112_6128 checked6128_6144 i hl hh
private theorem checked6080_6144 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6080_6112 checked6112_6144 i hl hh
private theorem checked6016_6144 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6016_6080 checked6080_6144 i hl hh

theorem covered (i : Nat) (hl : 6016 ≤ i)
    (hh : i < 6144) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked6016_6144 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots6016
