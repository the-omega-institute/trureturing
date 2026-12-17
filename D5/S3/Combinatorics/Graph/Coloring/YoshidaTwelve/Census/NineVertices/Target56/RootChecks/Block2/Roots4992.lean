/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4992
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4992.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4992

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 8920), (1, leaf 8921), (3, leaf 8900)],
  branch [(0, leaf 8922), (1, leaf 8907)],
  branch [(0, leaf 8898), (1, leaf 8909)],
  branch [(0, leaf 8923), (1, leaf 8909)],
  branch [(0, leaf 8910), (1, leaf 8911), (3, leaf 8924)],
  branch [(0, leaf 8914), (1, leaf 8915), (3, leaf 8916)],
  branch [(0, leaf 8917), (1, leaf 8918), (3, leaf 8919)],
  branch [(0, leaf 8920), (1, leaf 8921), (3, leaf 8925)],
  branch [(0, leaf 8898), (1, leaf 8909)],
  branch [(0, leaf 8923), (1, leaf 8909)],
  branch [(0, leaf 8923), (1, leaf 8926), (3, leaf 8900)],
  branch [(0, leaf 8923), (1, leaf 8909)],
  branch [(0, leaf 8927), (1, leaf 8928)],
  branch [(0, leaf 8929), (1, leaf 8930)],
  branch [(0, leaf 8901), (1, leaf 8902), (3, leaf 8903)],
  branch [(0, leaf 8904), (1, leaf 8905)],
  branch [(0, leaf 8906), (1, leaf 8907)],
  branch [(0, leaf 8931), (1, leaf 8909)],
  branch [(0, leaf 8929), (1, leaf 8930)],
  branch [(0, leaf 8901), (1, leaf 8902), (3, leaf 8903)],
  branch [(0, leaf 8904), (1, leaf 8905)],
  branch [(0, leaf 8906), (1, leaf 8907)],
  branch [(0, leaf 8908), (1, leaf 8909)],
  branch [(0, leaf 8910), (1, leaf 8911), (3, leaf 8912)],
  branch [(0, leaf 8904), (1, leaf 8905)],
  branch [(0, leaf 8906), (1, leaf 8907)],
  branch [(0, leaf 8913), (1, leaf 8909)],
  branch [(0, leaf 8914), (1, leaf 8915), (3, leaf 8916)],
  branch [(0, leaf 8917), (1, leaf 8918), (3, leaf 8919)],
  branch [(0, leaf 8920), (1, leaf 8921), (3, leaf 8900)],
  branch [(0, leaf 8922), (1, leaf 8907)],
  branch [(0, leaf 8898), (1, leaf 8909)],
  branch [(0, leaf 8923), (1, leaf 8909)],
  branch [(0, leaf 8932), (1, leaf 8933)],
  branch [(0, leaf 8927), (1, leaf 8928)],
  branch [(0, leaf 8929), (1, leaf 8930)],
  branch [(0, leaf 8901), (1, leaf 8902), (3, leaf 8903)],
  branch [(0, leaf 8904), (1, leaf 8905)],
  branch [(0, leaf 8906), (1, leaf 8907)],
  branch [(0, leaf 8934), (2, leaf 8900)],
  branch [(0, leaf 8935), (128, leaf 8936), (129, leaf 8937), (131, leaf 8938)],
  branch [(0, leaf 8939), (1, leaf 8940)],
  branch [(0, leaf 8941), (1, leaf 8942)],
  branch [(0, leaf 8943), (1, leaf 8944)],
  branch [(0, leaf 8945), (1, leaf 8946)],
  branch [(0, leaf 8947), (1, leaf 8946)],
  branch [(0, leaf 8943), (1, leaf 8944)],
  branch [(0, leaf 8948), (1, leaf 8946)],
  branch [(0, leaf 8941), (1, leaf 8942)],
  branch [(0, leaf 8943), (1, leaf 8944)],
  branch [(0, leaf 8949), (1, leaf 8950)],
  branch [(0, leaf 8943), (1, leaf 8944)],
  branch [(0, leaf 8951), (1, leaf 8952)],
  branch [(0, leaf 8953), (1, leaf 8954)],
  branch [(0, leaf 8941), (1, leaf 8942)],
  branch [(0, leaf 8943), (1, leaf 8944)],
  branch [(0, leaf 8949), (1, leaf 8950)],
  branch [(0, leaf 8955), (1, leaf 8946)],
  branch [(0, leaf 8941), (1, leaf 8942)],
  branch [(0, leaf 8941), (1, leaf 8942)],
  branch [(0, leaf 8956), (1, leaf 8957)],
  branch [(0, leaf 8941), (1, leaf 8942)],
  branch [(0, leaf 8958), (1, leaf 8959)],
  branch [(0, leaf 8960), (1, leaf 8959)],
  branch [(0, leaf 8961), (1, leaf 8962)],
  branch [(0, leaf 8963), (1, leaf 8959)],
  branch [(0, leaf 8964), (1, leaf 8959)],
  branch [(0, leaf 8965), (1, leaf 8966)],
  branch [(0, leaf 8967), (1, leaf 8968)],
  branch [(0, leaf 8961), (1, leaf 8962)],
  branch [(0, leaf 8969), (1, leaf 8970)],
  branch [(0, leaf 8971), (1, leaf 8972)],
  branch [(0, leaf 8965), (1, leaf 8966)],
  branch [(0, leaf 8967), (1, leaf 8968)],
  branch [(0, leaf 8973), (1, leaf 8959)],
  branch [(0, leaf 8965), (1, leaf 8966)],
  branch [(0, leaf 8965), (1, leaf 8966)],
  branch [(0, leaf 8974), (1, leaf 8975)],
  branch [(0, leaf 8965), (1, leaf 8966)],
  branch [(0, leaf 8976), (1, leaf 8977)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8980), (1, leaf 8981)],
  branch [(0, leaf 8982), (1, leaf 8983)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8984), (1, leaf 8981)],
  branch [(0, leaf 8982), (1, leaf 8983)],
  branch [(0, leaf 8978), (1, leaf 8985)],
  branch [(0, leaf 8986), (1, leaf 8987)],
  branch [(0, leaf 8976), (1, leaf 8977)],
  branch [(0, leaf 8982), (1, leaf 8983)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8988), (1, leaf 8981)],
  branch [(0, leaf 8976), (1, leaf 8977)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8982), (1, leaf 8983)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8976), (1, leaf 8977)],
  branch [(0, leaf 8982), (1, leaf 8983)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8980), (1, leaf 8981)],
  branch [(0, leaf 8982), (1, leaf 8983)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8978), (1, leaf 8989)],
  branch [(0, leaf 8984), (1, leaf 8981)],
  branch [(0, leaf 8982), (1, leaf 8983)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8978), (1, leaf 8985)],
  branch [(0, leaf 8990), (1, leaf 8991)],
  branch [(0, leaf 8986), (1, leaf 8987)],
  branch [(0, leaf 8976), (1, leaf 8977)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8986), (1, leaf 8987)],
  branch [(0, leaf 8976), (1, leaf 8977)],
  branch [(0, leaf 8982), (1, leaf 8983)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8988), (1, leaf 8981)],
  branch [(0, leaf 8976), (1, leaf 8977)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8982), (1, leaf 8983)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8992), (1, leaf 8893)],
  branch [(0, leaf 8990), (1, leaf 8991)],
  branch [(0, leaf 8986), (1, leaf 8987)],
  branch [(0, leaf 8976), (1, leaf 8977)],
  branch [(0, leaf 8978), (1, leaf 8979)],
  branch [(0, leaf 8993), (128, leaf 8994), (129, leaf 8995), (131, leaf 8897)],
  branch [(0, leaf 8996), (1, leaf 8997), (3, leaf 8998)],
  branch [(0, leaf 8999), (1, leaf 8997), (3, leaf 9000)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4992
