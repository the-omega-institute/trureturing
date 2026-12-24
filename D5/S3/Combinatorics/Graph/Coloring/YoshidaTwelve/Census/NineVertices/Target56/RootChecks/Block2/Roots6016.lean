/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots6016
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots6016.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots6016

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 9879), (1, leaf 9880)],
  branch [(0, leaf 9881), (1, leaf 9882)],
  branch [(0, leaf 9883), (1, leaf 9884)],
  branch [(0, leaf 9885), (1, leaf 9886)],
  branch [(0, leaf 9875), (1, leaf 9876)],
  branch [(0, leaf 9885), (1, leaf 9886)],
  branch [(0, leaf 9875), (1, leaf 9876)],
  branch [(0, leaf 9875), (1, leaf 9877)],
  branch [(0, leaf 9875), (1, leaf 9876)],
  branch [(0, leaf 9875), (1, leaf 9878)],
  branch [(0, leaf 9879), (1, leaf 9880)],
  branch [(0, leaf 9887), (1, leaf 9888)],
  branch [(0, leaf 9885), (1, leaf 9886)],
  branch [(0, leaf 9875), (1, leaf 9876)],
  branch [(0, leaf 9885), (1, leaf 9886)],
  branch [(0, leaf 9875), (1, leaf 9876)],
  branch [(0, leaf 9889), (1, leaf 9890)],
  branch [(0, leaf 9875), (1, leaf 9876)],
  branch [(0, leaf 9891), (1, leaf 9892)],
  branch [(0, leaf 9893), (1, leaf 9894)],
  branch [(0, leaf 9895), (1, leaf 9896)],
  branch [(0, leaf 9897), (1, leaf 9898)],
  branch [(0, leaf 9897), (1, leaf 9898)],
  branch [(0, leaf 9893), (1, leaf 9894)],
  branch [(0, leaf 9899), (1, leaf 9896)],
  branch [(0, leaf 9900), (1, leaf 9901)],
  branch [(0, leaf 9902), (1, leaf 9903), (3, leaf 9904)],
  branch [(0, leaf 9900), (1, leaf 9905)],
  branch [(0, leaf 9900), (1, leaf 9901)],
  branch [(0, leaf 9906), (1, leaf 9907)],
  branch [(0, leaf 9908), (1, leaf 9909)],
  branch [(0, leaf 9906), (1, leaf 9907)],
  branch [(0, leaf 9910), (1, leaf 9911)],
  branch [(0, leaf 9912), (1, leaf 9913)],
  branch [(0, leaf 9914), (1, leaf 9915)],
  branch [(0, leaf 9916), (1, leaf 9917)],
  branch [(0, leaf 9914), (1, leaf 9915)],
  branch [(0, leaf 9918), (1, leaf 9919)],
  branch [(0, leaf 9916), (1, leaf 9917)],
  branch [(0, leaf 9920), (1, leaf 9921)],
  branch [(0, leaf 9918), (1, leaf 9919)],
  branch [(0, leaf 9922), (1, leaf 9923)],
  branch [(0, leaf 9916), (1, leaf 9917)],
  branch [(0, leaf 9920), (1, leaf 9924)],
  branch [(0, leaf 9925), (1, leaf 9926)],
  branch [(0, leaf 9927), (1, leaf 9928)],
  branch [(0, leaf 9914), (1, leaf 9929)],
  branch [(0, leaf 9930), (1, leaf 9928)],
  branch [(0, leaf 9931), (1, leaf 9926)],
  branch [(0, leaf 9925), (1, leaf 9926)],
  branch [(0, leaf 9932), (1, leaf 9933)],
  branch [(0, leaf 9934), (1, leaf 9928)],
  branch [(0, leaf 9935), (1, leaf 9936)],
  branch [(0, leaf 9937), (1, leaf 9938)],
  branch [(0, leaf 9939), (1, leaf 9940)],
  branch [(0, leaf 9941), (1, leaf 9942)],
  branch [(0, leaf 9943), (1, leaf 9944)],
  branch [(0, leaf 9945), (1, leaf 9944)],
  branch [(0, leaf 9946), (1, leaf 9947)],
  branch [(0, leaf 9948), (1, leaf 9949)],
  branch [(0, leaf 9945), (1, leaf 9944)],
  branch [(0, leaf 9950), (1, leaf 9924)],
  branch [(0, leaf 9951), (1, leaf 9952)],
  branch [(0, leaf 9953), (1, leaf 9954)],
  branch [(0, leaf 9922), (1, leaf 9955)],
  branch [(0, leaf 9956), (1, leaf 9957)],
  branch [(0, leaf 9958), (1, leaf 9959)],
  branch [(0, leaf 9960), (1, leaf 9961)],
  branch [(0, leaf 9962), (1, leaf 9963)],
  branch [(0, leaf 9964), (1, leaf 9965)],
  branch [(0, leaf 9958), (1, leaf 9959)],
  branch [(0, leaf 9960), (1, leaf 9961)],
  branch [(0, leaf 9966), (1, leaf 9957)],
  branch [(0, leaf 9962), (1, leaf 9963)],
  branch [(0, leaf 9967), (1, leaf 9965)],
  branch [(0, leaf 9968), (1, leaf 9969)],
  branch [(0, leaf 9970), (1, leaf 9971)],
  branch [(0, leaf 9972), (1, leaf 9973)],
  branch [(0, leaf 9974), (1, leaf 9975)],
  branch [(0, leaf 9976), (1, leaf 9975)],
  branch [(0, leaf 9977), (1, leaf 9978)],
  branch [(0, leaf 9979), (1, leaf 9975)],
  branch [(0, leaf 9980), (1, leaf 9981)],
  branch [(0, leaf 9982), (1, leaf 9983)],
  branch [(0, leaf 9984), (1, leaf 9985)],
  branch [(0, leaf 9986), (1, leaf 9987)],
  branch [(0, leaf 9988), (1, leaf 9989)],
  branch [(0, leaf 9990), (1, leaf 9991)],
  branch [(0, leaf 9992), (1, leaf 9993)],
  branch [(0, leaf 9994), (1, leaf 9995)],
  branch [(0, leaf 9996), (1, leaf 9997)],
  branch [(0, leaf 9990), (1, leaf 9991)],
  branch [(0, leaf 9998), (1, leaf 9995)],
  branch [(0, leaf 9999), (1, leaf 9995)],
  branch [(0, leaf 10000), (1, leaf 10001)],
  branch [(0, leaf 10002), (1, leaf 10003)],
  branch [(0, leaf 10004), (1, leaf 10003)],
  branch [(0, leaf 10000), (1, leaf 10001)],
  branch [(0, leaf 10004), (1, leaf 10003)],
  branch [(0, leaf 10000), (1, leaf 10001)],
  branch [(0, leaf 10000), (1, leaf 10001)],
  branch [(0, leaf 10000), (1, leaf 10005)],
  branch [(0, leaf 10006), (1, leaf 10007)],
  branch [(0, leaf 10008), (1, leaf 10009)],
  branch [(0, leaf 10000), (1, leaf 10001)],
  branch [(0, leaf 10008), (1, leaf 10009)],
  branch [(0, leaf 10000), (1, leaf 10010)],
  branch [(0, leaf 10000), (1, leaf 10001)],
  branch [(0, leaf 10011), (1, leaf 10012)],
  branch [(0, leaf 10013), (1, leaf 10014)],
  branch [(0, leaf 10015), (1, leaf 10003)],
  branch [(0, leaf 10016), (1, leaf 10017)],
  branch [(0, leaf 10018), (1, leaf 10019), (3, leaf 10020)],
  branch [(0, leaf 10018), (1, leaf 10021)],
  branch [(0, leaf 10018), (1, leaf 10022)],
  branch [(0, leaf 10023), (1, leaf 10024)],
  branch [(0, leaf 10025), (1, leaf 10026)],
  branch [(0, leaf 10023), (1, leaf 10024)],
  branch [(0, leaf 10023), (1, leaf 10027)],
  branch [(0, leaf 10023), (1, leaf 10024)],
  branch [(0, leaf 10023), (1, leaf 10028)],
  branch [(0, leaf 10023), (1, leaf 10024)],
  branch [(0, leaf 10029), (1, leaf 10030)],
  branch [(0, leaf 10031), (1, leaf 10022)],
  branch [(0, leaf 10032), (1, leaf 10033)],
  branch [(0, leaf 10034), (1, leaf 10035)],
  branch [(0, leaf 10036), (1, leaf 10033)],
  branch [(0, leaf 10037), (1, leaf 10038)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots6016
