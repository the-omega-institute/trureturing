/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots6016
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots6016.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots6016

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 7083), (1, leaf 7084)],
  branch [(0, leaf 7085), (1, leaf 7086)],
  branch [(0, leaf 7087), (1, leaf 7088)],
  branch [(0, leaf 7089), (1, leaf 7090)],
  branch [(0, leaf 7091), (1, leaf 7081)],
  branch [(0, leaf 7089), (1, leaf 7090)],
  branch [(0, leaf 7092), (1, leaf 7081)],
  branch [(0, leaf 7082), (1, leaf 7081)],
  branch [(0, leaf 7093), (1, leaf 7081)],
  branch [(0, leaf 7082), (1, leaf 7081)],
  branch [(0, leaf 7083), (1, leaf 7094)],
  branch [(0, leaf 7095), (1, leaf 7096)],
  branch [(0, leaf 7089), (1, leaf 7090)],
  branch [(0, leaf 7091), (1, leaf 7081)],
  branch [(0, leaf 7089), (1, leaf 7090)],
  branch [(0, leaf 7092), (1, leaf 7081)],
  branch [(0, leaf 7097), (1, leaf 7096)],
  branch [(0, leaf 7091), (1, leaf 7081)],
  branch [(0, leaf 7098), (1, leaf 7099)],
  branch [(0, leaf 7100), (1, leaf 7101)],
  branch [(0, leaf 7102), (1, leaf 7096)],
  branch [(0, leaf 7103), (1, leaf 7104)],
  branch [(0, leaf 7103), (1, leaf 7104)],
  branch [(0, leaf 7100), (1, leaf 7101)],
  branch [(0, leaf 7105), (1, leaf 7096)],
  branch [(0, leaf 7106), (1, leaf 7107)],
  branch [(0, leaf 7108), (1, leaf 7109)],
  branch [(0, leaf 7110), (1, leaf 7111)],
  branch [(0, leaf 7106), (1, leaf 7107)],
  branch [(0, leaf 7112), (1, leaf 7113)],
  branch [(0, leaf 7114), (1, leaf 7115)],
  branch [(0, leaf 7112), (1, leaf 7113)],
  branch [(0, leaf 7116), (1, leaf 7115)],
  branch [(0, leaf 7117), (1, leaf 7118)],
  branch [(0, leaf 7119), (1, leaf 7120)],
  branch [(0, leaf 7121), (1, leaf 7122)],
  branch [(0, leaf 7119), (1, leaf 7120)],
  branch [(0, leaf 7123), (1, leaf 7124)],
  branch [(0, leaf 7121), (1, leaf 7122)],
  branch [(0, leaf 7125), (1, leaf 7126)],
  branch [(0, leaf 7127), (1, leaf 7124)],
  branch [(0, leaf 7128), (1, leaf 7129)],
  branch [(0, leaf 7121), (1, leaf 7122)],
  branch [(0, leaf 7125), (1, leaf 7130)],
  branch [(0, leaf 7131), (1, leaf 7132)],
  branch [(0, leaf 7133), (1, leaf 7134)],
  branch [(0, leaf 7135), (1, leaf 7136)],
  branch [(0, leaf 7133), (1, leaf 7134)],
  branch [(0, leaf 7137), (1, leaf 7138)],
  branch [(0, leaf 7131), (1, leaf 7132)],
  branch [(0, leaf 7139), (1, leaf 7140)],
  branch [(0, leaf 7133), (1, leaf 7134)],
  branch [(0, leaf 7141), (1, leaf 7142)],
  branch [(0, leaf 7143), (1, leaf 7144)],
  branch [(0, leaf 7145), (1, leaf 7146)],
  branch [(0, leaf 7147), (1, leaf 7148)],
  branch [(0, leaf 7149), (1, leaf 7150)],
  branch [(0, leaf 7151), (1, leaf 7150)],
  branch [(0, leaf 7152), (1, leaf 7113)],
  branch [(0, leaf 7153), (1, leaf 7154)],
  branch [(0, leaf 7151), (1, leaf 7150)],
  branch [(0, leaf 7155), (1, leaf 7156)],
  branch [(0, leaf 7157), (1, leaf 7158)],
  branch [(0, leaf 7159), (1, leaf 7160)],
  branch [(0, leaf 7161), (1, leaf 7162)],
  branch [(0, leaf 7163), (1, leaf 7164)],
  branch [(0, leaf 7165), (1, leaf 7166)],
  branch [(0, leaf 7167), (1, leaf 7168)],
  branch [(0, leaf 7169), (1, leaf 7170)],
  branch [(0, leaf 7171), (1, leaf 7172)],
  branch [(0, leaf 7165), (1, leaf 7166)],
  branch [(0, leaf 7167), (1, leaf 7168)],
  branch [(0, leaf 7173), (1, leaf 7174)],
  branch [(0, leaf 7175), (1, leaf 7176)],
  branch [(0, leaf 7171), (1, leaf 7172)],
  branch [(0, leaf 7177), (1, leaf 7178)],
  branch [(0, leaf 7179), (1, leaf 7180)],
  branch [(0, leaf 7181), (1, leaf 7182)],
  branch [(0, leaf 7183), (1, leaf 7184)],
  branch [(0, leaf 7185), (1, leaf 7186)],
  branch [(0, leaf 7187), (1, leaf 7188)],
  branch [(0, leaf 7189), (1, leaf 7190)],
  branch [(0, leaf 7191), (1, leaf 7192)],
  branch [(0, leaf 7193), (1, leaf 7194)],
  branch [(0, leaf 7195), (1, leaf 7196)],
  branch [(0, leaf 7197), (1, leaf 7198)],
  branch [(0, leaf 7199), (1, leaf 7200)],
  branch [(0, leaf 7201), (1, leaf 7202)],
  branch [(0, leaf 7203), (1, leaf 7204)],
  branch [(0, leaf 7205), (1, leaf 7206)],
  branch [(0, leaf 7207), (1, leaf 7202)],
  branch [(0, leaf 7201), (1, leaf 7202)],
  branch [(0, leaf 7208), (1, leaf 7209)],
  branch [(0, leaf 7208), (1, leaf 7209)],
  branch [(0, leaf 7210), (1, leaf 7211)],
  branch [(0, leaf 7212), (1, leaf 7213)],
  branch [(0, leaf 7214), (1, leaf 7215)],
  branch [(0, leaf 7216), (1, leaf 7217)],
  branch [(0, leaf 7214), (1, leaf 7215)],
  branch [(0, leaf 7218), (1, leaf 7219)],
  branch [(0, leaf 7220), (1, leaf 7211)],
  branch [(0, leaf 7221), (1, leaf 7222)],
  branch [(0, leaf 7223), (1, leaf 7224)],
  branch [(0, leaf 7225), (1, leaf 7226)],
  branch [(0, leaf 7218), (1, leaf 7227)],
  branch [(0, leaf 7225), (1, leaf 7228)],
  branch [(0, leaf 7221), (1, leaf 7222)],
  branch [(0, leaf 7216), (1, leaf 7217)],
  branch [(0, leaf 7229), (1, leaf 7230)],
  branch [(0, leaf 7231), (1, leaf 7232)],
  branch [(0, leaf 7233), (1, leaf 7234)],
  branch [(0, leaf 7235), (1, leaf 7236)],
  branch [(0, leaf 7237), (1, leaf 7238)],
  branch [(0, leaf 7239), (1, leaf 7240)],
  branch [(0, leaf 7237), (1, leaf 7241)],
  branch [(0, leaf 7242), (1, leaf 7243)],
  branch [(0, leaf 7244), (1, leaf 7245)],
  branch [(0, leaf 7246), (1, leaf 7247)],
  branch [(0, leaf 7248), (1, leaf 7249)],
  branch [(0, leaf 7250), (1, leaf 7251)],
  branch [(0, leaf 7248), (1, leaf 7249)],
  branch [(0, leaf 7246), (1, leaf 7247)],
  branch [(0, leaf 7098), (1, leaf 7252)],
  branch [(0, leaf 7253), (1, leaf 7101)],
  branch [(0, leaf 7254), (1, leaf 7255)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7260), (1, leaf 7261)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 6016 ≤ i)
    (hh : i < 6144) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked6016_6144 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots6016
