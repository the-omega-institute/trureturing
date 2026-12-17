/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4224
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4224.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4224

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 8080), (1, leaf 8081)],
  branch [(0, leaf 8069), (1, leaf 8070)],
  branch [(0, leaf 8071), (1, leaf 8072)],
  branch [(0, leaf 8073), (1, leaf 8074)],
  branch [(0, leaf 8019), (1, leaf 8075)],
  branch [(0, leaf 8038), (2, leaf 8082)],
  branch [(0, leaf 8083), (128, leaf 8084), (129, leaf 8085), (131, leaf 8086)],
  branch [(0, leaf 7994), (1, leaf 8087)],
  branch [(0, leaf 8088), (1, leaf 8089)],
  branch [(0, leaf 8090), (1, leaf 8091)],
  branch [(0, leaf 8092), (1, leaf 8093)],
  branch [(0, leaf 8094), (1, leaf 8095)],
  branch [(0, leaf 8096), (1, leaf 8097)],
  branch [(0, leaf 8098), (1, leaf 8099)],
  branch [(0, leaf 8008), (1, leaf 8087)],
  branch [(0, leaf 8098), (1, leaf 8099)],
  branch [(0, leaf 8098), (1, leaf 8100)],
  branch [(0, leaf 8009), (1, leaf 8010)],
  branch [(0, leaf 8092), (1, leaf 8093)],
  branch [(0, leaf 8101), (2, leaf 8102)],
  branch [(0, leaf 8103), (1, leaf 8104)],
  branch [(0, leaf 8105), (1, leaf 8106)],
  branch [(0, leaf 8107), (1, leaf 8108)],
  branch [(0, leaf 8017), (1, leaf 8018)],
  branch [(0, leaf 8109), (1, leaf 8110)],
  branch [(0, leaf 8111), (1, leaf 8020)],
  branch [(0, leaf 8034), (1, leaf 8104)],
  branch [(0, leaf 8111), (1, leaf 8020)],
  branch [(0, leaf 8036), (1, leaf 8037)],
  branch [(0, leaf 8107), (1, leaf 8108)],
  branch [(0, leaf 8017), (1, leaf 8018)],
  branch [(0, leaf 8111), (1, leaf 8020)],
  branch [(0, leaf 8112), (2, leaf 8113)],
  branch [(0, leaf 8114), (128, leaf 8115), (129, leaf 8042), (131, leaf 8043)],
  branch [(0, leaf 8116), (1, leaf 8117)],
  branch [(0, leaf 8118), (1, leaf 8119)],
  branch [(0, leaf 8120), (1, leaf 8121)],
  branch [(0, leaf 8122), (1, leaf 8123)],
  branch [(0, leaf 8118), (1, leaf 8119)],
  branch [(0, leaf 8124), (1, leaf 8121)],
  branch [(0, leaf 8125), (1, leaf 8126)],
  branch [(0, leaf 8127), (1, leaf 8128)],
  branch [(0, leaf 8129), (1, leaf 8130)],
  branch [(0, leaf 8116), (1, leaf 8117)],
  branch [(0, leaf 8118), (1, leaf 8119)],
  branch [(0, leaf 8059), (1, leaf 8121)],
  branch [(0, leaf 8116), (1, leaf 8117)],
  branch [(0, leaf 8118), (1, leaf 8119)],
  branch [(0, leaf 8131), (1, leaf 8121)],
  branch [(0, leaf 8118), (1, leaf 8119)],
  branch [(0, leaf 8118), (1, leaf 8119)],
  branch [(0, leaf 8125), (1, leaf 8126)],
  branch [(0, leaf 8060), (1, leaf 8061)],
  branch [(0, leaf 8127), (1, leaf 8128)],
  branch [(0, leaf 8129), (1, leaf 8130)],
  branch [(0, leaf 8116), (1, leaf 8117)],
  branch [(0, leaf 8118), (1, leaf 8119)],
  branch [(0, leaf 8132), (2, leaf 8133)],
  branch [(0, leaf 8134), (128, leaf 8135), (129, leaf 8136), (131, leaf 8065)],
  branch [(0, leaf 8006), (1, leaf 8007)],
  branch [(0, leaf 7988), (1, leaf 7989)],
  branch [(0, leaf 7990), (1, leaf 7991)],
  branch [(0, leaf 7995), (1, leaf 7996)],
  branch [(0, leaf 7997), (1, leaf 8137)],
  branch [(0, leaf 8008), (1, leaf 7993)],
  branch [(0, leaf 7988), (1, leaf 7989)],
  branch [(0, leaf 7990), (1, leaf 7991)],
  branch [(0, leaf 7995), (1, leaf 7996)],
  branch [(0, leaf 7997), (1, leaf 8137)],
  branch [(0, leaf 7992), (1, leaf 7993)],
  branch [(0, leaf 7995), (1, leaf 7996)],
  branch [(0, leaf 8009), (1, leaf 8010)],
  branch [(0, leaf 8006), (1, leaf 8007)],
  branch [(0, leaf 8011), (2, leaf 8012)],
  branch [(0, leaf 8032), (1, leaf 8033)],
  branch [(0, leaf 8023), (1, leaf 8024)],
  branch [(0, leaf 8138), (1, leaf 8139)],
  branch [(0, leaf 8025), (1, leaf 8026)],
  branch [(0, leaf 8036), (1, leaf 8037)],
  branch [(0, leaf 8057), (1, leaf 8058)],
  branch [(0, leaf 8140), (1, leaf 8048)],
  branch [(0, leaf 8044), (1, leaf 8045)],
  branch [(0, leaf 8141), (1, leaf 8046)],
  branch [(0, leaf 8142), (1, leaf 8050)],
  branch [(0, leaf 8044), (1, leaf 8045)],
  branch [(0, leaf 8051), (1, leaf 8052)],
  branch [(0, leaf 8060), (1, leaf 8061)],
  branch [(0, leaf 8044), (1, leaf 8045)],
  branch [(0, leaf 8062), (128, leaf 8063), (129, leaf 8064), (131, leaf 8065)],
  branch [(0, leaf 8143), (1, leaf 8144)],
  branch [(0, leaf 8145), (1, leaf 8146)],
  branch [(0, leaf 8147), (1, leaf 8148)],
  branch [(0, leaf 8149), (1, leaf 8150)],
  branch [(0, leaf 8008), (1, leaf 8151)],
  branch [(0, leaf 8149), (1, leaf 8150)],
  branch [(0, leaf 8152), (1, leaf 8153)],
  branch [(0, leaf 8154), (1, leaf 8155)],
  branch [(0, leaf 8156), (1, leaf 8157)],
  branch [(0, leaf 8154), (1, leaf 8155)],
  branch [(0, leaf 8158), (64, leaf 8159), (65, leaf 8160), (67, leaf 8161)],
  branch [(0, leaf 8156), (1, leaf 8157)],
  branch [(0, leaf 8162), (1, leaf 8163)],
  branch [(0, leaf 8080), (1, leaf 8081)],
  branch [(0, leaf 8162), (1, leaf 8163)],
  branch [(0, leaf 8164), (2, leaf 8165)],
  branch [(0, leaf 8166), (1, leaf 8167)],
  branch [(0, leaf 8009), (1, leaf 8010)],
  branch [(0, leaf 8036), (1, leaf 8037)],
  branch [(0, leaf 8060), (1, leaf 8168)],
  branch [(0, leaf 8060), (1, leaf 8061)],
  branch [(0, leaf 8169), (2, leaf 8170)],
  branch [(0, leaf 8171), (1, leaf 8172)],
  branch [(0, leaf 8173), (1, leaf 8174)],
  branch [(0, leaf 8175), (1, leaf 8176), (2, leaf 8177), (3, leaf 8178), (7, leaf 8179), (15, leaf
    8180)],
  branch [(0, leaf 8181), (1, leaf 8182)],
  branch [(0, leaf 8183), (1, leaf 8184), (3, leaf 8185), (7, leaf 8186), (15, leaf 8180)],
  branch [(0, leaf 8181), (1, leaf 8182)],
  branch [(0, leaf 8187), (1, leaf 8188), (2, leaf 8189), (3, leaf 8178), (7, leaf 8190), (15, leaf
    8191)],
  branch [(0, leaf 8192), (1, leaf 8193)],
  branch [(0, leaf 8192), (1, leaf 8194), (3, leaf 8195), (7, leaf 8196), (15, leaf 8197)],
  branch [(0, leaf 8198), (1, leaf 8193)],
  branch [(0, leaf 8199), (1, leaf 8200)],
  branch [(0, leaf 8173), (1, leaf 8174)],
  branch [(0, leaf 8175), (1, leaf 8176), (2, leaf 8177), (3, leaf 8178), (7, leaf 8179), (15, leaf
    8180)],
  branch [(0, leaf 8181), (1, leaf 8182)],
  branch [(0, leaf 8201), (1, leaf 8202)],
  branch [(0, leaf 8192), (1, leaf 8193)],
  branch [(0, leaf 8199), (1, leaf 8200)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4224) (leaf 0))

private theorem checked4224_4228 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4228) :
    checkRoot i = true :=
  checkBlock_sound (start := 4224) (count := 4) rfl i hl hh
private theorem checked4228_4232 (i : Nat) (hl : 4228 ≤ i) (hh : i < 4232) :
    checkRoot i = true :=
  checkBlock_sound (start := 4228) (count := 4) rfl i hl hh
private theorem checked4224_4232 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4232) :
    checkRoot i = true :=
  replay_split checked4224_4228 checked4228_4232 i hl hh
private theorem checked4232_4236 (i : Nat) (hl : 4232 ≤ i) (hh : i < 4236) :
    checkRoot i = true :=
  checkBlock_sound (start := 4232) (count := 4) rfl i hl hh
private theorem checked4236_4240 (i : Nat) (hl : 4236 ≤ i) (hh : i < 4240) :
    checkRoot i = true :=
  checkBlock_sound (start := 4236) (count := 4) rfl i hl hh
private theorem checked4232_4240 (i : Nat) (hl : 4232 ≤ i) (hh : i < 4240) :
    checkRoot i = true :=
  replay_split checked4232_4236 checked4236_4240 i hl hh
private theorem checked4224_4240 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4240) :
    checkRoot i = true :=
  replay_split checked4224_4232 checked4232_4240 i hl hh
private theorem checked4240_4244 (i : Nat) (hl : 4240 ≤ i) (hh : i < 4244) :
    checkRoot i = true :=
  checkBlock_sound (start := 4240) (count := 4) rfl i hl hh
private theorem checked4244_4248 (i : Nat) (hl : 4244 ≤ i) (hh : i < 4248) :
    checkRoot i = true :=
  checkBlock_sound (start := 4244) (count := 4) rfl i hl hh
private theorem checked4240_4248 (i : Nat) (hl : 4240 ≤ i) (hh : i < 4248) :
    checkRoot i = true :=
  replay_split checked4240_4244 checked4244_4248 i hl hh
private theorem checked4248_4252 (i : Nat) (hl : 4248 ≤ i) (hh : i < 4252) :
    checkRoot i = true :=
  checkBlock_sound (start := 4248) (count := 4) rfl i hl hh
private theorem checked4252_4256 (i : Nat) (hl : 4252 ≤ i) (hh : i < 4256) :
    checkRoot i = true :=
  checkBlock_sound (start := 4252) (count := 4) rfl i hl hh
private theorem checked4248_4256 (i : Nat) (hl : 4248 ≤ i) (hh : i < 4256) :
    checkRoot i = true :=
  replay_split checked4248_4252 checked4252_4256 i hl hh
private theorem checked4240_4256 (i : Nat) (hl : 4240 ≤ i) (hh : i < 4256) :
    checkRoot i = true :=
  replay_split checked4240_4248 checked4248_4256 i hl hh
private theorem checked4224_4256 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4256) :
    checkRoot i = true :=
  replay_split checked4224_4240 checked4240_4256 i hl hh
private theorem checked4256_4260 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4260) :
    checkRoot i = true :=
  checkBlock_sound (start := 4256) (count := 4) rfl i hl hh
private theorem checked4260_4264 (i : Nat) (hl : 4260 ≤ i) (hh : i < 4264) :
    checkRoot i = true :=
  checkBlock_sound (start := 4260) (count := 4) rfl i hl hh
private theorem checked4256_4264 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4264) :
    checkRoot i = true :=
  replay_split checked4256_4260 checked4260_4264 i hl hh
private theorem checked4264_4268 (i : Nat) (hl : 4264 ≤ i) (hh : i < 4268) :
    checkRoot i = true :=
  checkBlock_sound (start := 4264) (count := 4) rfl i hl hh
private theorem checked4268_4272 (i : Nat) (hl : 4268 ≤ i) (hh : i < 4272) :
    checkRoot i = true :=
  checkBlock_sound (start := 4268) (count := 4) rfl i hl hh
private theorem checked4264_4272 (i : Nat) (hl : 4264 ≤ i) (hh : i < 4272) :
    checkRoot i = true :=
  replay_split checked4264_4268 checked4268_4272 i hl hh
private theorem checked4256_4272 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4272) :
    checkRoot i = true :=
  replay_split checked4256_4264 checked4264_4272 i hl hh
private theorem checked4272_4276 (i : Nat) (hl : 4272 ≤ i) (hh : i < 4276) :
    checkRoot i = true :=
  checkBlock_sound (start := 4272) (count := 4) rfl i hl hh
private theorem checked4276_4280 (i : Nat) (hl : 4276 ≤ i) (hh : i < 4280) :
    checkRoot i = true :=
  checkBlock_sound (start := 4276) (count := 4) rfl i hl hh
private theorem checked4272_4280 (i : Nat) (hl : 4272 ≤ i) (hh : i < 4280) :
    checkRoot i = true :=
  replay_split checked4272_4276 checked4276_4280 i hl hh
private theorem checked4280_4284 (i : Nat) (hl : 4280 ≤ i) (hh : i < 4284) :
    checkRoot i = true :=
  checkBlock_sound (start := 4280) (count := 4) rfl i hl hh
private theorem checked4284_4288 (i : Nat) (hl : 4284 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  checkBlock_sound (start := 4284) (count := 4) rfl i hl hh
private theorem checked4280_4288 (i : Nat) (hl : 4280 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  replay_split checked4280_4284 checked4284_4288 i hl hh
private theorem checked4272_4288 (i : Nat) (hl : 4272 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  replay_split checked4272_4280 checked4280_4288 i hl hh
private theorem checked4256_4288 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  replay_split checked4256_4272 checked4272_4288 i hl hh
private theorem checked4224_4288 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  replay_split checked4224_4256 checked4256_4288 i hl hh
private theorem checked4288_4292 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4292) :
    checkRoot i = true :=
  checkBlock_sound (start := 4288) (count := 4) rfl i hl hh
private theorem checked4292_4296 (i : Nat) (hl : 4292 ≤ i) (hh : i < 4296) :
    checkRoot i = true :=
  checkBlock_sound (start := 4292) (count := 4) rfl i hl hh
private theorem checked4288_4296 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4296) :
    checkRoot i = true :=
  replay_split checked4288_4292 checked4292_4296 i hl hh
private theorem checked4296_4300 (i : Nat) (hl : 4296 ≤ i) (hh : i < 4300) :
    checkRoot i = true :=
  checkBlock_sound (start := 4296) (count := 4) rfl i hl hh
private theorem checked4300_4304 (i : Nat) (hl : 4300 ≤ i) (hh : i < 4304) :
    checkRoot i = true :=
  checkBlock_sound (start := 4300) (count := 4) rfl i hl hh
private theorem checked4296_4304 (i : Nat) (hl : 4296 ≤ i) (hh : i < 4304) :
    checkRoot i = true :=
  replay_split checked4296_4300 checked4300_4304 i hl hh
private theorem checked4288_4304 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4304) :
    checkRoot i = true :=
  replay_split checked4288_4296 checked4296_4304 i hl hh
private theorem checked4304_4308 (i : Nat) (hl : 4304 ≤ i) (hh : i < 4308) :
    checkRoot i = true :=
  checkBlock_sound (start := 4304) (count := 4) rfl i hl hh
private theorem checked4308_4312 (i : Nat) (hl : 4308 ≤ i) (hh : i < 4312) :
    checkRoot i = true :=
  checkBlock_sound (start := 4308) (count := 4) rfl i hl hh
private theorem checked4304_4312 (i : Nat) (hl : 4304 ≤ i) (hh : i < 4312) :
    checkRoot i = true :=
  replay_split checked4304_4308 checked4308_4312 i hl hh
private theorem checked4312_4316 (i : Nat) (hl : 4312 ≤ i) (hh : i < 4316) :
    checkRoot i = true :=
  checkBlock_sound (start := 4312) (count := 4) rfl i hl hh
private theorem checked4316_4320 (i : Nat) (hl : 4316 ≤ i) (hh : i < 4320) :
    checkRoot i = true :=
  checkBlock_sound (start := 4316) (count := 4) rfl i hl hh
private theorem checked4312_4320 (i : Nat) (hl : 4312 ≤ i) (hh : i < 4320) :
    checkRoot i = true :=
  replay_split checked4312_4316 checked4316_4320 i hl hh
private theorem checked4304_4320 (i : Nat) (hl : 4304 ≤ i) (hh : i < 4320) :
    checkRoot i = true :=
  replay_split checked4304_4312 checked4312_4320 i hl hh
private theorem checked4288_4320 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4320) :
    checkRoot i = true :=
  replay_split checked4288_4304 checked4304_4320 i hl hh
private theorem checked4320_4324 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4324) :
    checkRoot i = true :=
  checkBlock_sound (start := 4320) (count := 4) rfl i hl hh
private theorem checked4324_4328 (i : Nat) (hl : 4324 ≤ i) (hh : i < 4328) :
    checkRoot i = true :=
  checkBlock_sound (start := 4324) (count := 4) rfl i hl hh
private theorem checked4320_4328 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4328) :
    checkRoot i = true :=
  replay_split checked4320_4324 checked4324_4328 i hl hh
private theorem checked4328_4332 (i : Nat) (hl : 4328 ≤ i) (hh : i < 4332) :
    checkRoot i = true :=
  checkBlock_sound (start := 4328) (count := 4) rfl i hl hh
private theorem checked4332_4336 (i : Nat) (hl : 4332 ≤ i) (hh : i < 4336) :
    checkRoot i = true :=
  checkBlock_sound (start := 4332) (count := 4) rfl i hl hh
private theorem checked4328_4336 (i : Nat) (hl : 4328 ≤ i) (hh : i < 4336) :
    checkRoot i = true :=
  replay_split checked4328_4332 checked4332_4336 i hl hh
private theorem checked4320_4336 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4336) :
    checkRoot i = true :=
  replay_split checked4320_4328 checked4328_4336 i hl hh
private theorem checked4336_4340 (i : Nat) (hl : 4336 ≤ i) (hh : i < 4340) :
    checkRoot i = true :=
  checkBlock_sound (start := 4336) (count := 4) rfl i hl hh
private theorem checked4340_4344 (i : Nat) (hl : 4340 ≤ i) (hh : i < 4344) :
    checkRoot i = true :=
  checkBlock_sound (start := 4340) (count := 4) rfl i hl hh
private theorem checked4336_4344 (i : Nat) (hl : 4336 ≤ i) (hh : i < 4344) :
    checkRoot i = true :=
  replay_split checked4336_4340 checked4340_4344 i hl hh
private theorem checked4344_4348 (i : Nat) (hl : 4344 ≤ i) (hh : i < 4348) :
    checkRoot i = true :=
  checkBlock_sound (start := 4344) (count := 4) rfl i hl hh
private theorem checked4348_4352 (i : Nat) (hl : 4348 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  checkBlock_sound (start := 4348) (count := 4) rfl i hl hh
private theorem checked4344_4352 (i : Nat) (hl : 4344 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4344_4348 checked4348_4352 i hl hh
private theorem checked4336_4352 (i : Nat) (hl : 4336 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4336_4344 checked4344_4352 i hl hh
private theorem checked4320_4352 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4320_4336 checked4336_4352 i hl hh
private theorem checked4288_4352 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4288_4320 checked4320_4352 i hl hh
private theorem checked4224_4352 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4224_4288 checked4288_4352 i hl hh

theorem covered (i : Nat) (hl : 4224 ≤ i)
    (hh : i < 4352) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4224_4352 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4224
