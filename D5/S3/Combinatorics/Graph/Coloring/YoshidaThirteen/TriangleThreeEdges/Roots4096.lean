/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots4096
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 4096. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4096

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 18975), (1, leaf 18961), (2, leaf 18976), (3, leaf 18977), (7, leaf 18978), (15, leaf 18979)],
  branch [(0, leaf 18980), (1, leaf 18957), (2, leaf 18981), (3, leaf 18982), (7, leaf 18983), (15, leaf 18984)],
  branch [(0, leaf 18985), (1, leaf 18957), (2, leaf 18986), (3, leaf 18959)],
  branch [(0, leaf 18960), (1, leaf 18987), (2, leaf 18952), (3, leaf 18988), (7, leaf 18989), (15, leaf 18990)],
  branch [(0, leaf 18039), (1, leaf 18991), (2, leaf 18972), (3, leaf 18947), (7, leaf 18992)],
  branch [(0, leaf 18970), (1, leaf 18971), (2, leaf 18972), (3, leaf 18973), (7, leaf 18974), (15, leaf 18955)],
  branch [(0, leaf 18975), (1, leaf 18993), (2, leaf 18976), (3, leaf 18994), (7, leaf 18995), (15, leaf 18990)],
  branch [(0, leaf 18980), (1, leaf 18957), (2, leaf 18981), (3, leaf 18982), (7, leaf 18983), (15, leaf 18984)],
  branch [(0, leaf 18996), (1, leaf 18991), (2, leaf 18976), (3, leaf 18997)],
  branch [(0, leaf 18985), (1, leaf 18957), (2, leaf 18986), (3, leaf 18959)],
  branch [(0, leaf 18998), (1, leaf 18999), (2, leaf 19000), (3, leaf 19001)],
  branch [(0, leaf 18970), (1, leaf 18991), (2, leaf 18972), (3, leaf 18962), (7, leaf 19002), (15, leaf 19003)],
  branch [(0, leaf 18980), (1, leaf 18999), (2, leaf 18981), (3, leaf 19004), (7, leaf 19005), (15, leaf 19006)],
  branch [(0, leaf 18985), (1, leaf 18965), (2, leaf 18986), (3, leaf 18967), (7, leaf 18968), (15, leaf 18969)],
  branch [(0, leaf 18998), (1, leaf 18965), (2, leaf 19000), (3, leaf 18967), (7, leaf 18968), (15, leaf 19007)],
  branch [(0, leaf 18996), (1, leaf 18991), (2, leaf 18976), (3, leaf 18977), (7, leaf 18978), (15, leaf 19008)],
  branch [(0, leaf 18985), (1, leaf 18957), (2, leaf 18986), (3, leaf 18982), (7, leaf 18983), (15, leaf 19009)],
  branch [(0, leaf 18998), (1, leaf 18999), (2, leaf 19000), (3, leaf 19004), (7, leaf 19005), (15, leaf 19010)],
  branch [(0, leaf 18998), (1, leaf 18965), (2, leaf 19011), (3, leaf 18967), (7, leaf 18968), (15, leaf 19012)],
  branch [(0, leaf 19013), (1, leaf 19014), (2, leaf 19015), (3, leaf 18959)],
  branch [(0, leaf 19016), (1, leaf 19017), (2, leaf 18946), (3, leaf 19018), (7, leaf 19019), (15, leaf 19020)],
  branch [(0, leaf 19021), (1, leaf 18951), (2, leaf 18952), (3, leaf 18953), (7, leaf 18954), (15, leaf 18955)],
  branch [(0, leaf 19022), (1, leaf 18971), (2, leaf 18972), (3, leaf 18959)],
  branch [(0, leaf 19023), (1, leaf 19024), (2, leaf 18976), (3, leaf 19025), (7, leaf 19026), (15, leaf 19020)],
  branch [(0, leaf 19027), (1, leaf 18957), (2, leaf 19028), (3, leaf 18959)],
  branch [(0, leaf 18944), (1, leaf 19029), (2, leaf 18946), (3, leaf 19001)],
  branch [(0, leaf 18079), (1, leaf 18951), (2, leaf 18952), (3, leaf 18953), (7, leaf 18954), (15, leaf 18955)],
  branch [(0, leaf 19030), (1, leaf 18971), (2, leaf 18972), (3, leaf 18959)],
  branch [(0, leaf 19031), (1, leaf 18993), (2, leaf 18976), (3, leaf 19001)],
  branch [(0, leaf 18956), (1, leaf 18957), (2, leaf 18958), (3, leaf 18959)],
  branch [(0, leaf 18960), (1, leaf 18987), (2, leaf 18952), (3, leaf 18988), (7, leaf 18989), (15, leaf 18990)],
  branch [(0, leaf 18039), (1, leaf 19032), (2, leaf 18972), (3, leaf 19033), (7, leaf 19034), (15, leaf 19020)],
  branch [(0, leaf 19035), (1, leaf 19024), (2, leaf 18976), (3, leaf 19025), (7, leaf 19026), (15, leaf 19020)],
  branch [(0, leaf 18964), (1, leaf 18965), (2, leaf 18966), (3, leaf 18967), (7, leaf 18968), (15, leaf 18969)],
  branch [(0, leaf 18970), (1, leaf 18971), (2, leaf 18972), (3, leaf 18973), (7, leaf 18974), (15, leaf 18955)],
  branch [(0, leaf 18975), (1, leaf 18993), (2, leaf 18976), (3, leaf 18994), (7, leaf 18995), (15, leaf 18990)],
  branch [(0, leaf 18980), (1, leaf 18957), (2, leaf 18981), (3, leaf 18982), (7, leaf 18983), (15, leaf 18984)],
  branch [(0, leaf 18996), (1, leaf 19024), (2, leaf 18976), (3, leaf 19025), (7, leaf 19026), (15, leaf 19020)],
  branch [(0, leaf 18985), (1, leaf 18957), (2, leaf 18986), (3, leaf 18959)],
  branch [(0, leaf 18998), (1, leaf 18965), (2, leaf 19000), (3, leaf 18967), (7, leaf 18968), (15, leaf 19007)],
  branch [(0, leaf 19036), (1, leaf 19037), (3, leaf 18959), (128, leaf 19038)],
  branch [(0, leaf 19039), (1, leaf 19014), (3, leaf 18959), (128, leaf 19040)],
  branch [(0, leaf 19041), (1, leaf 19017), (3, leaf 19018), (7, leaf 19019), (15, leaf 19020), (128, leaf 19042)],
  branch [(0, leaf 19043), (1, leaf 18951), (3, leaf 18953), (7, leaf 18954), (15, leaf 18955), (128, leaf 19044)],
  branch [(0, leaf 19045), (1, leaf 18971), (3, leaf 18959), (128, leaf 19046)],
  branch [(0, leaf 19047), (1, leaf 19024), (3, leaf 19025), (7, leaf 19026), (15, leaf 19020), (128, leaf 19048)],
  branch [(0, leaf 19049), (2, leaf 19050), (3, leaf 18959), (128, leaf 19051)],
  branch [(0, leaf 19052), (128, branch [(0, leaf 16596), (1, leaf 16597)]), (129, leaf 19053), (130, leaf 19054), (132, leaf 19055), (136, leaf 19056), (144, branch [(0, leaf 16598), (1, leaf 16599)]), (160, branch [(0, leaf 16600), (1, leaf 16601)]), (176, branch [(0, leaf 16598), (1, leaf 16599)]), (192, branch [(0, leaf 16602), (1, leaf 16603)]), (208, branch [(0, leaf 16598), (1, leaf 16599)]), (224, branch [(0, leaf 16600), (1, leaf 16601)]), (240, branch [(0, leaf 16598), (1, leaf 16599)])],
  branch [(0, leaf 19057), (1, leaf 19058), (2, leaf 19059), (3, leaf 19060), (7, leaf 19061), (15, leaf 19062), (31, leaf 19063)],
  branch [(0, leaf 19064), (1, leaf 19065), (2, leaf 19066), (3, leaf 19067)],
  branch [(0, leaf 19068), (1, leaf 19069), (2, leaf 19070), (3, leaf 19071)],
  branch [(0, leaf 19072), (1, leaf 19073), (2, leaf 19074), (3, leaf 19075)],
  branch [(0, leaf 19076), (1, leaf 19077), (2, leaf 19066), (3, leaf 19075)],
  branch [(0, leaf 19078), (1, leaf 19079), (2, leaf 19080), (3, leaf 19081)],
  branch [(0, leaf 19082), (1, leaf 19077), (2, leaf 19066), (3, leaf 19075)],
  branch [(0, leaf 19076), (1, leaf 19083), (2, leaf 19084), (3, leaf 17679)],
  branch [(0, leaf 19078), (1, leaf 19085), (2, leaf 19080), (3, leaf 19086), (7, leaf 19087)],
  branch [(0, leaf 19088), (1, leaf 19083), (2, leaf 19089), (3, leaf 19090)],
  branch [(0, leaf 19091), (1, leaf 19083), (3, leaf 17679), (4, leaf 19092)],
  branch [(0, leaf 19093), (1, leaf 19085), (2, leaf 19066), (3, leaf 19094)],
  branch [(0, leaf 19095), (1, leaf 19069), (2, leaf 19096), (3, leaf 19097)],
  branch [(0, leaf 19082), (1, leaf 19083), (2, leaf 19084), (3, leaf 19098)],
  branch [(0, leaf 19068), (1, leaf 19099), (2, leaf 19100), (3, leaf 19081)],
  branch [(0, leaf 19016), (1, leaf 19101), (2, leaf 19059), (3, leaf 19075)],
  branch [(0, leaf 19072), (1, leaf 19102), (2, leaf 19074), (3, leaf 19081)],
  branch [(0, leaf 19076), (1, leaf 19077), (2, leaf 19066), (3, leaf 19075)],
  branch [(0, leaf 19103), (1, leaf 19069), (3, leaf 19071), (4, leaf 19104)],
  branch [(0, leaf 19105), (1, leaf 19073), (3, leaf 19075), (32, leaf 19106)],
  branch [(0, leaf 19107), (1, leaf 19077), (3, leaf 19075), (4, leaf 19108)],
  branch [(0, leaf 19109), (1, leaf 19083), (3, leaf 19090), (4, leaf 19110)],
  branch [(0, leaf 19078), (1, leaf 19079), (2, leaf 19080), (3, leaf 19081)],
  branch [(0, leaf 19082), (1, leaf 19077), (2, leaf 19066), (3, leaf 19075)],
  branch [(0, leaf 19088), (1, leaf 19069), (2, leaf 19089), (3, leaf 19071)],
  branch [(0, leaf 19091), (1, leaf 19083), (3, leaf 17679), (4, leaf 19092)],
  branch [(0, leaf 19111), (1, leaf 19112), (3, leaf 19081), (128, leaf 19113)],
  branch [(0, leaf 19114), (1, leaf 19101), (3, leaf 19075), (128, leaf 19115)],
  branch [(0, leaf 19116), (1, leaf 19102), (3, leaf 19081), (128, leaf 19117)],
  branch [(0, leaf 19118), (1, leaf 19077), (3, leaf 19075), (128, leaf 19119)],
  branch [(0, leaf 19120), (2, leaf 19121), (3, leaf 19071), (128, leaf 19122)],
  branch [(0, leaf 19123), (128, branch [(0, leaf 16604), (1, leaf 16605), (3, leaf 16606)]), (129, leaf 19124), (130, leaf 19125), (132, leaf 19126), (136, leaf 19127), (144, branch [(0, leaf 16607), (1, leaf 16605), (3, leaf 16606)]), (160, branch [(0, leaf 16608), (1, leaf 16605), (3, leaf 16606)]), (176, branch [(0, leaf 16607), (1, leaf 16605), (3, leaf 16606)]), (192, branch [(0, leaf 16609), (1, leaf 16605), (3, leaf 16606)]), (208, branch [(0, leaf 16607), (1, leaf 16605), (3, leaf 16606)]), (224, branch [(0, leaf 16608), (1, leaf 16605), (3, leaf 16606)]), (240, branch [(0, leaf 16607), (1, leaf 16605), (3, leaf 16606)])],
  branch [(0, leaf 19128), (1, leaf 19129), (2, leaf 19130), (3, leaf 19131), (7, leaf 19132), (15, leaf 19133), (31, leaf 19134)],
  branch [(0, leaf 17069), (1, leaf 19135), (2, leaf 19136), (3, leaf 19137), (7, leaf 19138), (15, leaf 19139), (31, leaf 19140)],
  branch [(0, leaf 19141), (1, leaf 19135), (2, leaf 19142), (3, leaf 19143), (7, leaf 19132), (15, leaf 19144), (31, leaf 19134)],
  branch [(0, leaf 19145), (1, leaf 19146), (2, leaf 19130), (3, leaf 19147)],
  branch [(0, leaf 17069), (1, leaf 19148), (2, leaf 19136), (3, leaf 19149)],
  branch [(0, leaf 19128), (1, leaf 19150), (2, leaf 19130), (3, leaf 19151)],
  branch [(0, leaf 19152), (1, leaf 19153), (2, leaf 19136), (3, leaf 19151)],
  branch [(0, leaf 19154), (1, leaf 19155), (2, leaf 19156), (3, leaf 19157)],
  branch [(0, leaf 19158), (1, leaf 19159), (2, leaf 19160), (3, leaf 19147)],
  branch [(0, leaf 19161), (1, leaf 19153), (2, leaf 19136), (3, leaf 19151)],
  branch [(0, leaf 19162), (1, leaf 19163), (2, leaf 19164), (3, leaf 19165)],
  branch [(0, leaf 19152), (1, leaf 19155), (2, leaf 19166), (3, leaf 17468)],
  branch [(0, leaf 19158), (1, leaf 19167), (2, leaf 19160), (3, leaf 19131), (7, leaf 19168)],
  branch [(0, leaf 19161), (1, leaf 19153), (2, leaf 19136), (3, leaf 19151)],
  branch [(0, leaf 19169), (1, leaf 19155), (3, leaf 17468), (4, leaf 19170)],
  branch [(0, leaf 19171), (1, leaf 19167), (2, leaf 19136), (3, leaf 19172)],
  branch [(0, leaf 19161), (1, leaf 19155), (2, leaf 19166), (3, leaf 19173)],
  branch [(0, leaf 19174), (1, leaf 19175), (2, leaf 19176), (3, leaf 19147)],
  branch [(0, leaf 19154), (1, leaf 19177), (2, leaf 19142), (3, leaf 19151)],
  branch [(0, leaf 19162), (1, leaf 19146), (2, leaf 19130), (3, leaf 19147)],
  branch [(0, leaf 19152), (1, leaf 19153), (2, leaf 19136), (3, leaf 19151)],
  branch [(0, leaf 19178), (1, leaf 19163), (3, leaf 19165), (4, leaf 19179)],
  branch [(0, leaf 19128), (1, leaf 19150), (2, leaf 19130), (3, leaf 19151)],
  branch [(0, leaf 19180), (1, leaf 19153), (3, leaf 19151), (4, leaf 19181)],
  branch [(0, leaf 19158), (1, leaf 19159), (2, leaf 19160), (3, leaf 19147)],
  branch [(0, leaf 19161), (1, leaf 19153), (2, leaf 19136), (3, leaf 19151)],
  branch [(0, leaf 19169), (1, leaf 19155), (3, leaf 17468), (4, leaf 19170)],
  branch [(0, leaf 19182), (1, leaf 19183), (3, leaf 19147), (128, leaf 19184)],
  branch [(0, leaf 19185), (1, leaf 19177), (3, leaf 19151), (128, leaf 19186)],
  branch [(0, leaf 19187), (1, leaf 19146), (3, leaf 19147), (128, leaf 19188)],
  branch [(0, leaf 19189), (1, leaf 19153), (3, leaf 19151), (128, leaf 19190)],
  branch [(0, leaf 19191), (128, branch [(0, leaf 16610), (1, leaf 16611)]), (129, leaf 19192), (130, leaf 19193), (132, leaf 19194), (136, leaf 19195), (144, branch [(0, leaf 16612), (1, leaf 16613)]), (160, branch [(0, leaf 16614), (1, leaf 16615)]), (176, branch [(0, leaf 16612), (1, leaf 16613)]), (192, branch [(0, leaf 16616), (1, leaf 16617)]), (208, branch [(0, leaf 16612), (1, leaf 16613)]), (224, branch [(0, leaf 16614), (1, leaf 16615)]), (240, branch [(0, leaf 16612), (1, leaf 16613)])],
  branch [(0, leaf 19196), (1, leaf 19197), (2, leaf 19198), (3, leaf 19199)],
  branch [(0, leaf 19016), (1, leaf 19200), (2, leaf 19201), (3, leaf 19202)],
  branch [(0, leaf 19013), (1, leaf 18367), (2, leaf 19203), (3, leaf 19204)],
  branch [(0, leaf 19016), (1, leaf 19205), (2, leaf 19206), (3, leaf 19207)],
  branch [(0, leaf 19021), (1, leaf 19208), (2, leaf 19209), (3, leaf 19204)],
  branch [(0, leaf 19023), (1, leaf 19210), (2, leaf 19211), (3, leaf 19207)],
  branch [(0, leaf 19212), (1, leaf 19197), (3, leaf 19199), (4, leaf 19213)],
  branch [(0, leaf 19214), (1, leaf 19215), (2, leaf 19206), (3, leaf 19216)],
  branch [(0, leaf 19217), (1, leaf 19208), (3, leaf 19204), (64, leaf 19218)],
  branch [(0, leaf 19064), (1, leaf 19219), (2, leaf 19211), (3, leaf 19216)],
  branch [(0, leaf 19196), (1, leaf 19197), (2, leaf 19198), (3, leaf 19199)],
  branch [(0, leaf 19220), (1, leaf 19210), (3, leaf 19207), (4, leaf 19221)],
  branch [(0, leaf 19222), (1, leaf 19223), (3, leaf 19204), (64, leaf 19224)],
  branch [(0, leaf 19225), (1, leaf 19210), (2, leaf 19211), (3, leaf 19207)],
  branch [(0, leaf 19226), (1, leaf 19197), (3, leaf 19199), (64, leaf 19227)],
  branch [(0, leaf 19228), (1, leaf 19200), (3, leaf 19229), (4, leaf 19230)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 4096) (leaf 0))

private theorem checked4096_4100 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4100) :
    checkRoot i = true :=
  checkBlock_sound (start := 4096) (count := 4) (by decide +kernel) i hl hh
private theorem checked4100_4104 (i : Nat) (hl : 4100 ≤ i) (hh : i < 4104) :
    checkRoot i = true :=
  checkBlock_sound (start := 4100) (count := 4) (by decide +kernel) i hl hh
private theorem checked4096_4104 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4104) :
    checkRoot i = true :=
  replay_split checked4096_4100 checked4100_4104 i hl hh
private theorem checked4104_4108 (i : Nat) (hl : 4104 ≤ i) (hh : i < 4108) :
    checkRoot i = true :=
  checkBlock_sound (start := 4104) (count := 4) (by decide +kernel) i hl hh
private theorem checked4108_4112 (i : Nat) (hl : 4108 ≤ i) (hh : i < 4112) :
    checkRoot i = true :=
  checkBlock_sound (start := 4108) (count := 4) (by decide +kernel) i hl hh
private theorem checked4104_4112 (i : Nat) (hl : 4104 ≤ i) (hh : i < 4112) :
    checkRoot i = true :=
  replay_split checked4104_4108 checked4108_4112 i hl hh
private theorem checked4096_4112 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4112) :
    checkRoot i = true :=
  replay_split checked4096_4104 checked4104_4112 i hl hh
private theorem checked4112_4116 (i : Nat) (hl : 4112 ≤ i) (hh : i < 4116) :
    checkRoot i = true :=
  checkBlock_sound (start := 4112) (count := 4) (by decide +kernel) i hl hh
private theorem checked4116_4120 (i : Nat) (hl : 4116 ≤ i) (hh : i < 4120) :
    checkRoot i = true :=
  checkBlock_sound (start := 4116) (count := 4) (by decide +kernel) i hl hh
private theorem checked4112_4120 (i : Nat) (hl : 4112 ≤ i) (hh : i < 4120) :
    checkRoot i = true :=
  replay_split checked4112_4116 checked4116_4120 i hl hh
private theorem checked4120_4124 (i : Nat) (hl : 4120 ≤ i) (hh : i < 4124) :
    checkRoot i = true :=
  checkBlock_sound (start := 4120) (count := 4) (by decide +kernel) i hl hh
private theorem checked4124_4128 (i : Nat) (hl : 4124 ≤ i) (hh : i < 4128) :
    checkRoot i = true :=
  checkBlock_sound (start := 4124) (count := 4) (by decide +kernel) i hl hh
private theorem checked4120_4128 (i : Nat) (hl : 4120 ≤ i) (hh : i < 4128) :
    checkRoot i = true :=
  replay_split checked4120_4124 checked4124_4128 i hl hh
private theorem checked4112_4128 (i : Nat) (hl : 4112 ≤ i) (hh : i < 4128) :
    checkRoot i = true :=
  replay_split checked4112_4120 checked4120_4128 i hl hh
private theorem checked4096_4128 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4128) :
    checkRoot i = true :=
  replay_split checked4096_4112 checked4112_4128 i hl hh
private theorem checked4128_4132 (i : Nat) (hl : 4128 ≤ i) (hh : i < 4132) :
    checkRoot i = true :=
  checkBlock_sound (start := 4128) (count := 4) (by decide +kernel) i hl hh
private theorem checked4132_4136 (i : Nat) (hl : 4132 ≤ i) (hh : i < 4136) :
    checkRoot i = true :=
  checkBlock_sound (start := 4132) (count := 4) (by decide +kernel) i hl hh
private theorem checked4128_4136 (i : Nat) (hl : 4128 ≤ i) (hh : i < 4136) :
    checkRoot i = true :=
  replay_split checked4128_4132 checked4132_4136 i hl hh
private theorem checked4136_4140 (i : Nat) (hl : 4136 ≤ i) (hh : i < 4140) :
    checkRoot i = true :=
  checkBlock_sound (start := 4136) (count := 4) (by decide +kernel) i hl hh
private theorem checked4140_4144 (i : Nat) (hl : 4140 ≤ i) (hh : i < 4144) :
    checkRoot i = true :=
  checkBlock_sound (start := 4140) (count := 4) (by decide +kernel) i hl hh
private theorem checked4136_4144 (i : Nat) (hl : 4136 ≤ i) (hh : i < 4144) :
    checkRoot i = true :=
  replay_split checked4136_4140 checked4140_4144 i hl hh
private theorem checked4128_4144 (i : Nat) (hl : 4128 ≤ i) (hh : i < 4144) :
    checkRoot i = true :=
  replay_split checked4128_4136 checked4136_4144 i hl hh
private theorem checked4144_4148 (i : Nat) (hl : 4144 ≤ i) (hh : i < 4148) :
    checkRoot i = true :=
  checkBlock_sound (start := 4144) (count := 4) (by decide +kernel) i hl hh
private theorem checked4148_4152 (i : Nat) (hl : 4148 ≤ i) (hh : i < 4152) :
    checkRoot i = true :=
  checkBlock_sound (start := 4148) (count := 4) (by decide +kernel) i hl hh
private theorem checked4144_4152 (i : Nat) (hl : 4144 ≤ i) (hh : i < 4152) :
    checkRoot i = true :=
  replay_split checked4144_4148 checked4148_4152 i hl hh
private theorem checked4152_4156 (i : Nat) (hl : 4152 ≤ i) (hh : i < 4156) :
    checkRoot i = true :=
  checkBlock_sound (start := 4152) (count := 4) (by decide +kernel) i hl hh
private theorem checked4156_4160 (i : Nat) (hl : 4156 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  checkBlock_sound (start := 4156) (count := 4) (by decide +kernel) i hl hh
private theorem checked4152_4160 (i : Nat) (hl : 4152 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  replay_split checked4152_4156 checked4156_4160 i hl hh
private theorem checked4144_4160 (i : Nat) (hl : 4144 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  replay_split checked4144_4152 checked4152_4160 i hl hh
private theorem checked4128_4160 (i : Nat) (hl : 4128 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  replay_split checked4128_4144 checked4144_4160 i hl hh
private theorem checked4096_4160 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4160) :
    checkRoot i = true :=
  replay_split checked4096_4128 checked4128_4160 i hl hh
private theorem checked4160_4164 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4164) :
    checkRoot i = true :=
  checkBlock_sound (start := 4160) (count := 4) (by decide +kernel) i hl hh
private theorem checked4164_4168 (i : Nat) (hl : 4164 ≤ i) (hh : i < 4168) :
    checkRoot i = true :=
  checkBlock_sound (start := 4164) (count := 4) (by decide +kernel) i hl hh
private theorem checked4160_4168 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4168) :
    checkRoot i = true :=
  replay_split checked4160_4164 checked4164_4168 i hl hh
private theorem checked4168_4172 (i : Nat) (hl : 4168 ≤ i) (hh : i < 4172) :
    checkRoot i = true :=
  checkBlock_sound (start := 4168) (count := 4) (by decide +kernel) i hl hh
private theorem checked4172_4176 (i : Nat) (hl : 4172 ≤ i) (hh : i < 4176) :
    checkRoot i = true :=
  checkBlock_sound (start := 4172) (count := 4) (by decide +kernel) i hl hh
private theorem checked4168_4176 (i : Nat) (hl : 4168 ≤ i) (hh : i < 4176) :
    checkRoot i = true :=
  replay_split checked4168_4172 checked4172_4176 i hl hh
private theorem checked4160_4176 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4176) :
    checkRoot i = true :=
  replay_split checked4160_4168 checked4168_4176 i hl hh
private theorem checked4176_4180 (i : Nat) (hl : 4176 ≤ i) (hh : i < 4180) :
    checkRoot i = true :=
  checkBlock_sound (start := 4176) (count := 4) (by decide +kernel) i hl hh
private theorem checked4180_4184 (i : Nat) (hl : 4180 ≤ i) (hh : i < 4184) :
    checkRoot i = true :=
  checkBlock_sound (start := 4180) (count := 4) (by decide +kernel) i hl hh
private theorem checked4176_4184 (i : Nat) (hl : 4176 ≤ i) (hh : i < 4184) :
    checkRoot i = true :=
  replay_split checked4176_4180 checked4180_4184 i hl hh
private theorem checked4184_4188 (i : Nat) (hl : 4184 ≤ i) (hh : i < 4188) :
    checkRoot i = true :=
  checkBlock_sound (start := 4184) (count := 4) (by decide +kernel) i hl hh
private theorem checked4188_4192 (i : Nat) (hl : 4188 ≤ i) (hh : i < 4192) :
    checkRoot i = true :=
  checkBlock_sound (start := 4188) (count := 4) (by decide +kernel) i hl hh
private theorem checked4184_4192 (i : Nat) (hl : 4184 ≤ i) (hh : i < 4192) :
    checkRoot i = true :=
  replay_split checked4184_4188 checked4188_4192 i hl hh
private theorem checked4176_4192 (i : Nat) (hl : 4176 ≤ i) (hh : i < 4192) :
    checkRoot i = true :=
  replay_split checked4176_4184 checked4184_4192 i hl hh
private theorem checked4160_4192 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4192) :
    checkRoot i = true :=
  replay_split checked4160_4176 checked4176_4192 i hl hh
private theorem checked4192_4196 (i : Nat) (hl : 4192 ≤ i) (hh : i < 4196) :
    checkRoot i = true :=
  checkBlock_sound (start := 4192) (count := 4) (by decide +kernel) i hl hh
private theorem checked4196_4200 (i : Nat) (hl : 4196 ≤ i) (hh : i < 4200) :
    checkRoot i = true :=
  checkBlock_sound (start := 4196) (count := 4) (by decide +kernel) i hl hh
private theorem checked4192_4200 (i : Nat) (hl : 4192 ≤ i) (hh : i < 4200) :
    checkRoot i = true :=
  replay_split checked4192_4196 checked4196_4200 i hl hh
private theorem checked4200_4204 (i : Nat) (hl : 4200 ≤ i) (hh : i < 4204) :
    checkRoot i = true :=
  checkBlock_sound (start := 4200) (count := 4) (by decide +kernel) i hl hh
private theorem checked4204_4208 (i : Nat) (hl : 4204 ≤ i) (hh : i < 4208) :
    checkRoot i = true :=
  checkBlock_sound (start := 4204) (count := 4) (by decide +kernel) i hl hh
private theorem checked4200_4208 (i : Nat) (hl : 4200 ≤ i) (hh : i < 4208) :
    checkRoot i = true :=
  replay_split checked4200_4204 checked4204_4208 i hl hh
private theorem checked4192_4208 (i : Nat) (hl : 4192 ≤ i) (hh : i < 4208) :
    checkRoot i = true :=
  replay_split checked4192_4200 checked4200_4208 i hl hh
private theorem checked4208_4212 (i : Nat) (hl : 4208 ≤ i) (hh : i < 4212) :
    checkRoot i = true :=
  checkBlock_sound (start := 4208) (count := 4) (by decide +kernel) i hl hh
private theorem checked4212_4216 (i : Nat) (hl : 4212 ≤ i) (hh : i < 4216) :
    checkRoot i = true :=
  checkBlock_sound (start := 4212) (count := 4) (by decide +kernel) i hl hh
private theorem checked4208_4216 (i : Nat) (hl : 4208 ≤ i) (hh : i < 4216) :
    checkRoot i = true :=
  replay_split checked4208_4212 checked4212_4216 i hl hh
private theorem checked4216_4220 (i : Nat) (hl : 4216 ≤ i) (hh : i < 4220) :
    checkRoot i = true :=
  checkBlock_sound (start := 4216) (count := 4) (by decide +kernel) i hl hh
private theorem checked4220_4224 (i : Nat) (hl : 4220 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  checkBlock_sound (start := 4220) (count := 4) (by decide +kernel) i hl hh
private theorem checked4216_4224 (i : Nat) (hl : 4216 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4216_4220 checked4220_4224 i hl hh
private theorem checked4208_4224 (i : Nat) (hl : 4208 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4208_4216 checked4216_4224 i hl hh
private theorem checked4192_4224 (i : Nat) (hl : 4192 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4192_4208 checked4208_4224 i hl hh
private theorem checked4160_4224 (i : Nat) (hl : 4160 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4160_4192 checked4192_4224 i hl hh
private theorem checked4096_4224 (i : Nat) (hl : 4096 ≤ i) (hh : i < 4224) :
    checkRoot i = true :=
  replay_split checked4096_4160 checked4160_4224 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4096 ≤ i)
    (hh : i < 4224) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4096_4224 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4096
