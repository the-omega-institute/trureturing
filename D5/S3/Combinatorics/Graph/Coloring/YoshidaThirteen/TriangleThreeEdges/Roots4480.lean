/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots4480
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 4480. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4480

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 19884), (1, leaf 17508), (2, leaf 19881), (3, leaf 17510), (7, leaf 17511), (15, leaf 19885)],
  branch [(0, leaf 17498), (1, leaf 17499), (2, leaf 19880), (3, leaf 17501)],
  branch [(0, leaf 19871), (1, leaf 17499), (2, leaf 19886), (3, leaf 17503), (7, leaf 17504), (15, leaf 17505)],
  branch [(0, leaf 19887), (1, leaf 17506), (3, leaf 17501), (128, leaf 19888)],
  branch [(0, leaf 19878), (2, leaf 19886), (3, leaf 17501), (128, leaf 19879)],
  branch [(0, leaf 19889), (1, leaf 17550), (3, leaf 17551), (7, leaf 17552), (15, leaf 17548), (16, leaf 19890)],
  branch [(0, leaf 19891), (1, leaf 17553), (2, leaf 19636), (3, leaf 17554), (7, leaf 17555), (15, leaf 17548)],
  branch [(0, leaf 19892), (1, leaf 17545), (3, leaf 17546), (7, leaf 17547), (15, leaf 17548), (16, leaf 19893)],
  branch [(0, leaf 17584), (1, leaf 17583), (3, leaf 17582), (7, leaf 19628), (15, leaf 17561), (26, leaf 17586), (27, leaf 17585), (31, leaf 17564), (61, leaf 17587), (63, leaf 19894), (71, leaf 19632), (127, leaf 19895), (199, leaf 19896), (255, leaf 19897)],
  branch [(0, leaf 17544), (1, leaf 17545), (2, leaf 19636), (3, leaf 17546), (7, leaf 17547), (15, leaf 17548)],
  branch [(0, leaf 17616), (1, leaf 17553), (3, leaf 17554), (7, leaf 17555), (15, leaf 17548), (128, leaf 17617)],
  branch [(0, leaf 19898), (2, leaf 19899), (3, leaf 17546), (7, leaf 17547), (15, leaf 17548), (16, leaf 19900), (128, leaf 19901)],
  branch [(0, leaf 19794), (1, leaf 17629), (2, leaf 19796), (3, leaf 17624)],
  branch [(0, leaf 17644), (1, leaf 17629), (2, leaf 19796), (3, leaf 17624)],
  branch [(0, leaf 19902), (1, leaf 19903), (3, leaf 17624), (16, leaf 19904)],
  branch [(0, leaf 17647), (1, leaf 19905), (2, leaf 19796), (3, leaf 19906), (7, leaf 19907), (15, leaf 19820)],
  branch [(0, leaf 19908), (1, leaf 19903), (2, leaf 19909), (3, leaf 17624)],
  branch [(0, leaf 17621), (1, leaf 17622), (2, leaf 19769), (3, leaf 17624)],
  branch [(0, leaf 19828), (1, leaf 17629), (3, leaf 17624), (128, leaf 19829)],
  branch [(0, leaf 19910), (1, leaf 17683), (2, leaf 19911), (3, leaf 17679)],
  branch [(0, leaf 17699), (1, leaf 17700), (2, leaf 19911), (3, leaf 17701), (7, leaf 17702), (15, leaf 17703)],
  branch [(0, leaf 17715), (1, leaf 19912), (3, leaf 19913), (7, leaf 19914), (15, leaf 17719), (64, leaf 17705)],
  branch [(0, leaf 19915), (1, leaf 19916), (3, leaf 19917), (7, leaf 19918), (15, leaf 17703), (64, leaf 19919)],
  branch [(0, leaf 17724), (1, leaf 17694), (2, leaf 19909), (3, leaf 17679)],
  branch [(0, leaf 19920), (1, leaf 17677), (2, leaf 19921), (3, leaf 17679)],
  branch [(0, leaf 19922), (1, leaf 17683), (3, leaf 17679), (128, leaf 19923)],
  branch [(0, leaf 19924), (2, leaf 19925), (3, leaf 17682), (16, leaf 19926), (128, leaf 19927)],
  branch [(0, leaf 19928), (1, leaf 17767), (2, leaf 19836), (3, leaf 19929)],
  branch [(0, leaf 19930), (1, leaf 17761), (3, leaf 17762), (16, leaf 19931)],
  branch [(0, leaf 19932), (1, leaf 17776), (3, leaf 19929), (16, leaf 19904)],
  branch [(0, leaf 19851), (1, leaf 17761), (2, leaf 19852), (3, leaf 17762)],
  branch [(0, leaf 19933), (1, leaf 17767), (3, leaf 19929), (128, leaf 19934)],
  branch [(0, leaf 19935), (1, leaf 19936), (3, leaf 19937), (16, leaf 19938), (17, leaf 19939), (21, leaf 19940), (35, leaf 19941), (49, leaf 19942), (177, branch [(0, leaf 16658), (1, leaf 16659), (2, leaf 16660)]), (179, branch [(0, leaf 16658), (1, leaf 16661), (2, leaf 16660)]), (181, branch [(0, leaf 16662), (1, leaf 16663), (2, leaf 16660)]), (183, branch [(0, leaf 16662), (1, leaf 16664), (2, leaf 16660)]), (185, leaf 19943), (187, leaf 19944), (191, leaf 19945), (213, leaf 19946), (227, leaf 19947), (241, branch [(0, leaf 16658), (1, leaf 16659), (2, leaf 16660)]), (243, branch [(0, leaf 16658), (1, leaf 16661), (2, leaf 16660)]), (245, branch [(0, leaf 16665), (1, leaf 16663), (4, leaf 16666)]), (247, branch [(0, leaf 16667), (1, leaf 16664), (16, leaf 16668)]), (255, leaf 19948)],
  branch [(0, leaf 19949), (1, leaf 19950), (3, leaf 19951), (7, leaf 19952), (15, leaf 17302), (16, leaf 19953)],
  branch [(0, leaf 19954), (1, leaf 19955), (3, leaf 19956), (7, leaf 19957), (15, leaf 17302), (16, leaf 19958), (128, leaf 19959)],
  branch [(0, leaf 19928), (1, leaf 19960), (2, leaf 17986), (3, leaf 19961)],
  branch [(0, leaf 19962), (1, leaf 19960), (3, leaf 19961), (64, leaf 18000), (128, leaf 19963)],
  branch [(0, leaf 19964), (2, leaf 19965), (3, leaf 17983)],
  branch [(0, leaf 19966), (1, leaf 19955), (3, leaf 19929), (16, leaf 19967), (128, leaf 19968)],
  branch [(0, leaf 19969), (1, leaf 19970), (2, leaf 19971), (3, leaf 19972), (7, leaf 19973), (15, leaf 19974), (31, leaf 18038)],
  branch [(0, leaf 19975), (1, leaf 19970), (2, leaf 19971), (3, leaf 19976), (7, leaf 19973), (15, leaf 19977), (31, leaf 18045)],
  branch [(0, leaf 19969), (1, leaf 19970), (2, leaf 19971), (3, leaf 19972), (7, leaf 19973), (15, leaf 18088)],
  branch [(0, leaf 18039), (1, leaf 18089), (2, leaf 18041), (3, leaf 19978), (7, leaf 19979), (15, leaf 18092)],
  branch [(0, leaf 18046), (1, leaf 18093), (2, leaf 19980), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 18053), (1, leaf 18054), (2, leaf 18041), (3, leaf 19981), (7, leaf 19982), (15, leaf 18057)],
  branch [(0, leaf 19969), (1, leaf 18098), (2, leaf 19971), (3, leaf 19983), (7, leaf 18100), (15, leaf 18101)],
  branch [(0, leaf 18039), (1, leaf 18040), (2, leaf 18041), (3, leaf 19976), (7, leaf 18102)],
  branch [(0, leaf 18046), (1, leaf 18103), (2, leaf 19980), (3, leaf 18104)],
  branch [(0, leaf 18053), (1, leaf 18054), (2, leaf 18041), (3, leaf 19981), (7, leaf 19982), (15, leaf 18057)],
  branch [(0, leaf 18364), (1, leaf 18103), (2, leaf 19980), (3, leaf 18105), (7, leaf 18106), (15, leaf 18101)],
  branch [(0, leaf 19984), (1, leaf 18040), (2, leaf 19980), (3, leaf 18087)],
  branch [(0, leaf 18357), (1, leaf 18107), (2, leaf 19985), (3, leaf 18104)],
  branch [(0, leaf 18053), (1, leaf 18040), (2, leaf 18041), (3, leaf 19972), (7, leaf 19986), (15, leaf 18109)],
  branch [(0, leaf 18364), (1, leaf 18103), (2, leaf 19980), (3, leaf 18105), (7, leaf 18106), (15, leaf 18101)],
  branch [(0, leaf 19984), (1, leaf 18093), (2, leaf 19980), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 18046), (1, leaf 18071), (2, leaf 19985), (3, leaf 18073), (7, leaf 18074), (15, leaf 18097)],
  branch [(0, leaf 19984), (1, leaf 18040), (2, leaf 19980), (3, leaf 18067), (7, leaf 18068), (15, leaf 18069)],
  branch [(0, leaf 18364), (1, leaf 18107), (2, leaf 19985), (3, leaf 18110), (7, leaf 18111), (15, leaf 18112)],
  branch [(0, leaf 19984), (1, leaf 18071), (2, leaf 19987), (3, leaf 18073), (7, leaf 18074), (15, leaf 18075)],
  branch [(0, leaf 19988), (1, leaf 19989), (2, leaf 19990), (3, leaf 18084)],
  branch [(0, leaf 19991), (1, leaf 18117), (2, leaf 19971), (3, leaf 19992), (7, leaf 18119), (15, leaf 18092)],
  branch [(0, leaf 19993), (1, leaf 18080), (2, leaf 19994), (3, leaf 19995), (7, leaf 18082), (15, leaf 18057)],
  branch [(0, leaf 19996), (1, leaf 18054), (2, leaf 18041), (3, leaf 18084)],
  branch [(0, leaf 19997), (1, leaf 18093), (3, leaf 18094), (4, leaf 19998), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 19975), (1, leaf 18123), (2, leaf 19971), (3, leaf 18104)],
  branch [(0, leaf 19999), (1, leaf 18080), (2, leaf 19990), (3, leaf 19995), (7, leaf 18082), (15, leaf 18057)],
  branch [(0, leaf 18083), (1, leaf 18054), (2, leaf 18041), (3, leaf 18084)],
  branch [(0, leaf 18357), (1, leaf 18103), (2, leaf 19980), (3, leaf 18104)],
  branch [(0, leaf 19969), (1, leaf 18098), (2, leaf 19971), (3, leaf 19983), (7, leaf 18100), (15, leaf 18101)],
  branch [(0, leaf 18039), (1, leaf 18089), (2, leaf 18041), (3, leaf 19978), (7, leaf 19979), (15, leaf 18092)],
  branch [(0, leaf 18046), (1, leaf 18093), (2, leaf 19980), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 18053), (1, leaf 18054), (2, leaf 18041), (3, leaf 19981), (7, leaf 19982), (15, leaf 18057)],
  branch [(0, leaf 18364), (1, leaf 18103), (2, leaf 19980), (3, leaf 18105), (7, leaf 18106), (15, leaf 18101)],
  branch [(0, leaf 19984), (1, leaf 18093), (2, leaf 19980), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 20000), (1, leaf 18071), (3, leaf 18073), (4, leaf 20001), (7, leaf 18074), (15, leaf 18097)],
  branch [(0, leaf 20002), (1, leaf 20003), (3, leaf 18084), (128, leaf 20004)],
  branch [(0, leaf 20005), (1, leaf 19989), (3, leaf 18084), (128, leaf 20006)],
  branch [(0, leaf 20007), (1, leaf 18117), (3, leaf 19992), (7, leaf 18119), (15, leaf 18092), (128, leaf 20008)],
  branch [(0, leaf 20009), (1, leaf 18080), (2, leaf 20010), (3, leaf 19995), (7, leaf 18082), (15, leaf 18057), (128, leaf 20011)],
  branch [(0, leaf 18133), (1, leaf 18054), (3, leaf 18084), (128, leaf 18134)],
  branch [(0, leaf 20012), (1, leaf 18093), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092), (128, leaf 20013)],
  branch [(0, leaf 20014), (128, branch [(0, leaf 16669), (1, leaf 16500)]), (129, leaf 18138), (130, leaf 18139), (132, leaf 18140), (136, leaf 18141), (144, branch [(0, leaf 16523), (1, leaf 16502)]), (160, branch [(0, leaf 16670), (1, leaf 16504)]), (176, branch [(0, leaf 16523), (1, leaf 16502)]), (192, branch [(0, leaf 16671), (1, leaf 16506)]), (208, branch [(0, leaf 16523), (1, leaf 16502)]), (224, branch [(0, leaf 16670), (1, leaf 16504)]), (240, branch [(0, leaf 16523), (1, leaf 16502)])],
  branch [(0, leaf 18347), (1, leaf 18348), (2, leaf 18349), (3, leaf 18350), (7, leaf 18351), (15, leaf 20015), (31, leaf 18353)],
  branch [(0, leaf 20016), (1, leaf 18354), (2, leaf 18368), (3, leaf 18356)],
  branch [(0, leaf 18357), (1, leaf 18358), (2, leaf 18359), (3, leaf 18360)],
  branch [(0, leaf 20017), (1, leaf 18362), (2, leaf 20018), (3, leaf 18356)],
  branch [(0, leaf 18364), (1, leaf 18365), (2, leaf 18359), (3, leaf 18366)],
  branch [(0, leaf 19988), (1, leaf 18367), (2, leaf 18368), (3, leaf 18356)],
  branch [(0, leaf 19993), (1, leaf 18354), (2, leaf 18493), (3, leaf 18356)],
  branch [(0, leaf 18347), (1, leaf 18369), (2, leaf 18349), (3, leaf 18370)],
  branch [(0, leaf 20016), (1, leaf 18354), (2, leaf 18368), (3, leaf 18356)],
  branch [(0, leaf 18357), (1, leaf 18373), (2, leaf 18359), (3, leaf 18370)],
  branch [(0, leaf 20019), (1, leaf 18362), (3, leaf 18356), (128, leaf 20020)],
  branch [(0, leaf 18364), (1, leaf 18365), (2, leaf 18359), (3, leaf 18366)],
  branch [(0, leaf 20002), (1, leaf 18377), (3, leaf 18356), (128, leaf 20004)],
  branch [(0, leaf 20021), (1, leaf 18367), (3, leaf 18356), (128, leaf 20022)],
  branch [(0, leaf 20023), (1, leaf 18354), (2, leaf 20024), (3, leaf 18356), (128, leaf 20025)],
  branch [(0, leaf 20026), (128, branch [(0, leaf 16669), (1, leaf 16522)]), (129, leaf 18384), (130, leaf 18385), (132, leaf 18386), (136, leaf 18387), (144, branch [(0, leaf 16523), (1, leaf 16524)]), (160, branch [(0, leaf 16525), (1, leaf 16526)]), (176, branch [(0, leaf 16523), (1, leaf 16524)]), (192, branch [(0, leaf 16671), (1, leaf 16528)]), (208, branch [(0, leaf 16523), (1, leaf 16524)]), (224, branch [(0, leaf 16525), (1, leaf 16526)]), (240, branch [(0, leaf 16523), (1, leaf 16524)])],
  branch [(0, leaf 19991), (1, leaf 18401), (2, leaf 19971), (3, leaf 18397)],
  branch [(0, leaf 20027), (1, leaf 18389), (3, leaf 20028), (7, leaf 18391), (15, leaf 18392), (16, leaf 20029)],
  branch [(0, leaf 20030), (1, leaf 18396), (3, leaf 18397), (16, leaf 20031)],
  branch [(0, leaf 19969), (1, leaf 18389), (2, leaf 19971), (3, leaf 20028), (7, leaf 18391), (15, leaf 18392)],
  branch [(0, leaf 20032), (1, leaf 18394), (2, leaf 19971), (3, leaf 18395)],
  branch [(0, leaf 18046), (1, leaf 18396), (2, leaf 20033), (3, leaf 18397)],
  branch [(0, leaf 20034), (1, leaf 18408), (3, leaf 18397), (16, leaf 20035)],
  branch [(0, leaf 20036), (1, leaf 20037), (3, leaf 18397), (16, leaf 20029), (128, leaf 20038)],
  branch [(0, leaf 20007), (1, leaf 18401), (3, leaf 18397), (128, leaf 20008)],
  branch [(0, leaf 20039), (1, leaf 20040), (3, leaf 18415), (16, leaf 20041)],
  branch [(0, leaf 19991), (1, leaf 18416), (2, leaf 20042), (3, leaf 18412)],
  branch [(0, leaf 20043), (1, leaf 18417), (2, leaf 18411), (3, leaf 18415)],
  branch [(0, leaf 20030), (1, leaf 18418), (3, leaf 18412), (16, leaf 20044)],
  branch [(0, leaf 20045), (1, leaf 20046), (3, leaf 18421), (16, leaf 20047)],
  branch [(0, leaf 20048), (1, leaf 20046), (3, leaf 18421), (16, leaf 20049)],
  branch [(0, leaf 18431), (1, leaf 18410), (3, leaf 18412), (64, leaf 20050)],
  branch [(0, leaf 20051), (1, leaf 20052), (3, leaf 18415), (16, leaf 20053), (128, leaf 20054)],
  branch [(0, leaf 20055), (1, leaf 18416), (3, leaf 18412), (128, leaf 20056)],
  branch [(0, leaf 20057), (1, leaf 18418), (3, leaf 18412)],
  branch [(0, leaf 20058), (2, leaf 20059), (3, leaf 18421)],
  branch [(0, leaf 20060), (128, branch [(0, leaf 16672), (1, leaf 16673), (3, leaf 16530)]), (129, leaf 20061), (130, leaf 18450), (132, leaf 18451), (136, leaf 18281), (144, branch [(0, leaf 16674), (1, leaf 16673), (3, leaf 16530)]), (160, branch [(0, leaf 16675), (1, leaf 16673), (3, leaf 16530)]), (176, branch [(0, leaf 16674), (1, leaf 16673), (3, leaf 16530)]), (192, branch [(0, leaf 16676), (1, leaf 16673), (3, leaf 16530)]), (208, branch [(0, leaf 16674), (1, leaf 16673), (3, leaf 16530)]), (224, branch [(0, leaf 16675), (1, leaf 16673), (3, leaf 16530)]), (240, branch [(0, leaf 16674), (1, leaf 16673), (3, leaf 16530)])],
  branch [(0, leaf 18171), (1, leaf 18147), (2, leaf 20062), (3, leaf 18145)],
  branch [(0, leaf 20063), (1, leaf 20064), (3, leaf 20065), (7, leaf 20066), (15, leaf 18153), (16, leaf 20067)],
  branch [(0, leaf 20068), (16, leaf 20069), (48, leaf 20070), (64, leaf 20071), (112, leaf 20072), (240, branch [(0, leaf 16677), (16, leaf 16678), (48, leaf 16679), (112, leaf 16680), (240, leaf 16681), (496, leaf 16682)]), (241, leaf 20073), (242, leaf 20074), (243, leaf 18145), (244, leaf 20075), (248, leaf 20076)],
  branch [(0, leaf 20077), (1, leaf 20078), (3, leaf 18145), (16, leaf 20067), (128, leaf 20079)],
  branch [(0, leaf 20039), (1, leaf 20080), (3, leaf 18471), (16, leaf 20041)],
  branch [(0, leaf 20081), (1, leaf 20082), (3, leaf 20083), (7, leaf 20084), (15, leaf 18246), (16, leaf 20053)],
  branch [(0, leaf 20085), (1, leaf 20086), (3, leaf 20087), (7, leaf 18469), (16, leaf 20053)],
  branch [(0, leaf 20088), (1, leaf 20089), (3, leaf 18471), (16, leaf 20090)],
  branch [(0, leaf 20091), (16, leaf 20092), (32, leaf 20093), (48, leaf 20094), (112, leaf 20095), (240, branch [(0, leaf 16683), (16, leaf 16684), (48, leaf 16685), (112, leaf 16686), (240, leaf 16687), (496, leaf 16688)]), (241, leaf 20089), (242, leaf 20096), (243, leaf 20097), (244, leaf 20098), (247, leaf 18469), (248, leaf 20099)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 4480) (leaf 0))

private theorem checked4480_4484 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4484) :
    checkRoot i = true :=
  checkBlock_sound (start := 4480) (count := 4) (by decide +kernel) i hl hh
private theorem checked4484_4488 (i : Nat) (hl : 4484 ≤ i) (hh : i < 4488) :
    checkRoot i = true :=
  checkBlock_sound (start := 4484) (count := 4) (by decide +kernel) i hl hh
private theorem checked4480_4488 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4488) :
    checkRoot i = true :=
  replay_split checked4480_4484 checked4484_4488 i hl hh
private theorem checked4488_4492 (i : Nat) (hl : 4488 ≤ i) (hh : i < 4492) :
    checkRoot i = true :=
  checkBlock_sound (start := 4488) (count := 4) (by decide +kernel) i hl hh
private theorem checked4492_4496 (i : Nat) (hl : 4492 ≤ i) (hh : i < 4496) :
    checkRoot i = true :=
  checkBlock_sound (start := 4492) (count := 4) (by decide +kernel) i hl hh
private theorem checked4488_4496 (i : Nat) (hl : 4488 ≤ i) (hh : i < 4496) :
    checkRoot i = true :=
  replay_split checked4488_4492 checked4492_4496 i hl hh
private theorem checked4480_4496 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4496) :
    checkRoot i = true :=
  replay_split checked4480_4488 checked4488_4496 i hl hh
private theorem checked4496_4500 (i : Nat) (hl : 4496 ≤ i) (hh : i < 4500) :
    checkRoot i = true :=
  checkBlock_sound (start := 4496) (count := 4) (by decide +kernel) i hl hh
private theorem checked4500_4504 (i : Nat) (hl : 4500 ≤ i) (hh : i < 4504) :
    checkRoot i = true :=
  checkBlock_sound (start := 4500) (count := 4) (by decide +kernel) i hl hh
private theorem checked4496_4504 (i : Nat) (hl : 4496 ≤ i) (hh : i < 4504) :
    checkRoot i = true :=
  replay_split checked4496_4500 checked4500_4504 i hl hh
private theorem checked4504_4508 (i : Nat) (hl : 4504 ≤ i) (hh : i < 4508) :
    checkRoot i = true :=
  checkBlock_sound (start := 4504) (count := 4) (by decide +kernel) i hl hh
private theorem checked4508_4512 (i : Nat) (hl : 4508 ≤ i) (hh : i < 4512) :
    checkRoot i = true :=
  checkBlock_sound (start := 4508) (count := 4) (by decide +kernel) i hl hh
private theorem checked4504_4512 (i : Nat) (hl : 4504 ≤ i) (hh : i < 4512) :
    checkRoot i = true :=
  replay_split checked4504_4508 checked4508_4512 i hl hh
private theorem checked4496_4512 (i : Nat) (hl : 4496 ≤ i) (hh : i < 4512) :
    checkRoot i = true :=
  replay_split checked4496_4504 checked4504_4512 i hl hh
private theorem checked4480_4512 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4512) :
    checkRoot i = true :=
  replay_split checked4480_4496 checked4496_4512 i hl hh
private theorem checked4512_4516 (i : Nat) (hl : 4512 ≤ i) (hh : i < 4516) :
    checkRoot i = true :=
  checkBlock_sound (start := 4512) (count := 4) (by decide +kernel) i hl hh
private theorem checked4516_4520 (i : Nat) (hl : 4516 ≤ i) (hh : i < 4520) :
    checkRoot i = true :=
  checkBlock_sound (start := 4516) (count := 4) (by decide +kernel) i hl hh
private theorem checked4512_4520 (i : Nat) (hl : 4512 ≤ i) (hh : i < 4520) :
    checkRoot i = true :=
  replay_split checked4512_4516 checked4516_4520 i hl hh
private theorem checked4520_4524 (i : Nat) (hl : 4520 ≤ i) (hh : i < 4524) :
    checkRoot i = true :=
  checkBlock_sound (start := 4520) (count := 4) (by decide +kernel) i hl hh
private theorem checked4524_4528 (i : Nat) (hl : 4524 ≤ i) (hh : i < 4528) :
    checkRoot i = true :=
  checkBlock_sound (start := 4524) (count := 4) (by decide +kernel) i hl hh
private theorem checked4520_4528 (i : Nat) (hl : 4520 ≤ i) (hh : i < 4528) :
    checkRoot i = true :=
  replay_split checked4520_4524 checked4524_4528 i hl hh
private theorem checked4512_4528 (i : Nat) (hl : 4512 ≤ i) (hh : i < 4528) :
    checkRoot i = true :=
  replay_split checked4512_4520 checked4520_4528 i hl hh
private theorem checked4528_4532 (i : Nat) (hl : 4528 ≤ i) (hh : i < 4532) :
    checkRoot i = true :=
  checkBlock_sound (start := 4528) (count := 4) (by decide +kernel) i hl hh
private theorem checked4532_4536 (i : Nat) (hl : 4532 ≤ i) (hh : i < 4536) :
    checkRoot i = true :=
  checkBlock_sound (start := 4532) (count := 4) (by decide +kernel) i hl hh
private theorem checked4528_4536 (i : Nat) (hl : 4528 ≤ i) (hh : i < 4536) :
    checkRoot i = true :=
  replay_split checked4528_4532 checked4532_4536 i hl hh
private theorem checked4536_4540 (i : Nat) (hl : 4536 ≤ i) (hh : i < 4540) :
    checkRoot i = true :=
  checkBlock_sound (start := 4536) (count := 4) (by decide +kernel) i hl hh
private theorem checked4540_4544 (i : Nat) (hl : 4540 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  checkBlock_sound (start := 4540) (count := 4) (by decide +kernel) i hl hh
private theorem checked4536_4544 (i : Nat) (hl : 4536 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  replay_split checked4536_4540 checked4540_4544 i hl hh
private theorem checked4528_4544 (i : Nat) (hl : 4528 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  replay_split checked4528_4536 checked4536_4544 i hl hh
private theorem checked4512_4544 (i : Nat) (hl : 4512 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  replay_split checked4512_4528 checked4528_4544 i hl hh
private theorem checked4480_4544 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  replay_split checked4480_4512 checked4512_4544 i hl hh
private theorem checked4544_4548 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4548) :
    checkRoot i = true :=
  checkBlock_sound (start := 4544) (count := 4) (by decide +kernel) i hl hh
private theorem checked4548_4552 (i : Nat) (hl : 4548 ≤ i) (hh : i < 4552) :
    checkRoot i = true :=
  checkBlock_sound (start := 4548) (count := 4) (by decide +kernel) i hl hh
private theorem checked4544_4552 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4552) :
    checkRoot i = true :=
  replay_split checked4544_4548 checked4548_4552 i hl hh
private theorem checked4552_4556 (i : Nat) (hl : 4552 ≤ i) (hh : i < 4556) :
    checkRoot i = true :=
  checkBlock_sound (start := 4552) (count := 4) (by decide +kernel) i hl hh
private theorem checked4556_4560 (i : Nat) (hl : 4556 ≤ i) (hh : i < 4560) :
    checkRoot i = true :=
  checkBlock_sound (start := 4556) (count := 4) (by decide +kernel) i hl hh
private theorem checked4552_4560 (i : Nat) (hl : 4552 ≤ i) (hh : i < 4560) :
    checkRoot i = true :=
  replay_split checked4552_4556 checked4556_4560 i hl hh
private theorem checked4544_4560 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4560) :
    checkRoot i = true :=
  replay_split checked4544_4552 checked4552_4560 i hl hh
private theorem checked4560_4564 (i : Nat) (hl : 4560 ≤ i) (hh : i < 4564) :
    checkRoot i = true :=
  checkBlock_sound (start := 4560) (count := 4) (by decide +kernel) i hl hh
private theorem checked4564_4568 (i : Nat) (hl : 4564 ≤ i) (hh : i < 4568) :
    checkRoot i = true :=
  checkBlock_sound (start := 4564) (count := 4) (by decide +kernel) i hl hh
private theorem checked4560_4568 (i : Nat) (hl : 4560 ≤ i) (hh : i < 4568) :
    checkRoot i = true :=
  replay_split checked4560_4564 checked4564_4568 i hl hh
private theorem checked4568_4572 (i : Nat) (hl : 4568 ≤ i) (hh : i < 4572) :
    checkRoot i = true :=
  checkBlock_sound (start := 4568) (count := 4) (by decide +kernel) i hl hh
private theorem checked4572_4576 (i : Nat) (hl : 4572 ≤ i) (hh : i < 4576) :
    checkRoot i = true :=
  checkBlock_sound (start := 4572) (count := 4) (by decide +kernel) i hl hh
private theorem checked4568_4576 (i : Nat) (hl : 4568 ≤ i) (hh : i < 4576) :
    checkRoot i = true :=
  replay_split checked4568_4572 checked4572_4576 i hl hh
private theorem checked4560_4576 (i : Nat) (hl : 4560 ≤ i) (hh : i < 4576) :
    checkRoot i = true :=
  replay_split checked4560_4568 checked4568_4576 i hl hh
private theorem checked4544_4576 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4576) :
    checkRoot i = true :=
  replay_split checked4544_4560 checked4560_4576 i hl hh
private theorem checked4576_4580 (i : Nat) (hl : 4576 ≤ i) (hh : i < 4580) :
    checkRoot i = true :=
  checkBlock_sound (start := 4576) (count := 4) (by decide +kernel) i hl hh
private theorem checked4580_4584 (i : Nat) (hl : 4580 ≤ i) (hh : i < 4584) :
    checkRoot i = true :=
  checkBlock_sound (start := 4580) (count := 4) (by decide +kernel) i hl hh
private theorem checked4576_4584 (i : Nat) (hl : 4576 ≤ i) (hh : i < 4584) :
    checkRoot i = true :=
  replay_split checked4576_4580 checked4580_4584 i hl hh
private theorem checked4584_4588 (i : Nat) (hl : 4584 ≤ i) (hh : i < 4588) :
    checkRoot i = true :=
  checkBlock_sound (start := 4584) (count := 4) (by decide +kernel) i hl hh
private theorem checked4588_4592 (i : Nat) (hl : 4588 ≤ i) (hh : i < 4592) :
    checkRoot i = true :=
  checkBlock_sound (start := 4588) (count := 4) (by decide +kernel) i hl hh
private theorem checked4584_4592 (i : Nat) (hl : 4584 ≤ i) (hh : i < 4592) :
    checkRoot i = true :=
  replay_split checked4584_4588 checked4588_4592 i hl hh
private theorem checked4576_4592 (i : Nat) (hl : 4576 ≤ i) (hh : i < 4592) :
    checkRoot i = true :=
  replay_split checked4576_4584 checked4584_4592 i hl hh
private theorem checked4592_4596 (i : Nat) (hl : 4592 ≤ i) (hh : i < 4596) :
    checkRoot i = true :=
  checkBlock_sound (start := 4592) (count := 4) (by decide +kernel) i hl hh
private theorem checked4596_4600 (i : Nat) (hl : 4596 ≤ i) (hh : i < 4600) :
    checkRoot i = true :=
  checkBlock_sound (start := 4596) (count := 4) (by decide +kernel) i hl hh
private theorem checked4592_4600 (i : Nat) (hl : 4592 ≤ i) (hh : i < 4600) :
    checkRoot i = true :=
  replay_split checked4592_4596 checked4596_4600 i hl hh
private theorem checked4600_4604 (i : Nat) (hl : 4600 ≤ i) (hh : i < 4604) :
    checkRoot i = true :=
  checkBlock_sound (start := 4600) (count := 4) (by decide +kernel) i hl hh
private theorem checked4604_4608 (i : Nat) (hl : 4604 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  checkBlock_sound (start := 4604) (count := 4) (by decide +kernel) i hl hh
private theorem checked4600_4608 (i : Nat) (hl : 4600 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4600_4604 checked4604_4608 i hl hh
private theorem checked4592_4608 (i : Nat) (hl : 4592 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4592_4600 checked4600_4608 i hl hh
private theorem checked4576_4608 (i : Nat) (hl : 4576 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4576_4592 checked4592_4608 i hl hh
private theorem checked4544_4608 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4544_4576 checked4576_4608 i hl hh
private theorem checked4480_4608 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4480_4544 checked4544_4608 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4480 ≤ i)
    (hh : i < 4608) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4480_4608 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4480
