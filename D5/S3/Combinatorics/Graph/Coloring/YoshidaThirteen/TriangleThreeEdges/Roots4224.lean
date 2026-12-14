/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots4224
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 4224. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4224

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 19231), (1, leaf 19232), (3, leaf 19204), (128, leaf 19233)],
  branch [(0, leaf 19234), (1, leaf 18367), (3, leaf 19204), (128, leaf 19235)],
  branch [(0, leaf 19236), (1, leaf 19205), (3, leaf 19207), (128, leaf 19237)],
  branch [(0, leaf 19238), (1, leaf 19208), (3, leaf 19204), (64, leaf 19218), (128, leaf 19239)],
  branch [(0, leaf 19240), (1, leaf 19210), (3, leaf 19207), (128, leaf 19241)],
  branch [(0, leaf 19242), (2, leaf 19243), (3, leaf 19199), (128, leaf 19244)],
  branch [(0, leaf 19245), (128, branch [(0, leaf 16618), (1, leaf 16619)]), (129, leaf 19246), (130, leaf 19247), (132, leaf 19248), (136, leaf 19249), (144, branch [(0, leaf 16620), (1, leaf 16621)]), (160, branch [(0, leaf 16622), (1, leaf 16623)]), (176, branch [(0, leaf 16620), (1, leaf 16621)]), (192, branch [(0, leaf 16624), (1, leaf 16625)]), (208, branch [(0, leaf 16620), (1, leaf 16621)]), (224, branch [(0, leaf 16622), (1, leaf 16623)]), (240, branch [(0, leaf 16620), (1, leaf 16621)])],
  branch [(0, leaf 18964), (1, leaf 19250), (2, leaf 18966), (3, leaf 19251)],
  branch [(0, leaf 18998), (1, leaf 19250), (2, leaf 19000), (3, leaf 19251)],
  branch [(0, leaf 19252), (1, leaf 19253), (2, leaf 19254), (3, leaf 19251)],
  branch [(0, leaf 19016), (1, leaf 19255), (2, leaf 18946), (3, leaf 19251)],
  branch [(0, leaf 19256), (1, leaf 19257), (2, leaf 19254), (3, leaf 19258), (7, leaf 19259), (15, leaf 19260)],
  branch [(0, leaf 19261), (1, leaf 17570), (2, leaf 19254), (3, leaf 19262)],
  branch [(0, leaf 19023), (1, leaf 19263), (2, leaf 18976), (3, leaf 19251)],
  branch [(0, leaf 19027), (1, leaf 19250), (2, leaf 19028), (3, leaf 19251)],
  branch [(0, leaf 19031), (1, leaf 19263), (2, leaf 18976), (3, leaf 19251)],
  branch [(0, leaf 18996), (1, leaf 17573), (2, leaf 18976), (3, leaf 19262)],
  branch [(0, leaf 19036), (1, leaf 19264), (3, leaf 19251), (128, leaf 19038)],
  branch [(0, leaf 19041), (1, leaf 19255), (3, leaf 19251), (128, leaf 19042)],
  branch [(0, leaf 19049), (2, leaf 19265), (3, leaf 19251), (128, leaf 19051)],
  branch [(0, leaf 19072), (1, leaf 19266), (2, leaf 19089), (3, leaf 19071)],
  branch [(0, leaf 19076), (1, leaf 19267), (2, leaf 19084), (3, leaf 17679)],
  branch [(0, leaf 19068), (1, leaf 19268), (2, leaf 19100), (3, leaf 19081)],
  branch [(0, leaf 19016), (1, leaf 19101), (2, leaf 19059), (3, leaf 19075)],
  branch [(0, leaf 19072), (1, leaf 19269), (2, leaf 19074), (3, leaf 19081)],
  branch [(0, leaf 19076), (1, leaf 19077), (2, leaf 19066), (3, leaf 19075)],
  branch [(0, leaf 19103), (1, leaf 19266), (3, leaf 19071), (4, leaf 19104)],
  branch [(0, leaf 19270), (1, leaf 19271), (3, leaf 19272), (4, leaf 19108)],
  branch [(0, leaf 19111), (1, leaf 19112), (3, leaf 19081), (128, leaf 19113)],
  branch [(0, leaf 19273), (1, leaf 19268), (3, leaf 19081), (128, leaf 19274)],
  branch [(0, leaf 19114), (1, leaf 19101), (3, leaf 19075), (128, leaf 19115)],
  branch [(0, leaf 19118), (1, leaf 19077), (3, leaf 19075), (128, leaf 19119)],
  branch [(0, leaf 19120), (2, leaf 19275), (3, leaf 19071), (128, leaf 19122)],
  branch [(0, leaf 19276), (128, branch [(0, leaf 16604), (1, leaf 16626), (3, leaf 16606)]), (129, leaf 19124), (130, leaf 19277), (132, leaf 19278), (136, leaf 19279), (144, branch [(0, leaf 16607), (1, leaf 16626), (3, leaf 16606)]), (160, branch [(0, leaf 16608), (1, leaf 16626), (3, leaf 16606)]), (176, branch [(0, leaf 16607), (1, leaf 16626), (3, leaf 16606)]), (192, branch [(0, leaf 16609), (1, leaf 16626), (3, leaf 16606)]), (208, branch [(0, leaf 16607), (1, leaf 16626), (3, leaf 16606)]), (224, branch [(0, leaf 16608), (1, leaf 16626), (3, leaf 16606)]), (240, branch [(0, leaf 16607), (1, leaf 16626), (3, leaf 16606)])],
  branch [(0, leaf 19280), (1, leaf 19281), (2, leaf 19142), (3, leaf 19282)],
  branch [(0, leaf 19152), (1, leaf 19283), (2, leaf 19136), (3, leaf 19282)],
  branch [(0, leaf 19154), (1, leaf 19284), (2, leaf 19156), (3, leaf 19285)],
  branch [(0, leaf 19286), (1, leaf 19159), (2, leaf 19287), (3, leaf 19147)],
  branch [(0, leaf 19161), (1, leaf 19283), (2, leaf 19136), (3, leaf 19282)],
  branch [(0, leaf 19288), (1, leaf 19284), (2, leaf 19289), (3, leaf 19285)],
  branch [(0, leaf 19152), (1, leaf 19284), (2, leaf 19166), (3, leaf 19290)],
  branch [(0, leaf 19291), (1, leaf 19292), (3, leaf 19282), (4, leaf 19293)],
  branch [(0, leaf 19154), (1, leaf 19294), (2, leaf 19142), (3, leaf 19282)],
  branch [(0, leaf 19288), (1, leaf 19281), (2, leaf 19287), (3, leaf 19282)],
  branch [(0, leaf 19152), (1, leaf 19283), (2, leaf 19136), (3, leaf 19282)],
  branch [(0, leaf 19178), (1, leaf 19284), (3, leaf 19285), (4, leaf 19179)],
  branch [(0, leaf 19295), (1, leaf 19281), (2, leaf 19296), (3, leaf 19282)],
  branch [(0, leaf 19297), (1, leaf 19283), (3, leaf 19282), (4, leaf 19181)],
  branch [(0, leaf 19298), (2, leaf 19299), (3, leaf 19285), (4, leaf 19300)],
  branch [(0, leaf 19180), (1, leaf 19283), (3, leaf 19282), (4, leaf 19181)],
  branch [(0, leaf 19161), (1, leaf 19283), (2, leaf 19136), (3, leaf 19282)],
  branch [(0, leaf 19169), (1, leaf 19284), (3, leaf 19290), (4, leaf 19170)],
  branch [(0, leaf 19182), (1, leaf 19301), (3, leaf 19282), (128, leaf 19184)],
  branch [(0, leaf 19302), (2, leaf 19303), (3, leaf 19282), (128, leaf 19304)],
  branch [(0, leaf 19185), (1, leaf 19294), (3, leaf 19282), (128, leaf 19186)],
  branch [(0, leaf 19305), (1, leaf 19281), (2, leaf 19296), (3, leaf 19282), (128, leaf 19306)],
  branch [(0, leaf 19189), (1, leaf 19283), (3, leaf 19282), (128, leaf 19190)],
  branch [(0, leaf 19307), (2, leaf 19308), (3, leaf 19285), (128, leaf 19309)],
  branch [(0, leaf 19310), (128, branch [(0, leaf 16610), (1, leaf 16627)]), (129, leaf 19311), (130, leaf 19193), (132, leaf 19312), (136, leaf 19313), (144, branch [(0, leaf 16612), (1, leaf 16628)]), (160, branch [(0, leaf 16614), (1, leaf 16629)]), (176, branch [(0, leaf 16612), (1, leaf 16628)]), (192, branch [(0, leaf 16616), (1, leaf 16630)]), (208, branch [(0, leaf 16612), (1, leaf 16628)]), (224, branch [(0, leaf 16614), (1, leaf 16629)]), (240, branch [(0, leaf 16612), (1, leaf 16628)])],
  branch [(0, leaf 19013), (1, leaf 19314), (2, leaf 19015), (3, leaf 19315)],
  branch [(0, leaf 19316), (1, leaf 19317), (2, leaf 19254), (3, leaf 19315)],
  branch [(0, leaf 19256), (1, leaf 18951), (2, leaf 19254), (3, leaf 18953), (7, leaf 18954), (15, leaf 18955)],
  branch [(0, leaf 19022), (1, leaf 19318), (2, leaf 19319), (3, leaf 19320), (7, leaf 19321)],
  branch [(0, leaf 19322), (1, leaf 19323), (2, leaf 19254), (3, leaf 19315)],
  branch [(0, leaf 19027), (1, leaf 19324), (2, leaf 19028), (3, leaf 19315)],
  branch [(0, leaf 19325), (1, leaf 19317), (2, leaf 19015), (3, leaf 19315)],
  branch [(0, leaf 19326), (1, leaf 18951), (2, leaf 19015), (3, leaf 18953), (7, leaf 18954), (15, leaf 18955)],
  branch [(0, leaf 19327), (1, leaf 19318), (3, leaf 19320), (7, leaf 19321), (64, leaf 19328)],
  branch [(0, leaf 19329), (1, leaf 19323), (2, leaf 19015), (3, leaf 19315)],
  branch [(0, leaf 18956), (1, leaf 19324), (2, leaf 18958), (3, leaf 19315)],
  branch [(0, leaf 19330), (1, leaf 19318), (3, leaf 19320), (7, leaf 19321), (64, leaf 19328)],
  branch [(0, leaf 19036), (1, leaf 19331), (3, leaf 19315), (128, leaf 19038)],
  branch [(0, leaf 19039), (1, leaf 19314), (3, leaf 19315), (128, leaf 19040)],
  branch [(0, leaf 19332), (4, leaf 19333), (5, leaf 19324), (7, leaf 19315), (64, leaf 19334), (128, leaf 19335)],
  branch [(0, leaf 19068), (1, leaf 19336), (2, leaf 19100), (3, leaf 19337)],
  branch [(0, leaf 19338), (1, leaf 19339), (2, leaf 19340), (3, leaf 19341), (7, leaf 19342), (15, leaf 19343)],
  branch [(0, leaf 19344), (1, leaf 19345), (3, leaf 19337), (4, leaf 19346)],
  branch [(0, leaf 19347), (1, leaf 19079), (3, leaf 19081), (128, leaf 19348)],
  branch [(0, leaf 19111), (1, leaf 19345), (3, leaf 19337), (128, leaf 19113)],
  branch [(0, leaf 19174), (1, leaf 19349), (2, leaf 19176), (3, leaf 19350)],
  branch [(0, leaf 19351), (1, leaf 19352), (3, leaf 19350), (4, leaf 19293)],
  branch [(0, leaf 19288), (1, leaf 19353), (2, leaf 19287), (3, leaf 19354), (7, leaf 19355), (15, leaf 19356)],
  branch [(0, leaf 19357), (1, leaf 19358), (3, leaf 19350), (4, leaf 19293)],
  branch [(0, leaf 19178), (1, leaf 19359), (3, leaf 19350), (4, leaf 19179)],
  branch [(0, leaf 19360), (4, leaf 19361), (5, leaf 19353), (7, leaf 19355), (15, leaf 19356), (128, leaf 19362)],
  branch [(0, leaf 19363), (1, leaf 19159), (3, leaf 19147), (128, leaf 19364)],
  branch [(0, leaf 19182), (1, leaf 19365), (3, leaf 19350), (128, leaf 19184)],
  branch [(0, leaf 19366), (1, leaf 19353), (3, leaf 19354), (4, leaf 19361), (7, leaf 19355), (15, leaf 19356), (128, leaf 19367)],
  branch [(0, leaf 19368), (128, branch [(0, leaf 16631), (1, leaf 16632)]), (129, leaf 19369), (130, leaf 19370), (132, leaf 19371), (136, leaf 19372), (144, branch [(0, leaf 16633), (1, leaf 16634)]), (160, branch [(0, leaf 16635), (1, leaf 16636)]), (176, branch [(0, leaf 16633), (1, leaf 16634)]), (192, branch [(0, leaf 16637), (1, leaf 16638)]), (208, branch [(0, leaf 16633), (1, leaf 16634)]), (224, branch [(0, leaf 16635), (1, leaf 16636)]), (240, branch [(0, leaf 16633), (1, leaf 16634)])],
  branch [(0, leaf 19373), (1, leaf 19374), (2, leaf 19375), (3, leaf 19376)],
  branch [(0, leaf 19377), (1, leaf 19378), (2, leaf 19379), (3, leaf 19376)],
  branch [(0, leaf 19380), (1, leaf 19381), (2, leaf 19375), (3, leaf 19382), (7, leaf 19383), (15, leaf 19384)],
  branch [(0, leaf 19385), (1, leaf 19386), (2, leaf 19387), (3, leaf 19376)],
  branch [(0, leaf 19388), (1, leaf 19389), (2, leaf 19390), (3, leaf 19376)],
  branch [(0, leaf 19391), (1, leaf 19386), (3, leaf 19376), (64, leaf 19392)],
  branch [(0, leaf 19393), (1, leaf 19394), (3, leaf 19376), (128, leaf 19395)],
  branch [(0, leaf 19396), (1, leaf 18487), (3, leaf 19397), (16, leaf 19398)],
  branch [(0, leaf 19023), (1, leaf 18494), (2, leaf 19211), (3, leaf 19397)],
  branch [(0, leaf 19399), (1, leaf 19400), (3, leaf 19397), (128, leaf 19401)],
  branch [(0, leaf 19402), (64, leaf 19403), (128, leaf 19404), (192, branch [(0, leaf 16639), (1, leaf 16640)]), (193, leaf 18487), (194, leaf 19405), (195, leaf 19397), (196, leaf 19406), (200, leaf 19407), (208, branch [(0, leaf 16620), (1, leaf 16640)]), (224, branch [(0, leaf 16622), (1, leaf 16640)]), (240, branch [(0, leaf 16620), (1, leaf 16640)])],
  branch [(0, leaf 19408), (1, leaf 18494), (3, leaf 19397), (64, leaf 19409), (128, leaf 19410)],
  branch [(0, leaf 19013), (1, leaf 19411), (2, leaf 19203), (3, leaf 19412)],
  branch [(0, leaf 19231), (1, leaf 19413), (3, leaf 19412), (128, leaf 19233)],
  branch [(0, leaf 19414), (1, leaf 19411), (3, leaf 19412), (64, leaf 19415), (128, leaf 19416)],
  branch [(0, leaf 19417), (4, leaf 19418), (5, leaf 19419), (7, leaf 19412), (8, leaf 19420), (64, leaf 19421), (128, leaf 19422)],
  branch [(0, leaf 19252), (1, leaf 19423), (2, leaf 19254), (3, leaf 19251)],
  branch [(0, leaf 19036), (1, leaf 19264), (3, leaf 19251), (128, leaf 19038)],
  branch [(0, leaf 19111), (1, leaf 19345), (3, leaf 19337), (128, leaf 19113)],
  branch [(0, leaf 19291), (1, leaf 19424), (3, leaf 19282), (4, leaf 19293)],
  branch [(0, leaf 19182), (1, leaf 19301), (3, leaf 19282), (128, leaf 19184)],
  branch [(0, leaf 19425), (2, leaf 19426), (3, leaf 19282), (64, leaf 19427), (128, leaf 19304)],
  branch [(0, leaf 19428), (1, leaf 19429), (3, leaf 19430), (64, leaf 19431), (128, leaf 19432)],
  branch [(0, leaf 16381), (1, leaf 19433), (2, leaf 16383), (3, leaf 19434), (7, leaf 19435), (15, leaf 19436)],
  branch [(0, leaf 19437), (1, leaf 19438), (2, leaf 19439), (3, leaf 19440), (5, leaf 19441), (6, leaf 19442), (7, leaf 19443), (13, leaf 19444), (14, leaf 19445), (15, leaf 19446), (19, leaf 19447), (23, leaf 19448), (31, leaf 19449), (51, leaf 19450), (55, leaf 19451), (63, leaf 19452), (127, leaf 19453), (179, leaf 19454), (183, leaf 19455), (255, leaf 19456)],
  branch [(0, leaf 19457), (1, leaf 19458), (2, leaf 19459), (3, leaf 19460), (7, leaf 19461), (15, leaf 19462)],
  branch [(0, leaf 19463), (1, leaf 19464), (2, leaf 19465), (3, leaf 19466), (5, leaf 19467), (6, leaf 19468), (7, leaf 19469), (11, leaf 19470), (13, leaf 19471), (14, leaf 19472), (15, leaf 19446), (31, leaf 19449), (63, leaf 19452), (71, leaf 19473), (127, leaf 19453), (199, leaf 19474), (255, leaf 19456)],
  branch [(0, leaf 19475), (1, leaf 19458), (2, leaf 16383), (3, leaf 19460), (7, leaf 19461), (15, leaf 19476), (31, leaf 19477), (63, leaf 19478), (127, leaf 19479), (255, leaf 19480)],
  branch [(0, leaf 19457), (1, leaf 19481), (2, leaf 19482), (3, leaf 19440), (5, leaf 19483), (6, leaf 19484), (7, leaf 19485), (13, leaf 19444), (14, leaf 19445), (15, leaf 19486), (19, leaf 19450), (23, leaf 19451), (31, leaf 19487), (63, leaf 19488), (127, leaf 19453), (147, leaf 19454), (151, leaf 19455), (255, leaf 19456)],
  branch [(0, leaf 19489), (1, leaf 19490), (2, leaf 19491), (3, leaf 19492), (7, leaf 19493), (15, leaf 19436)],
  branch [(0, leaf 19489), (1, leaf 19494), (2, leaf 19495), (3, leaf 19496), (5, leaf 19497), (6, leaf 19498), (7, leaf 19499), (13, leaf 19500), (14, leaf 19501), (15, leaf 19502), (19, leaf 19503), (23, leaf 19504), (31, leaf 19505), (63, leaf 19506), (127, leaf 19507), (147, leaf 19508), (151, leaf 19509), (255, leaf 19510)],
  branch [(0, leaf 19511), (1, leaf 19490), (2, leaf 19491), (3, leaf 19492), (7, leaf 19493), (15, leaf 19462)],
  branch [(0, leaf 19512), (1, leaf 19513), (2, leaf 19459), (3, leaf 19514), (7, leaf 19515), (15, leaf 19436)],
  branch [(0, leaf 16381), (1, leaf 19433), (2, leaf 16383), (3, leaf 19434), (7, leaf 19435), (15, leaf 19436)],
  branch [(0, leaf 19437), (1, leaf 19438), (2, leaf 19439), (3, leaf 19440), (5, leaf 19441), (6, leaf 19442), (7, leaf 19451), (13, leaf 19444), (14, leaf 19445), (15, leaf 19446), (27, leaf 19516), (31, leaf 19449), (63, leaf 19452), (127, leaf 19453), (135, leaf 19455), (255, leaf 19456)],
  branch [(0, leaf 19457), (1, leaf 19458), (2, leaf 19459), (3, leaf 19460), (7, leaf 19461), (15, leaf 19462)],
  branch [(0, leaf 19517), (1, leaf 19518), (2, leaf 19491), (3, leaf 19519), (7, leaf 19520), (15, leaf 19436)],
  branch [(0, leaf 19489), (1, leaf 19490), (2, leaf 19491), (3, leaf 19492), (7, leaf 19493), (15, leaf 19436)],
  branch [(0, leaf 19521), (1, leaf 19513), (3, leaf 19514), (7, leaf 19515), (15, leaf 19436), (128, leaf 19522)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 4224) (leaf 0))

private theorem checked4224_4228 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4228) :
    checkRoot i = true :=
  checkBlock_sound (start := 4224) (count := 4) (by decide +kernel) i hl hh
private theorem checked4228_4232 (i : Nat) (hl : 4228 ≤ i) (hh : i < 4232) :
    checkRoot i = true :=
  checkBlock_sound (start := 4228) (count := 4) (by decide +kernel) i hl hh
private theorem checked4224_4232 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4232) :
    checkRoot i = true :=
  replay_split checked4224_4228 checked4228_4232 i hl hh
private theorem checked4232_4236 (i : Nat) (hl : 4232 ≤ i) (hh : i < 4236) :
    checkRoot i = true :=
  checkBlock_sound (start := 4232) (count := 4) (by decide +kernel) i hl hh
private theorem checked4236_4240 (i : Nat) (hl : 4236 ≤ i) (hh : i < 4240) :
    checkRoot i = true :=
  checkBlock_sound (start := 4236) (count := 4) (by decide +kernel) i hl hh
private theorem checked4232_4240 (i : Nat) (hl : 4232 ≤ i) (hh : i < 4240) :
    checkRoot i = true :=
  replay_split checked4232_4236 checked4236_4240 i hl hh
private theorem checked4224_4240 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4240) :
    checkRoot i = true :=
  replay_split checked4224_4232 checked4232_4240 i hl hh
private theorem checked4240_4244 (i : Nat) (hl : 4240 ≤ i) (hh : i < 4244) :
    checkRoot i = true :=
  checkBlock_sound (start := 4240) (count := 4) (by decide +kernel) i hl hh
private theorem checked4244_4248 (i : Nat) (hl : 4244 ≤ i) (hh : i < 4248) :
    checkRoot i = true :=
  checkBlock_sound (start := 4244) (count := 4) (by decide +kernel) i hl hh
private theorem checked4240_4248 (i : Nat) (hl : 4240 ≤ i) (hh : i < 4248) :
    checkRoot i = true :=
  replay_split checked4240_4244 checked4244_4248 i hl hh
private theorem checked4248_4252 (i : Nat) (hl : 4248 ≤ i) (hh : i < 4252) :
    checkRoot i = true :=
  checkBlock_sound (start := 4248) (count := 4) (by decide +kernel) i hl hh
private theorem checked4252_4256 (i : Nat) (hl : 4252 ≤ i) (hh : i < 4256) :
    checkRoot i = true :=
  checkBlock_sound (start := 4252) (count := 4) (by decide +kernel) i hl hh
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
  checkBlock_sound (start := 4256) (count := 4) (by decide +kernel) i hl hh
private theorem checked4260_4264 (i : Nat) (hl : 4260 ≤ i) (hh : i < 4264) :
    checkRoot i = true :=
  checkBlock_sound (start := 4260) (count := 4) (by decide +kernel) i hl hh
private theorem checked4256_4264 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4264) :
    checkRoot i = true :=
  replay_split checked4256_4260 checked4260_4264 i hl hh
private theorem checked4264_4268 (i : Nat) (hl : 4264 ≤ i) (hh : i < 4268) :
    checkRoot i = true :=
  checkBlock_sound (start := 4264) (count := 4) (by decide +kernel) i hl hh
private theorem checked4268_4272 (i : Nat) (hl : 4268 ≤ i) (hh : i < 4272) :
    checkRoot i = true :=
  checkBlock_sound (start := 4268) (count := 4) (by decide +kernel) i hl hh
private theorem checked4264_4272 (i : Nat) (hl : 4264 ≤ i) (hh : i < 4272) :
    checkRoot i = true :=
  replay_split checked4264_4268 checked4268_4272 i hl hh
private theorem checked4256_4272 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4272) :
    checkRoot i = true :=
  replay_split checked4256_4264 checked4264_4272 i hl hh
private theorem checked4272_4276 (i : Nat) (hl : 4272 ≤ i) (hh : i < 4276) :
    checkRoot i = true :=
  checkBlock_sound (start := 4272) (count := 4) (by decide +kernel) i hl hh
private theorem checked4276_4280 (i : Nat) (hl : 4276 ≤ i) (hh : i < 4280) :
    checkRoot i = true :=
  checkBlock_sound (start := 4276) (count := 4) (by decide +kernel) i hl hh
private theorem checked4272_4280 (i : Nat) (hl : 4272 ≤ i) (hh : i < 4280) :
    checkRoot i = true :=
  replay_split checked4272_4276 checked4276_4280 i hl hh
private theorem checked4280_4284 (i : Nat) (hl : 4280 ≤ i) (hh : i < 4284) :
    checkRoot i = true :=
  checkBlock_sound (start := 4280) (count := 4) (by decide +kernel) i hl hh
private theorem checked4284_4288 (i : Nat) (hl : 4284 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  checkBlock_sound (start := 4284) (count := 4) (by decide +kernel) i hl hh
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
  checkBlock_sound (start := 4288) (count := 4) (by decide +kernel) i hl hh
private theorem checked4292_4296 (i : Nat) (hl : 4292 ≤ i) (hh : i < 4296) :
    checkRoot i = true :=
  checkBlock_sound (start := 4292) (count := 4) (by decide +kernel) i hl hh
private theorem checked4288_4296 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4296) :
    checkRoot i = true :=
  replay_split checked4288_4292 checked4292_4296 i hl hh
private theorem checked4296_4300 (i : Nat) (hl : 4296 ≤ i) (hh : i < 4300) :
    checkRoot i = true :=
  checkBlock_sound (start := 4296) (count := 4) (by decide +kernel) i hl hh
private theorem checked4300_4304 (i : Nat) (hl : 4300 ≤ i) (hh : i < 4304) :
    checkRoot i = true :=
  checkBlock_sound (start := 4300) (count := 4) (by decide +kernel) i hl hh
private theorem checked4296_4304 (i : Nat) (hl : 4296 ≤ i) (hh : i < 4304) :
    checkRoot i = true :=
  replay_split checked4296_4300 checked4300_4304 i hl hh
private theorem checked4288_4304 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4304) :
    checkRoot i = true :=
  replay_split checked4288_4296 checked4296_4304 i hl hh
private theorem checked4304_4308 (i : Nat) (hl : 4304 ≤ i) (hh : i < 4308) :
    checkRoot i = true :=
  checkBlock_sound (start := 4304) (count := 4) (by decide +kernel) i hl hh
private theorem checked4308_4312 (i : Nat) (hl : 4308 ≤ i) (hh : i < 4312) :
    checkRoot i = true :=
  checkBlock_sound (start := 4308) (count := 4) (by decide +kernel) i hl hh
private theorem checked4304_4312 (i : Nat) (hl : 4304 ≤ i) (hh : i < 4312) :
    checkRoot i = true :=
  replay_split checked4304_4308 checked4308_4312 i hl hh
private theorem checked4312_4316 (i : Nat) (hl : 4312 ≤ i) (hh : i < 4316) :
    checkRoot i = true :=
  checkBlock_sound (start := 4312) (count := 4) (by decide +kernel) i hl hh
private theorem checked4316_4320 (i : Nat) (hl : 4316 ≤ i) (hh : i < 4320) :
    checkRoot i = true :=
  checkBlock_sound (start := 4316) (count := 4) (by decide +kernel) i hl hh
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
  checkBlock_sound (start := 4320) (count := 4) (by decide +kernel) i hl hh
private theorem checked4324_4328 (i : Nat) (hl : 4324 ≤ i) (hh : i < 4328) :
    checkRoot i = true :=
  checkBlock_sound (start := 4324) (count := 4) (by decide +kernel) i hl hh
private theorem checked4320_4328 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4328) :
    checkRoot i = true :=
  replay_split checked4320_4324 checked4324_4328 i hl hh
private theorem checked4328_4332 (i : Nat) (hl : 4328 ≤ i) (hh : i < 4332) :
    checkRoot i = true :=
  checkBlock_sound (start := 4328) (count := 4) (by decide +kernel) i hl hh
private theorem checked4332_4336 (i : Nat) (hl : 4332 ≤ i) (hh : i < 4336) :
    checkRoot i = true :=
  checkBlock_sound (start := 4332) (count := 4) (by decide +kernel) i hl hh
private theorem checked4328_4336 (i : Nat) (hl : 4328 ≤ i) (hh : i < 4336) :
    checkRoot i = true :=
  replay_split checked4328_4332 checked4332_4336 i hl hh
private theorem checked4320_4336 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4336) :
    checkRoot i = true :=
  replay_split checked4320_4328 checked4328_4336 i hl hh
private theorem checked4336_4340 (i : Nat) (hl : 4336 ≤ i) (hh : i < 4340) :
    checkRoot i = true :=
  checkBlock_sound (start := 4336) (count := 4) (by decide +kernel) i hl hh
private theorem checked4340_4344 (i : Nat) (hl : 4340 ≤ i) (hh : i < 4344) :
    checkRoot i = true :=
  checkBlock_sound (start := 4340) (count := 4) (by decide +kernel) i hl hh
private theorem checked4336_4344 (i : Nat) (hl : 4336 ≤ i) (hh : i < 4344) :
    checkRoot i = true :=
  replay_split checked4336_4340 checked4340_4344 i hl hh
private theorem checked4344_4348 (i : Nat) (hl : 4344 ≤ i) (hh : i < 4348) :
    checkRoot i = true :=
  checkBlock_sound (start := 4344) (count := 4) (by decide +kernel) i hl hh
private theorem checked4348_4352 (i : Nat) (hl : 4348 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  checkBlock_sound (start := 4348) (count := 4) (by decide +kernel) i hl hh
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4224 ≤ i)
    (hh : i < 4352) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4224_4352 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4224
