/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots5248
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 5248. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5248

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 21913), (1, leaf 22123), (2, leaf 22121), (3, leaf 21935)],
  branch [(0, leaf 22124), (1, leaf 22125), (3, leaf 21935), (4, leaf 22126)],
  branch [(0, leaf 21895), (1, leaf 22127), (2, leaf 21344), (3, leaf 22128), (7, leaf 22129)],
  branch [(0, leaf 21691), (1, leaf 22130), (2, leaf 21328), (3, leaf 22131), (7, leaf 22132), (15, leaf 22133), (31, leaf 22134)],
  branch [(0, leaf 21913), (1, leaf 22135), (2, leaf 22121), (3, leaf 22136)],
  branch [(0, leaf 22137), (1, leaf 22138), (3, leaf 21935), (4, leaf 22139)],
  branch [(0, leaf 21374), (1, leaf 22115), (2, leaf 21344), (3, leaf 22116), (7, leaf 22117), (15, leaf 22118), (31, leaf 21907)],
  branch [(0, leaf 22119), (1, leaf 22120), (2, leaf 22121), (3, leaf 22122)],
  branch [(0, leaf 21729), (1, leaf 22115), (2, leaf 21344), (3, leaf 22116), (7, leaf 22117), (15, leaf 22118), (31, leaf 21907)],
  branch [(0, leaf 21895), (1, leaf 22127), (2, leaf 21344), (3, leaf 22128), (7, leaf 22129)],
  branch [(0, leaf 21691), (1, leaf 22130), (2, leaf 21328), (3, leaf 22131), (7, leaf 22132), (15, leaf 22133), (31, leaf 22134)],
  branch [(0, leaf 21795), (1, leaf 21957), (3, leaf 21935), (128, leaf 21796)],
  branch [(0, leaf 21799), (1, leaf 22115), (3, leaf 22116), (7, leaf 22117), (15, leaf 22118), (31, leaf 21907), (128, leaf 21800)],
  branch [(0, leaf 22140), (128, leaf 22141)],
  branch [(0, leaf 21472), (1, leaf 22142), (2, leaf 22143), (3, leaf 22144), (7, leaf 22145)],
  branch [(0, leaf 22146), (1, leaf 22147), (2, leaf 22148), (3, leaf 22149), (7, leaf 22150), (15, leaf 22151), (31, leaf 22152)],
  branch [(0, leaf 22070), (1, leaf 22153), (2, leaf 22148), (3, leaf 22154), (7, leaf 22155), (15, leaf 22156)],
  branch [(0, leaf 21480), (1, leaf 22157), (2, leaf 21409), (3, leaf 22158), (7, leaf 22145)],
  branch [(0, leaf 22159), (1, leaf 22160), (2, leaf 22148), (3, leaf 22161), (7, leaf 22145)],
  branch [(0, leaf 21484), (1, leaf 22162), (2, leaf 22148), (3, leaf 22163), (7, leaf 22145)],
  branch [(0, leaf 21488), (1, leaf 22164), (3, leaf 22165), (7, leaf 22145), (128, leaf 21491)],
  branch [(0, leaf 21492), (1, leaf 22142), (3, leaf 22144), (7, leaf 22145), (128, leaf 21493)],
  branch [(0, leaf 21651), (1, leaf 22166), (2, leaf 21653), (3, leaf 22167)],
  branch [(0, leaf 22168), (1, leaf 22169), (2, leaf 22170), (3, leaf 22171), (7, leaf 22172), (15, leaf 22173), (31, leaf 22174)],
  branch [(0, leaf 22175), (1, leaf 21663), (2, leaf 22170), (3, leaf 21664), (7, leaf 21665), (15, leaf 21666), (31, leaf 22176)],
  branch [(0, leaf 21677), (1, leaf 22177), (3, leaf 22167), (128, leaf 21682)],
  branch [(0, leaf 21878), (1, leaf 21879), (2, leaf 21837), (3, leaf 22178)],
  branch [(0, leaf 21574), (1, leaf 21826), (2, leaf 21827), (3, leaf 21828), (7, leaf 21829), (15, leaf 21830), (31, leaf 22179)],
  branch [(0, leaf 21835), (1, leaf 22180), (2, leaf 21837), (3, leaf 21851), (7, leaf 21852), (15, leaf 22181)],
  branch [(0, leaf 21885), (1, leaf 21886), (3, leaf 22178), (128, leaf 21892)],
  branch [(0, leaf 22182), (1, leaf 22183), (3, leaf 22184), (4, leaf 22185)],
  branch [(0, leaf 21475), (1, leaf 22186), (2, leaf 22187), (3, leaf 22188), (7, leaf 22189), (15, leaf 22190), (31, leaf 22191)],
  branch [(0, leaf 22192), (1, leaf 22193), (2, leaf 22194), (3, leaf 22195)],
  branch [(0, leaf 22196), (1, leaf 22197), (2, leaf 22194), (3, leaf 22184)],
  branch [(0, leaf 22198), (1, leaf 22199), (3, leaf 22184), (4, leaf 22200)],
  branch [(0, leaf 22201), (1, leaf 22202), (3, leaf 22184), (128, leaf 22203)],
  branch [(0, leaf 22204), (2, leaf 22205), (3, leaf 22184), (64, leaf 22206), (128, leaf 22207)],
  branch [(0, leaf 22208), (1, leaf 22209), (2, leaf 22210), (3, leaf 22211)],
  branch [(0, leaf 22146), (1, leaf 22212), (2, leaf 22064), (3, leaf 22213), (7, leaf 22214), (15, leaf 22215), (31, leaf 22055)],
  branch [(0, leaf 22070), (1, leaf 22216), (2, leaf 22064), (3, leaf 22217), (7, leaf 22218), (15, leaf 22156)],
  branch [(0, leaf 22075), (1, leaf 22219), (2, leaf 22064), (3, leaf 22061)],
  branch [(0, leaf 21488), (1, leaf 22088), (3, leaf 22061), (128, leaf 21491)],
  branch [(0, leaf 22220), (1, leaf 22221), (3, leaf 22222), (64, leaf 22223), (128, leaf 22224)],
  branch [(0, leaf 22225), (1, leaf 22226), (2, leaf 22227), (3, leaf 22228), (7, leaf 22229), (15, leaf 22230), (31, leaf 22231), (63, leaf 22232), (127, leaf 22233), (255, leaf 22234)],
  branch [(0, leaf 22235), (1, leaf 22236), (2, leaf 22237), (3, leaf 22238), (7, leaf 22239), (15, leaf 22240), (31, leaf 22241), (63, leaf 22242), (127, leaf 22243), (255, leaf 22244)],
  branch [(0, leaf 22245), (1, leaf 22246), (2, leaf 22247), (3, leaf 22248), (7, leaf 22249), (15, leaf 22250), (31, leaf 22251), (63, leaf 22252), (127, leaf 22243), (255, leaf 22244)],
  branch [(0, leaf 22253), (1, leaf 22246), (2, leaf 22254), (3, leaf 22248), (7, leaf 22255), (15, leaf 22250), (31, leaf 22256), (63, leaf 22257)],
  branch [(0, leaf 22258), (1, leaf 22259), (2, leaf 22247), (3, leaf 22260), (7, leaf 22261), (15, leaf 22262), (31, leaf 22263), (63, leaf 22264), (127, leaf 22265), (255, leaf 22266)],
  branch [(0, leaf 22267), (1, leaf 22236), (2, leaf 22254), (3, leaf 22268), (7, leaf 22269), (15, leaf 22270), (31, leaf 22271), (63, leaf 22272), (127, leaf 22233), (255, leaf 22234)],
  branch [(0, leaf 22273), (1, leaf 22274), (2, leaf 22275), (3, leaf 22276), (7, leaf 22277), (15, leaf 22278), (31, leaf 22279)],
  branch [(0, leaf 22258), (1, leaf 22236), (2, leaf 22247), (3, leaf 22238), (7, leaf 22280), (15, leaf 22281), (31, leaf 22282), (63, leaf 22283), (127, leaf 22284), (255, leaf 22285)],
  branch [(0, leaf 22286), (1, leaf 22246), (2, leaf 22287), (3, leaf 22248), (7, leaf 22239), (15, leaf 22250), (31, leaf 22288), (63, leaf 22289), (127, leaf 22243), (255, leaf 22244)],
  branch [(0, leaf 22290), (1, leaf 22291), (2, leaf 22237), (3, leaf 22292), (7, leaf 22293), (15, leaf 22294), (31, leaf 22279)],
  branch [(0, leaf 22295), (1, leaf 22259), (2, leaf 22247), (3, leaf 22260), (7, leaf 22261), (15, leaf 22262), (31, leaf 22296)],
  branch [(0, leaf 22297), (1, leaf 22246), (2, leaf 22254), (3, leaf 22268), (7, leaf 22269), (15, leaf 22270), (31, leaf 22271), (63, leaf 22272), (127, leaf 22233), (255, leaf 22234)],
  branch [(0, leaf 22235), (1, leaf 22298), (2, leaf 22237), (3, leaf 22299), (7, leaf 22300), (15, leaf 22301), (31, leaf 22302), (63, leaf 22303), (127, leaf 22304), (255, leaf 22305)],
  branch [(0, leaf 22245), (1, leaf 22246), (2, leaf 22247), (3, leaf 22248), (7, leaf 22280), (15, leaf 22281), (31, leaf 22282), (63, leaf 22283), (127, leaf 22284), (255, leaf 22285)],
  branch [(0, leaf 22273), (1, leaf 22274), (2, leaf 22275), (3, leaf 22276), (7, leaf 22277), (15, leaf 22278), (31, leaf 22279)],
  branch [(0, leaf 22306), (1, leaf 22307), (2, leaf 22308), (3, leaf 22309), (7, leaf 22310), (15, leaf 22311), (31, leaf 22279)],
  branch [(0, leaf 22286), (1, leaf 22312), (2, leaf 22287), (3, leaf 22313), (7, leaf 22314), (15, leaf 22315), (31, leaf 22316)],
  branch [(0, leaf 22290), (1, leaf 22291), (2, leaf 22237), (3, leaf 22292), (7, leaf 22293), (15, leaf 22294), (31, leaf 22279)],
  branch [(0, leaf 22317), (1, leaf 22307), (3, leaf 22309), (7, leaf 22310), (15, leaf 22311), (31, leaf 22279), (128, leaf 22318)],
  branch [(0, leaf 22319), (1, leaf 22320), (2, leaf 22321), (3, leaf 22322), (7, leaf 22323), (15, leaf 22324), (31, leaf 22325), (63, leaf 22326), (127, leaf 22327), (255, leaf 22328)],
  branch [(0, leaf 22329), (1, leaf 22330), (2, leaf 22331), (3, leaf 22332), (5, leaf 22333), (6, leaf 22334), (7, leaf 22335), (11, leaf 22336), (15, leaf 22337), (27, leaf 22338), (31, leaf 22339), (59, leaf 22340), (63, leaf 22341), (123, leaf 22342), (127, leaf 22343), (251, leaf 22344), (255, leaf 22345)],
  branch [(0, leaf 22346), (1, leaf 22347), (2, leaf 22348), (3, leaf 22349), (7, leaf 22350), (15, leaf 22351), (31, leaf 22352), (63, leaf 22353), (127, leaf 22327), (255, leaf 22328)],
  branch [(0, leaf 22354), (1, leaf 22355), (2, leaf 22321), (3, leaf 22356), (7, leaf 22357), (15, leaf 22358), (31, leaf 22359), (63, leaf 22360), (127, leaf 22327), (255, leaf 22328)],
  branch [(0, leaf 22361), (1, leaf 22330), (2, leaf 22362), (3, leaf 22363), (5, leaf 22333), (6, leaf 22364), (7, leaf 22335), (11, leaf 22365), (15, leaf 22337), (27, leaf 22366), (31, leaf 22339), (59, leaf 22367), (63, leaf 22341), (123, leaf 22368), (127, leaf 22343), (251, leaf 22369), (255, leaf 22345)],
  branch [(0, leaf 22370), (1, leaf 22371), (2, leaf 22372), (3, leaf 22373), (7, leaf 22374), (15, leaf 22375), (31, leaf 22376), (63, leaf 22377), (127, leaf 22327), (255, leaf 22328)],
  branch [(0, leaf 22378), (1, leaf 22379), (2, leaf 22380), (3, leaf 22381), (7, leaf 22382), (15, leaf 22383), (31, leaf 22384), (63, leaf 22385)],
  branch [(0, leaf 22386), (1, leaf 22387), (2, leaf 22388), (3, leaf 22389), (7, leaf 22390), (15, leaf 22391), (31, leaf 22392), (63, leaf 22385)],
  branch [(0, leaf 22393), (1, leaf 22379), (2, leaf 22380), (3, leaf 22381), (7, leaf 22394), (15, leaf 22395), (31, leaf 22396)],
  branch [(0, leaf 22397), (1, leaf 22398), (2, leaf 22399), (3, leaf 22400), (5, leaf 22401), (6, leaf 22402), (7, leaf 22403), (11, leaf 22404), (15, leaf 22405), (27, leaf 22406), (31, leaf 22407), (59, leaf 22408), (63, leaf 22409), (123, leaf 22410), (127, leaf 22411), (251, leaf 22412), (255, leaf 22413)],
  branch [(0, leaf 22414), (1, leaf 22379), (2, leaf 22388), (3, leaf 22381), (7, leaf 22415)],
  branch [(0, leaf 22416), (1, leaf 22417), (2, leaf 22380), (3, leaf 22418), (7, leaf 22415)],
  branch [(0, leaf 22416), (1, leaf 22417), (2, leaf 22380), (3, leaf 22418), (7, leaf 22419), (15, leaf 22420), (31, leaf 22421), (63, leaf 22385)],
  branch [(0, leaf 22422), (1, leaf 22423), (2, leaf 22424), (3, leaf 22425), (5, leaf 22426), (6, leaf 22427), (7, leaf 22419), (11, leaf 22428), (15, leaf 22420), (27, leaf 22429), (31, leaf 22421), (59, leaf 22430), (63, leaf 22431), (123, leaf 22432), (127, leaf 22411), (251, leaf 22433), (255, leaf 22413)],
  branch [(0, leaf 22434), (1, leaf 22387), (2, leaf 22435), (3, leaf 22389), (7, leaf 22436), (15, leaf 22437), (31, leaf 22438), (63, leaf 22385)],
  branch [(0, leaf 22439), (1, leaf 22379), (2, leaf 22380), (3, leaf 22381), (7, leaf 22415)],
  branch [(0, leaf 22378), (1, leaf 22379), (2, leaf 22380), (3, leaf 22381), (7, leaf 22382), (15, leaf 22383), (31, leaf 22384), (63, leaf 22385)],
  branch [(0, leaf 22393), (1, leaf 22379), (2, leaf 22380), (3, leaf 22381), (7, leaf 22394), (15, leaf 22395), (31, leaf 22396)],
  branch [(0, leaf 22397), (1, leaf 22440), (2, leaf 22399), (3, leaf 22400), (6, leaf 22402), (7, leaf 22403), (9, leaf 22441), (11, leaf 22406), (15, leaf 22405), (31, leaf 22407), (41, leaf 22442), (43, leaf 22408), (63, leaf 22409), (105, leaf 22443), (107, leaf 22410), (127, leaf 22411), (233, leaf 22444), (235, leaf 22412), (255, leaf 22413)],
  branch [(0, leaf 22414), (1, leaf 22379), (2, leaf 22388), (3, leaf 22381), (7, leaf 22415)],
  branch [(0, leaf 22416), (1, leaf 22417), (2, leaf 22380), (3, leaf 22418), (7, leaf 22415)],
  branch [(0, leaf 22445), (1, leaf 22379), (3, leaf 22381), (7, leaf 22415), (128, leaf 22446)],
  branch [(0, leaf 22447), (1, leaf 22448), (2, leaf 22449), (3, leaf 22450), (7, leaf 22451), (15, leaf 22452), (31, leaf 22453), (63, leaf 22454)],
  branch [(0, leaf 22455), (1, leaf 22456), (2, leaf 22457), (3, leaf 22458), (7, leaf 22459), (15, leaf 22460), (31, leaf 22461), (63, leaf 22462), (127, leaf 22463), (255, leaf 22464)],
  branch [(0, leaf 22465), (1, leaf 22466), (2, leaf 22467), (3, leaf 22468), (7, leaf 22469), (15, leaf 22470), (31, leaf 22471)],
  branch [(0, leaf 22472), (1, leaf 22456), (2, leaf 22457), (3, leaf 22458), (7, leaf 22459), (15, leaf 22460), (31, leaf 22461), (63, leaf 22462), (127, leaf 22463), (255, leaf 22464)],
  branch [(0, leaf 22465), (1, leaf 22466), (2, leaf 22467), (3, leaf 22468), (7, leaf 22469), (15, leaf 22470), (31, leaf 22471)],
  branch [(0, leaf 22472), (1, leaf 22473), (2, leaf 22457), (3, leaf 22474), (7, leaf 22475), (15, leaf 22476), (31, leaf 22477)],
  branch [(0, leaf 22465), (1, leaf 22478), (2, leaf 22467), (3, leaf 22479), (7, leaf 22480), (15, leaf 22481), (31, leaf 22482)],
  branch [(0, leaf 22483), (1, leaf 22466), (2, leaf 22484), (3, leaf 22468), (7, leaf 22469), (15, leaf 22470), (31, leaf 22485), (63, leaf 22486), (127, leaf 22463), (255, leaf 22464)],
  branch [(0, leaf 22487), (1, leaf 22488), (2, leaf 22489), (3, leaf 22490), (7, leaf 22491), (15, leaf 22492), (31, leaf 22471)],
  branch [(0, leaf 22493), (1, leaf 22494), (2, leaf 22495), (3, leaf 22496), (7, leaf 22497), (15, leaf 22498), (31, leaf 22471)],
  branch [(0, leaf 22499), (1, leaf 22494), (2, leaf 22495), (3, leaf 22496), (7, leaf 22497), (15, leaf 22498), (31, leaf 22471)],
  branch [(0, leaf 22500), (1, leaf 22501), (2, leaf 22495), (3, leaf 22502), (7, leaf 22503), (15, leaf 22504), (31, leaf 22482)],
  branch [(0, leaf 22472), (1, leaf 22456), (2, leaf 22457), (3, leaf 22458), (7, leaf 22459), (15, leaf 22460), (31, leaf 22461), (63, leaf 22462), (127, leaf 22463), (255, leaf 22464)],
  branch [(0, leaf 22465), (1, leaf 22466), (2, leaf 22467), (3, leaf 22468), (7, leaf 22469), (15, leaf 22470), (31, leaf 22471)],
  branch [(0, leaf 22505), (1, leaf 22494), (3, leaf 22496), (7, leaf 22497), (15, leaf 22498), (31, leaf 22471), (128, leaf 22506)],
  branch [(0, leaf 22507), (1, leaf 22508), (2, leaf 22509), (3, leaf 22510), (5, leaf 22511), (6, leaf 22512), (7, leaf 22513), (11, leaf 22514), (15, leaf 22515), (27, leaf 22516), (31, leaf 22517), (59, leaf 22518), (63, leaf 22519), (123, leaf 22520), (127, leaf 22521), (251, leaf 22522), (255, leaf 22523)],
  branch [(0, leaf 22507), (1, leaf 22524), (2, leaf 22525), (3, leaf 22526), (7, leaf 22527), (15, leaf 22528), (31, leaf 22529), (63, leaf 22530), (127, leaf 22531), (255, leaf 22532)],
  branch [(0, leaf 22507), (1, leaf 22508), (2, leaf 22509), (3, leaf 22533), (5, leaf 22511), (6, leaf 22512), (7, leaf 22513), (11, leaf 22534), (15, leaf 22515), (27, leaf 22535), (31, leaf 22517), (59, leaf 22536), (63, leaf 22519), (123, leaf 22537), (127, leaf 22521), (251, branch [(0, leaf 16858), (1, leaf 16859)]), (255, leaf 22523)],
  branch [(0, leaf 22538), (1, leaf 22539), (2, leaf 22540), (3, leaf 22541), (5, leaf 22542), (6, leaf 22543), (7, leaf 22544), (11, leaf 22545), (15, leaf 22546), (27, leaf 22547), (31, leaf 22548), (59, leaf 22549), (63, leaf 22550), (123, leaf 22551), (127, leaf 22552), (251, leaf 22553), (255, leaf 22554)],
  branch [(0, leaf 22370), (1, leaf 22555), (2, leaf 22525), (3, leaf 22556), (7, leaf 22557), (15, leaf 22558), (31, leaf 22559), (63, leaf 22560), (127, leaf 22531), (255, leaf 22532)],
  branch [(0, leaf 22507), (1, leaf 22524), (2, leaf 22525), (3, leaf 22526), (7, leaf 22527), (15, leaf 22528), (31, leaf 22529), (63, leaf 22530), (127, leaf 22531), (255, leaf 22532)],
  branch [(0, leaf 22561), (1, leaf 22562), (2, leaf 22563), (3, leaf 22564), (7, leaf 22565), (15, leaf 22566), (31, leaf 22567), (63, leaf 22568), (127, leaf 22531), (255, leaf 22532)],
  branch [(0, leaf 22569), (1, leaf 22570), (2, leaf 22287), (3, leaf 22571), (7, leaf 22572), (15, leaf 22573), (31, leaf 22574)],
  branch [(0, leaf 22575), (1, leaf 22246), (2, leaf 22287), (3, leaf 22576), (7, leaf 22577), (15, leaf 22578), (31, leaf 22579)],
  branch [(0, leaf 22253), (1, leaf 22580), (2, leaf 22254), (3, leaf 22581), (7, leaf 22582), (15, leaf 22583), (31, leaf 22584)],
  branch [(0, leaf 22585), (1, leaf 22259), (2, leaf 22586), (3, leaf 22260), (7, leaf 22261), (15, leaf 22262), (31, leaf 22263), (63, leaf 22264), (127, leaf 22265), (255, leaf 22266)],
  branch [(0, leaf 22286), (1, leaf 22587), (2, leaf 22287), (3, leaf 22588), (7, leaf 22589), (15, leaf 22590), (31, leaf 22574)],
  branch [(0, leaf 22591), (1, leaf 22570), (2, leaf 22586), (3, leaf 22592)],
  branch [(0, leaf 22585), (1, leaf 22259), (2, leaf 22586), (3, leaf 22260), (7, leaf 22593)],
  branch [(0, leaf 22594), (1, leaf 22595), (2, leaf 22586), (3, leaf 22592)],
  branch [(0, leaf 22286), (1, leaf 22587), (2, leaf 22287), (3, leaf 22588), (7, leaf 22589), (15, leaf 22590), (31, leaf 22574)],
  branch [(0, leaf 22596), (1, leaf 22597), (2, leaf 22598), (3, leaf 22599), (7, leaf 22600), (15, leaf 22601), (31, leaf 22602)],
  branch [(0, leaf 22306), (1, leaf 22603), (2, leaf 22604), (3, leaf 22605), (7, leaf 22606), (15, leaf 22607), (31, leaf 22602)],
  branch [(0, leaf 22608), (1, leaf 22609), (2, leaf 22610), (3, leaf 22611), (7, leaf 22612), (15, leaf 22613), (31, leaf 22602)],
  branch [(0, leaf 22614), (1, leaf 22609), (2, leaf 22610), (3, leaf 22611), (7, leaf 22612), (15, leaf 22613), (31, leaf 22602)],
  branch [(0, leaf 22615), (1, leaf 22616), (2, leaf 22610), (3, leaf 22617), (7, leaf 22618), (15, leaf 22619), (31, leaf 22620)],
  branch [(0, leaf 22621), (1, leaf 22622), (3, leaf 22623), (7, leaf 22624), (15, leaf 22625), (31, leaf 22626), (64, leaf 22627)],
  branch [(0, leaf 22628), (1, leaf 22629), (2, leaf 22630), (3, leaf 22631), (7, leaf 22632)],
  branch [(0, leaf 22596), (1, leaf 22597), (2, leaf 22598), (3, leaf 22599), (7, leaf 22600), (15, leaf 22601), (31, leaf 22602)],
  branch [(0, leaf 22633), (1, leaf 22609), (3, leaf 22611), (7, leaf 22612), (15, leaf 22613), (31, leaf 22602), (128, leaf 22634)],
  branch [(0, leaf 22635), (1, leaf 22636), (2, leaf 22637), (3, leaf 22638)],
  branch [(0, leaf 22635), (1, leaf 22639), (2, leaf 22640), (3, leaf 22641), (7, leaf 22642)],
  branch [(0, leaf 22643), (1, leaf 22644), (2, leaf 22645), (3, leaf 22638)],
  branch [(0, leaf 22635), (1, leaf 22636), (2, leaf 22637), (3, leaf 22638)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 5248) (leaf 0))

private theorem checked5248_5252 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5252) :
    checkRoot i = true :=
  checkBlock_sound (start := 5248) (count := 4) (by decide +kernel) i hl hh
private theorem checked5252_5256 (i : Nat) (hl : 5252 ≤ i) (hh : i < 5256) :
    checkRoot i = true :=
  checkBlock_sound (start := 5252) (count := 4) (by decide +kernel) i hl hh
private theorem checked5248_5256 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5256) :
    checkRoot i = true :=
  replay_split checked5248_5252 checked5252_5256 i hl hh
private theorem checked5256_5260 (i : Nat) (hl : 5256 ≤ i) (hh : i < 5260) :
    checkRoot i = true :=
  checkBlock_sound (start := 5256) (count := 4) (by decide +kernel) i hl hh
private theorem checked5260_5264 (i : Nat) (hl : 5260 ≤ i) (hh : i < 5264) :
    checkRoot i = true :=
  checkBlock_sound (start := 5260) (count := 4) (by decide +kernel) i hl hh
private theorem checked5256_5264 (i : Nat) (hl : 5256 ≤ i) (hh : i < 5264) :
    checkRoot i = true :=
  replay_split checked5256_5260 checked5260_5264 i hl hh
private theorem checked5248_5264 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5264) :
    checkRoot i = true :=
  replay_split checked5248_5256 checked5256_5264 i hl hh
private theorem checked5264_5268 (i : Nat) (hl : 5264 ≤ i) (hh : i < 5268) :
    checkRoot i = true :=
  checkBlock_sound (start := 5264) (count := 4) (by decide +kernel) i hl hh
private theorem checked5268_5272 (i : Nat) (hl : 5268 ≤ i) (hh : i < 5272) :
    checkRoot i = true :=
  checkBlock_sound (start := 5268) (count := 4) (by decide +kernel) i hl hh
private theorem checked5264_5272 (i : Nat) (hl : 5264 ≤ i) (hh : i < 5272) :
    checkRoot i = true :=
  replay_split checked5264_5268 checked5268_5272 i hl hh
private theorem checked5272_5276 (i : Nat) (hl : 5272 ≤ i) (hh : i < 5276) :
    checkRoot i = true :=
  checkBlock_sound (start := 5272) (count := 4) (by decide +kernel) i hl hh
private theorem checked5276_5280 (i : Nat) (hl : 5276 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  checkBlock_sound (start := 5276) (count := 4) (by decide +kernel) i hl hh
private theorem checked5272_5280 (i : Nat) (hl : 5272 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  replay_split checked5272_5276 checked5276_5280 i hl hh
private theorem checked5264_5280 (i : Nat) (hl : 5264 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  replay_split checked5264_5272 checked5272_5280 i hl hh
private theorem checked5248_5280 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  replay_split checked5248_5264 checked5264_5280 i hl hh
private theorem checked5280_5284 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5284) :
    checkRoot i = true :=
  checkBlock_sound (start := 5280) (count := 4) (by decide +kernel) i hl hh
private theorem checked5284_5288 (i : Nat) (hl : 5284 ≤ i) (hh : i < 5288) :
    checkRoot i = true :=
  checkBlock_sound (start := 5284) (count := 4) (by decide +kernel) i hl hh
private theorem checked5280_5288 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5288) :
    checkRoot i = true :=
  replay_split checked5280_5284 checked5284_5288 i hl hh
private theorem checked5288_5292 (i : Nat) (hl : 5288 ≤ i) (hh : i < 5292) :
    checkRoot i = true :=
  checkBlock_sound (start := 5288) (count := 4) (by decide +kernel) i hl hh
private theorem checked5292_5296 (i : Nat) (hl : 5292 ≤ i) (hh : i < 5296) :
    checkRoot i = true :=
  checkBlock_sound (start := 5292) (count := 4) (by decide +kernel) i hl hh
private theorem checked5288_5296 (i : Nat) (hl : 5288 ≤ i) (hh : i < 5296) :
    checkRoot i = true :=
  replay_split checked5288_5292 checked5292_5296 i hl hh
private theorem checked5280_5296 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5296) :
    checkRoot i = true :=
  replay_split checked5280_5288 checked5288_5296 i hl hh
private theorem checked5296_5300 (i : Nat) (hl : 5296 ≤ i) (hh : i < 5300) :
    checkRoot i = true :=
  checkBlock_sound (start := 5296) (count := 4) (by decide +kernel) i hl hh
private theorem checked5300_5304 (i : Nat) (hl : 5300 ≤ i) (hh : i < 5304) :
    checkRoot i = true :=
  checkBlock_sound (start := 5300) (count := 4) (by decide +kernel) i hl hh
private theorem checked5296_5304 (i : Nat) (hl : 5296 ≤ i) (hh : i < 5304) :
    checkRoot i = true :=
  replay_split checked5296_5300 checked5300_5304 i hl hh
private theorem checked5304_5308 (i : Nat) (hl : 5304 ≤ i) (hh : i < 5308) :
    checkRoot i = true :=
  checkBlock_sound (start := 5304) (count := 4) (by decide +kernel) i hl hh
private theorem checked5308_5312 (i : Nat) (hl : 5308 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  checkBlock_sound (start := 5308) (count := 4) (by decide +kernel) i hl hh
private theorem checked5304_5312 (i : Nat) (hl : 5304 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5304_5308 checked5308_5312 i hl hh
private theorem checked5296_5312 (i : Nat) (hl : 5296 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5296_5304 checked5304_5312 i hl hh
private theorem checked5280_5312 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5280_5296 checked5296_5312 i hl hh
private theorem checked5248_5312 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5248_5280 checked5280_5312 i hl hh
private theorem checked5312_5316 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5316) :
    checkRoot i = true :=
  checkBlock_sound (start := 5312) (count := 4) (by decide +kernel) i hl hh
private theorem checked5316_5320 (i : Nat) (hl : 5316 ≤ i) (hh : i < 5320) :
    checkRoot i = true :=
  checkBlock_sound (start := 5316) (count := 4) (by decide +kernel) i hl hh
private theorem checked5312_5320 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5320) :
    checkRoot i = true :=
  replay_split checked5312_5316 checked5316_5320 i hl hh
private theorem checked5320_5324 (i : Nat) (hl : 5320 ≤ i) (hh : i < 5324) :
    checkRoot i = true :=
  checkBlock_sound (start := 5320) (count := 4) (by decide +kernel) i hl hh
private theorem checked5324_5328 (i : Nat) (hl : 5324 ≤ i) (hh : i < 5328) :
    checkRoot i = true :=
  checkBlock_sound (start := 5324) (count := 4) (by decide +kernel) i hl hh
private theorem checked5320_5328 (i : Nat) (hl : 5320 ≤ i) (hh : i < 5328) :
    checkRoot i = true :=
  replay_split checked5320_5324 checked5324_5328 i hl hh
private theorem checked5312_5328 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5328) :
    checkRoot i = true :=
  replay_split checked5312_5320 checked5320_5328 i hl hh
private theorem checked5328_5332 (i : Nat) (hl : 5328 ≤ i) (hh : i < 5332) :
    checkRoot i = true :=
  checkBlock_sound (start := 5328) (count := 4) (by decide +kernel) i hl hh
private theorem checked5332_5336 (i : Nat) (hl : 5332 ≤ i) (hh : i < 5336) :
    checkRoot i = true :=
  checkBlock_sound (start := 5332) (count := 4) (by decide +kernel) i hl hh
private theorem checked5328_5336 (i : Nat) (hl : 5328 ≤ i) (hh : i < 5336) :
    checkRoot i = true :=
  replay_split checked5328_5332 checked5332_5336 i hl hh
private theorem checked5336_5340 (i : Nat) (hl : 5336 ≤ i) (hh : i < 5340) :
    checkRoot i = true :=
  checkBlock_sound (start := 5336) (count := 4) (by decide +kernel) i hl hh
private theorem checked5340_5344 (i : Nat) (hl : 5340 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  checkBlock_sound (start := 5340) (count := 4) (by decide +kernel) i hl hh
private theorem checked5336_5344 (i : Nat) (hl : 5336 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  replay_split checked5336_5340 checked5340_5344 i hl hh
private theorem checked5328_5344 (i : Nat) (hl : 5328 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  replay_split checked5328_5336 checked5336_5344 i hl hh
private theorem checked5312_5344 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  replay_split checked5312_5328 checked5328_5344 i hl hh
private theorem checked5344_5348 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5348) :
    checkRoot i = true :=
  checkBlock_sound (start := 5344) (count := 4) (by decide +kernel) i hl hh
private theorem checked5348_5352 (i : Nat) (hl : 5348 ≤ i) (hh : i < 5352) :
    checkRoot i = true :=
  checkBlock_sound (start := 5348) (count := 4) (by decide +kernel) i hl hh
private theorem checked5344_5352 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5352) :
    checkRoot i = true :=
  replay_split checked5344_5348 checked5348_5352 i hl hh
private theorem checked5352_5356 (i : Nat) (hl : 5352 ≤ i) (hh : i < 5356) :
    checkRoot i = true :=
  checkBlock_sound (start := 5352) (count := 4) (by decide +kernel) i hl hh
private theorem checked5356_5360 (i : Nat) (hl : 5356 ≤ i) (hh : i < 5360) :
    checkRoot i = true :=
  checkBlock_sound (start := 5356) (count := 4) (by decide +kernel) i hl hh
private theorem checked5352_5360 (i : Nat) (hl : 5352 ≤ i) (hh : i < 5360) :
    checkRoot i = true :=
  replay_split checked5352_5356 checked5356_5360 i hl hh
private theorem checked5344_5360 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5360) :
    checkRoot i = true :=
  replay_split checked5344_5352 checked5352_5360 i hl hh
private theorem checked5360_5364 (i : Nat) (hl : 5360 ≤ i) (hh : i < 5364) :
    checkRoot i = true :=
  checkBlock_sound (start := 5360) (count := 4) (by decide +kernel) i hl hh
private theorem checked5364_5368 (i : Nat) (hl : 5364 ≤ i) (hh : i < 5368) :
    checkRoot i = true :=
  checkBlock_sound (start := 5364) (count := 4) (by decide +kernel) i hl hh
private theorem checked5360_5368 (i : Nat) (hl : 5360 ≤ i) (hh : i < 5368) :
    checkRoot i = true :=
  replay_split checked5360_5364 checked5364_5368 i hl hh
private theorem checked5368_5372 (i : Nat) (hl : 5368 ≤ i) (hh : i < 5372) :
    checkRoot i = true :=
  checkBlock_sound (start := 5368) (count := 4) (by decide +kernel) i hl hh
private theorem checked5372_5376 (i : Nat) (hl : 5372 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  checkBlock_sound (start := 5372) (count := 4) (by decide +kernel) i hl hh
private theorem checked5368_5376 (i : Nat) (hl : 5368 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5368_5372 checked5372_5376 i hl hh
private theorem checked5360_5376 (i : Nat) (hl : 5360 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5360_5368 checked5368_5376 i hl hh
private theorem checked5344_5376 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5344_5360 checked5360_5376 i hl hh
private theorem checked5312_5376 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5312_5344 checked5344_5376 i hl hh
private theorem checked5248_5376 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5248_5312 checked5312_5376 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5248 ≤ i)
    (hh : i < 5376) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5248_5376 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5248
