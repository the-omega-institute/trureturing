/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots1920
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 1920. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1920

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 11227), (1, leaf 11214), (3, leaf 11216), (7, leaf 11217), (15, leaf 11218), (31, leaf 11158), (128, leaf 11228)],
  branch [(0, leaf 11229), (1, leaf 11177), (3, leaf 11219), (7, leaf 11220), (15, leaf 11221), (31, leaf 11222), (128, leaf 10773)],
  branch [(0, leaf 11230), (1, leaf 11144), (3, leaf 11181), (7, leaf 11182), (15, leaf 11183), (31, leaf 11184), (63, leaf 10737), (127, leaf 11174), (128, leaf 10775), (255, leaf 11175)],
  branch [(0, leaf 11231), (1, leaf 11186), (3, leaf 11187), (7, leaf 11188), (15, leaf 11189), (31, leaf 11158), (128, leaf 11232)],
  branch [(0, leaf 11233), (128, branch [(0, leaf 14388), (1, leaf 14389), (3, leaf 14390)]), (129, branch [(0, leaf 14391), (1, leaf 14392), (3, leaf 14393)]), (130, leaf 11175), (132, leaf 11234), (136, leaf 11235), (144, branch [(0, leaf 14394), (1, leaf 14395)]), (145, leaf 11148), (160, branch [(0, leaf 14396), (1, leaf 14397), (3, leaf 14398)]), (161, branch [(0, leaf 14391), (1, leaf 14392), (3, leaf 14393)]), (176, branch [(0, leaf 14394), (1, leaf 14399)]), (192, branch [(0, leaf 14400), (1, leaf 14401), (3, leaf 14402)]), (193, branch [(0, leaf 14391), (1, leaf 14392), (3, leaf 14393)]), (208, branch [(0, leaf 14394), (1, leaf 14289)]), (224, branch [(0, leaf 14396), (1, leaf 14397), (3, leaf 14398)]), (225, branch [(0, leaf 14391), (1, leaf 14392), (3, leaf 14393)]), (240, branch [(0, leaf 14394), (1, leaf 14399)])],
  branch [(0, leaf 11236), (1, leaf 11237), (2, leaf 11238), (3, leaf 11239), (5, leaf 11240), (6, leaf 11241), (7, leaf 11242), (11, leaf 11243), (13, leaf 11244), (14, leaf 11245), (15, leaf 11246), (23, leaf 11247), (31, leaf 11248), (55, leaf 11249), (63, leaf 11250), (119, leaf 11251), (127, leaf 11252), (247, leaf 11253), (255, leaf 11254)],
  branch [(0, leaf 11255), (1, leaf 11256), (2, leaf 11257), (3, leaf 11258), (5, leaf 11259), (6, leaf 11260), (7, leaf 11261), (11, leaf 11243), (13, leaf 11244), (14, leaf 11262), (15, leaf 11263), (23, leaf 11264), (31, leaf 11265), (55, leaf 11266), (63, leaf 11267), (119, leaf 11251), (127, leaf 11252), (247, leaf 11253), (255, leaf 11254)],
  branch [(0, leaf 11268), (1, leaf 11269), (2, leaf 11270), (3, leaf 11271), (5, leaf 11272), (6, leaf 11273), (7, leaf 11274), (11, leaf 11243), (13, leaf 11244), (14, leaf 11275), (15, leaf 11276), (23, leaf 11277), (31, leaf 11278), (55, leaf 11279), (63, leaf 11280), (119, leaf 11251), (127, leaf 11281), (247, leaf 11253), (255, leaf 11282)],
  branch [(0, leaf 11283), (1, leaf 11284), (2, leaf 11285), (3, leaf 11286), (7, leaf 11287), (15, leaf 11288), (31, leaf 11289), (63, leaf 11290), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11293), (1, leaf 11294), (2, leaf 11295), (3, leaf 11296), (5, leaf 11297), (6, leaf 11298), (7, leaf 11299), (11, leaf 11300), (13, leaf 11301), (14, leaf 11275), (15, leaf 11302), (23, leaf 11303), (31, leaf 11304), (55, leaf 11305), (63, leaf 11306), (119, leaf 11307), (127, leaf 11308), (247, leaf 11309), (255, leaf 11310)],
  branch [(0, leaf 11311), (1, leaf 11312), (2, leaf 11313), (3, leaf 11314), (7, leaf 11315), (15, leaf 11316), (31, leaf 11317), (63, leaf 11318), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11319), (1, leaf 11320), (2, leaf 11321), (3, leaf 11322), (5, leaf 11323), (6, leaf 11324), (7, leaf 11325), (11, leaf 11300), (13, leaf 11301), (14, leaf 11245), (15, leaf 11246), (23, leaf 11326), (31, leaf 11248), (55, leaf 11327), (63, leaf 11250), (119, leaf 11307), (127, leaf 11252), (247, leaf 11309), (255, leaf 11254)],
  branch [(0, leaf 11328), (1, leaf 11329), (2, leaf 11330), (3, leaf 11331), (7, leaf 11332), (15, leaf 11333), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11336), (1, leaf 11329), (2, leaf 11285), (3, leaf 11337), (7, leaf 11338), (15, leaf 11339), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11236), (1, leaf 11237), (2, leaf 11238), (3, leaf 11239), (5, leaf 11240), (6, leaf 11241), (7, leaf 11242), (11, leaf 11243), (13, leaf 11244), (14, leaf 11245), (15, leaf 11246), (23, leaf 11247), (31, leaf 11248), (55, leaf 11249), (63, leaf 11250), (119, leaf 11251), (127, leaf 11252), (247, leaf 11253), (255, leaf 11254)],
  branch [(0, leaf 11342), (1, leaf 11312), (2, leaf 11330), (3, leaf 11331), (7, leaf 11332), (15, leaf 11333), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11343), (1, leaf 11312), (2, leaf 11285), (3, leaf 11337), (7, leaf 11338), (15, leaf 11339), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11344), (1, leaf 11284), (2, leaf 11313), (3, leaf 11286), (7, leaf 11287), (15, leaf 11288), (31, leaf 11289), (63, leaf 11290), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11255), (1, leaf 11345), (2, leaf 11257), (3, leaf 11346), (5, leaf 11347), (6, leaf 11260), (7, leaf 11348), (11, leaf 11300), (13, leaf 11301), (14, leaf 11262), (15, leaf 11263), (23, leaf 11349), (31, leaf 11265), (55, leaf 11350), (63, leaf 11267), (119, leaf 11307), (127, leaf 11252), (247, leaf 11309), (255, leaf 11254)],
  branch [(0, leaf 11268), (1, leaf 11294), (2, leaf 11270), (3, leaf 11296), (5, leaf 11297), (6, leaf 11273), (7, leaf 11299), (11, leaf 11300), (13, leaf 11301), (14, leaf 11275), (15, leaf 11276), (23, leaf 11303), (31, leaf 11278), (55, leaf 11305), (63, leaf 11280), (119, leaf 11307), (127, leaf 11281), (247, leaf 11309), (255, leaf 11282)],
  branch [(0, leaf 11293), (1, leaf 11329), (2, leaf 11285), (3, leaf 11337), (7, leaf 11338), (15, leaf 11339), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11255), (1, leaf 11351), (2, leaf 11257), (3, leaf 11352), (6, leaf 11260), (7, leaf 11353), (14, leaf 11262), (15, leaf 11263), (17, leaf 11354), (19, leaf 11355), (23, leaf 11356), (31, leaf 11265), (63, leaf 11267), (81, leaf 11357), (83, leaf 11358), (87, leaf 11359), (127, leaf 11252), (209, branch [(0, leaf 14403), (1, leaf 14404)]), (211, branch [(0, leaf 14405), (1, leaf 14406)]), (213, branch [(0, leaf 14403), (1, leaf 14407)]), (215, branch [(0, leaf 14408), (1, leaf 14409)]), (241, branch [(0, leaf 14403), (1, leaf 14404)]), (243, branch [(0, leaf 14405), (1, leaf 14406)]), (245, branch [(0, leaf 14403), (1, leaf 14407)]), (247, branch [(0, leaf 14408), (1, leaf 14409)]), (249, leaf 11360), (251, leaf 11361), (255, leaf 11254)],
  branch [(0, leaf 11268), (1, leaf 11362), (2, leaf 11270), (3, leaf 11363), (6, leaf 11273), (7, leaf 11364), (14, leaf 11275), (15, leaf 11276), (17, leaf 11365), (19, leaf 11366), (23, leaf 11367), (31, leaf 11278), (63, leaf 11280), (81, leaf 11368), (83, leaf 11369), (87, leaf 11370), (127, leaf 11281), (209, branch [(0, leaf 14410), (1, leaf 14411)]), (211, branch [(0, leaf 14412), (1, leaf 14413)]), (213, branch [(0, leaf 14410), (1, leaf 14414)]), (215, branch [(0, leaf 14415), (1, leaf 14416)]), (241, branch [(0, leaf 14410), (1, leaf 14411)]), (243, branch [(0, leaf 14412), (1, leaf 14413)]), (245, branch [(0, leaf 14410), (1, leaf 14414)]), (247, branch [(0, leaf 14415), (1, leaf 14416)]), (249, leaf 11371), (251, leaf 11372), (255, leaf 11282)],
  branch [(0, leaf 11373), (1, leaf 11329), (2, leaf 11374), (3, leaf 11375), (7, leaf 11376), (15, leaf 11377), (31, leaf 11378), (63, leaf 11379), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11107), (1, leaf 11312), (2, leaf 11313), (3, leaf 11314), (7, leaf 11315), (15, leaf 11316), (31, leaf 11317), (63, leaf 11318), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11111), (1, leaf 11320), (2, leaf 11380), (3, leaf 11322), (5, leaf 11323), (6, leaf 11381), (7, leaf 11325), (11, leaf 11300), (13, leaf 11301), (14, leaf 11245), (15, leaf 11246), (23, leaf 11326), (31, leaf 11248), (55, leaf 11327), (63, leaf 11250), (119, leaf 11307), (127, leaf 11252), (247, leaf 11309), (255, leaf 11254)],
  branch [(0, leaf 11112), (1, leaf 11329), (2, leaf 11330), (3, leaf 11331), (7, leaf 11332), (15, leaf 11333), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11382), (1, leaf 11329), (2, leaf 11285), (3, leaf 11337), (7, leaf 11338), (15, leaf 11339), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11311), (1, leaf 11312), (2, leaf 11313), (3, leaf 11314), (7, leaf 11315), (15, leaf 11316), (31, leaf 11317), (63, leaf 11318), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11319), (1, leaf 11383), (2, leaf 11321), (3, leaf 11384), (6, leaf 11324), (7, leaf 11385), (14, leaf 11245), (15, leaf 11246), (17, leaf 11386), (19, leaf 11387), (23, leaf 11388), (31, leaf 11248), (63, leaf 11250), (81, leaf 11389), (83, leaf 11390), (87, leaf 11391), (127, leaf 11252), (209, branch [(0, leaf 14417), (1, leaf 14418)]), (211, branch [(0, leaf 14419), (1, leaf 14420)]), (213, branch [(0, leaf 14417), (1, leaf 14421)]), (215, branch [(0, leaf 14422), (1, leaf 14423)]), (241, branch [(0, leaf 14417), (1, leaf 14418)]), (243, branch [(0, leaf 14419), (1, leaf 14420)]), (245, branch [(0, leaf 14417), (1, leaf 14421)]), (247, branch [(0, leaf 14422), (1, leaf 14423)]), (249, leaf 11392), (251, leaf 11393), (255, leaf 11254)],
  branch [(0, leaf 11328), (1, leaf 11394), (2, leaf 11330), (17, leaf 11395), (19, leaf 11331), (23, leaf 11332), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11336), (1, leaf 11396), (2, leaf 11285), (17, leaf 11397), (19, leaf 11337), (23, leaf 11338), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11236), (1, leaf 11237), (2, leaf 11238), (3, leaf 11239), (5, leaf 11240), (6, leaf 11241), (7, leaf 11242), (11, leaf 11243), (13, leaf 11244), (14, leaf 11245), (15, leaf 11246), (23, leaf 11247), (31, leaf 11248), (55, leaf 11249), (63, leaf 11250), (119, leaf 11251), (127, leaf 11252), (247, leaf 11253), (255, leaf 11254)],
  branch [(0, leaf 11342), (1, leaf 11312), (2, leaf 11330), (3, leaf 11331), (7, leaf 11332), (15, leaf 11333), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11343), (1, leaf 11312), (2, leaf 11285), (3, leaf 11337), (7, leaf 11338), (15, leaf 11339), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11344), (1, leaf 11284), (2, leaf 11313), (3, leaf 11286), (7, leaf 11287), (15, leaf 11288), (31, leaf 11289), (63, leaf 11290), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11255), (1, leaf 11351), (2, leaf 11257), (3, leaf 11352), (6, leaf 11260), (7, leaf 11353), (14, leaf 11262), (15, leaf 11263), (17, leaf 11354), (19, leaf 11355), (23, leaf 11356), (31, leaf 11265), (63, leaf 11267), (81, leaf 11357), (83, leaf 11358), (87, leaf 11359), (127, leaf 11252), (209, branch [(0, leaf 14403), (1, leaf 14404)]), (211, branch [(0, leaf 14405), (1, leaf 14406)]), (213, branch [(0, leaf 14403), (1, leaf 14424)]), (215, branch [(0, leaf 14408), (1, leaf 14409)]), (241, branch [(0, leaf 14403), (1, leaf 14404)]), (243, branch [(0, leaf 14405), (1, leaf 14406)]), (245, branch [(0, leaf 14403), (1, leaf 14424)]), (247, branch [(0, leaf 14408), (1, leaf 14409)]), (249, leaf 11360), (251, leaf 11361), (255, leaf 11254)],
  branch [(0, leaf 11268), (1, leaf 11362), (2, leaf 11270), (3, leaf 11363), (6, leaf 11273), (7, leaf 11364), (14, leaf 11275), (15, leaf 11276), (17, leaf 11365), (19, leaf 11366), (23, leaf 11367), (31, leaf 11278), (63, leaf 11280), (81, leaf 11368), (83, leaf 11369), (87, leaf 11370), (127, leaf 11281), (209, branch [(0, leaf 14410), (1, leaf 14425)]), (211, branch [(0, leaf 14412), (1, leaf 14426)]), (213, branch [(0, leaf 14410), (1, leaf 14414)]), (215, branch [(0, leaf 14415), (1, leaf 14427)]), (241, branch [(0, leaf 14410), (1, leaf 14425)]), (243, branch [(0, leaf 14412), (1, leaf 14426)]), (245, branch [(0, leaf 14410), (1, leaf 14414)]), (247, branch [(0, leaf 14415), (1, leaf 14427)]), (249, leaf 11371), (251, leaf 11372), (255, leaf 11282)],
  branch [(0, leaf 11293), (1, leaf 11396), (2, leaf 11285), (17, leaf 11397), (19, leaf 11337), (23, leaf 11338), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11398), (1, leaf 11329), (3, leaf 11399), (7, leaf 11400), (15, leaf 11401), (31, leaf 11402), (63, leaf 11403), (127, leaf 11291), (128, leaf 11404), (255, leaf 11292)],
  branch [(0, leaf 11405), (1, leaf 11406), (17, leaf 11407), (19, leaf 11375), (23, leaf 11376), (31, leaf 11378), (63, leaf 11379), (127, leaf 11291), (128, leaf 11408), (255, leaf 11292)],
  branch [(0, leaf 11409), (1, leaf 11312), (3, leaf 11314), (7, leaf 11315), (15, leaf 11316), (31, leaf 11317), (63, leaf 11318), (127, leaf 11291), (128, leaf 11410), (255, leaf 11292)],
  branch [(0, leaf 11411), (1, leaf 11412), (17, leaf 11413), (81, leaf 11389), (83, leaf 11390), (87, leaf 11391), (95, leaf 11248), (127, leaf 11252), (128, leaf 11414), (129, leaf 11415), (145, leaf 11416), (209, branch [(0, leaf 14428), (1, leaf 14429), (2, leaf 14430)]), (211, branch [(0, leaf 14431), (1, leaf 14432), (2, leaf 14430)]), (213, branch [(0, leaf 14428), (1, leaf 14433), (2, leaf 14430)]), (215, branch [(0, leaf 14434), (1, leaf 14435), (2, leaf 14430)]), (241, branch [(0, leaf 14428), (1, leaf 14429), (2, leaf 14430)]), (243, branch [(0, leaf 14431), (1, leaf 14432), (2, leaf 14430)]), (245, branch [(0, leaf 14428), (1, leaf 14433), (2, leaf 14430)]), (247, branch [(0, leaf 14434), (1, leaf 14435), (2, leaf 14430)]), (249, leaf 11392), (251, leaf 11393), (255, leaf 11254)],
  branch [(0, leaf 11417), (1, leaf 11394), (17, leaf 11395), (19, leaf 11331), (23, leaf 11332), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (128, leaf 11418), (255, leaf 11292)],
  branch [(0, leaf 11419), (1, leaf 11396), (17, leaf 11397), (19, leaf 11337), (23, leaf 11338), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (128, leaf 11420), (255, leaf 11292)],
  branch [(0, leaf 11421), (128, branch [(0, leaf 14436), (1, leaf 14437), (3, leaf 14438), (7, leaf 14439), (15, leaf 14440), (31, leaf 14441), (63, leaf 14442), (127, leaf 14443), (255, leaf 14444), (511, leaf 14445)]), (129, branch [(0, leaf 14446), (1, leaf 14447), (3, leaf 14448), (7, leaf 14449)]), (130, leaf 11292), (132, leaf 11422), (136, leaf 11254), (144, branch [(0, leaf 14450), (1, leaf 14451), (3, leaf 14452), (7, leaf 14453)]), (145, leaf 11423), (160, branch [(0, leaf 14454), (1, leaf 14455), (3, leaf 14456)]), (161, branch [(0, leaf 14446), (1, leaf 14447), (3, leaf 14456)]), (176, branch [(0, leaf 14450), (1, leaf 14451), (3, leaf 14457)]), (192, branch [(0, leaf 14458), (1, leaf 14459), (3, leaf 14460)]), (193, branch [(0, leaf 14446), (1, leaf 14447), (3, leaf 14460)]), (208, branch [(0, leaf 14450), (1, leaf 14451), (3, leaf 14461)]), (224, branch [(0, leaf 14454), (1, leaf 14455), (3, leaf 14456)]), (225, branch [(0, leaf 14446), (1, leaf 14447), (3, leaf 14456)]), (240, branch [(0, leaf 14450), (1, leaf 14451), (3, leaf 14457)])],
  branch [(0, leaf 11424), (1, leaf 11425), (2, leaf 11426), (3, leaf 11427), (7, leaf 11428), (15, leaf 11429)],
  branch [(0, leaf 11430), (1, leaf 11431), (2, leaf 11432), (3, leaf 11433), (7, leaf 11434), (15, leaf 11435), (31, leaf 11436), (63, leaf 11437), (127, leaf 11438), (255, leaf 11439)],
  branch [(0, leaf 11440), (1, leaf 11441), (2, leaf 11442), (3, leaf 11443), (7, leaf 11444), (15, leaf 11445), (31, leaf 11446)],
  branch [(0, leaf 11440), (1, leaf 11447), (2, leaf 11442), (3, leaf 11448), (7, leaf 11449), (15, leaf 11450), (31, leaf 11451), (63, leaf 11452), (127, leaf 11453), (255, leaf 11454)],
  branch [(0, leaf 11455), (1, leaf 11425), (2, leaf 11456), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 11460)],
  branch [(0, leaf 11461), (1, leaf 11462), (2, leaf 11463), (3, leaf 11464), (7, leaf 11465), (15, leaf 11466)],
  branch [(0, leaf 11467), (1, leaf 11462), (2, leaf 11426), (3, leaf 11468), (7, leaf 11469)],
  branch [(0, leaf 11470), (1, leaf 11425), (2, leaf 11463), (3, leaf 11471), (7, leaf 11472), (15, leaf 11473)],
  branch [(0, leaf 11474), (1, leaf 11425), (2, leaf 11426), (3, leaf 11468), (7, leaf 11475), (15, leaf 11476), (31, leaf 11446)],
  branch [(0, leaf 11477), (1, leaf 11431), (2, leaf 11478), (3, leaf 11479), (7, leaf 11480), (15, leaf 11481), (31, leaf 11482)],
  branch [(0, leaf 11424), (1, leaf 11462), (2, leaf 11426), (3, leaf 11483), (7, leaf 11484), (15, leaf 11485), (31, leaf 11486), (63, leaf 11487), (127, leaf 11453), (255, leaf 11454)],
  branch [(0, leaf 11440), (1, leaf 11488), (2, leaf 11442), (3, leaf 11443), (7, leaf 11469)],
  branch [(0, leaf 11470), (1, leaf 11425), (2, leaf 11463), (3, leaf 11427), (7, leaf 11489), (15, leaf 11490), (31, leaf 11491)],
  branch [(0, leaf 11424), (1, leaf 11492), (2, leaf 11426), (17, leaf 11493), (19, leaf 11483), (23, leaf 11484), (31, leaf 11486), (63, leaf 11487), (127, leaf 11453), (255, leaf 11454)],
  branch [(0, leaf 11440), (1, leaf 11494), (2, leaf 11442), (17, leaf 11495), (81, leaf 11496), (209, branch [(0, leaf 14462), (1, leaf 14463)]), (211, leaf 11443), (213, leaf 11497), (215, leaf 11469), (217, branch [(0, leaf 14462), (1, leaf 14464)]), (241, branch [(0, leaf 14462), (1, leaf 14463)]), (249, branch [(0, leaf 14462), (1, leaf 14464)])],
  branch [(0, leaf 11498), (1, leaf 11462), (2, leaf 11499), (3, leaf 11500)],
  branch [(0, leaf 11501), (1, leaf 11425), (2, leaf 11456), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 11460)],
  branch [(0, leaf 11502), (1, leaf 11462), (2, leaf 11463), (3, leaf 11464), (7, leaf 11465), (15, leaf 11466)],
  branch [(0, leaf 11503), (1, leaf 11462), (2, leaf 11426), (3, leaf 11468), (7, leaf 11469)],
  branch [(0, leaf 11455), (1, leaf 11425), (2, leaf 11456), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 11460)],
  branch [(0, leaf 11461), (1, leaf 11504), (2, leaf 11463), (17, leaf 11505), (19, leaf 11464), (23, leaf 11465), (31, leaf 11466)],
  branch [(0, leaf 11467), (1, leaf 11492), (2, leaf 11426), (17, leaf 11493), (19, leaf 11468), (23, leaf 11469)],
  branch [(0, leaf 11470), (1, leaf 11425), (2, leaf 11463), (3, leaf 11471), (7, leaf 11472), (15, leaf 11473)],
  branch [(0, leaf 11474), (1, leaf 11425), (2, leaf 11426), (3, leaf 11468), (7, leaf 11475), (15, leaf 11476), (31, leaf 11446)],
  branch [(0, leaf 11477), (1, leaf 11431), (2, leaf 11478), (3, leaf 11479), (7, leaf 11480), (15, leaf 11481), (31, leaf 11482)],
  branch [(0, leaf 11424), (1, leaf 11492), (2, leaf 11426), (17, leaf 11493), (19, leaf 11483), (23, leaf 11484), (31, leaf 11486), (63, leaf 11487), (127, leaf 11453), (255, leaf 11454)],
  branch [(0, leaf 11440), (1, leaf 11494), (2, leaf 11442), (17, leaf 11495), (81, leaf 11496), (209, branch [(0, leaf 14462), (1, leaf 14463)]), (211, leaf 11443), (213, leaf 11497), (215, leaf 11469), (217, branch [(0, leaf 14462), (1, leaf 14464)]), (241, branch [(0, leaf 14462), (1, leaf 14463)]), (249, branch [(0, leaf 14462), (1, leaf 14464)])],
  branch [(0, leaf 11506), (1, leaf 11462), (3, leaf 11500), (128, leaf 11507)],
  branch [(0, leaf 11508), (1, leaf 11509), (17, leaf 11510), (19, leaf 11500), (128, leaf 11511)],
  branch [(0, leaf 11512), (1, leaf 11425), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 11460), (128, leaf 11513)],
  branch [(0, leaf 11514), (1, leaf 11504), (17, leaf 11505), (19, leaf 11464), (23, leaf 11465), (31, leaf 11466), (128, leaf 11515)],
  branch [(0, leaf 11516), (1, leaf 11492), (17, leaf 11493), (19, leaf 11468), (23, leaf 11469), (128, leaf 11517)],
  branch [(0, leaf 11518), (128, branch [(0, leaf 14465), (1, leaf 14466), (3, leaf 14467)]), (129, branch [(0, leaf 14468), (1, leaf 14469), (3, leaf 14470)]), (130, leaf 11519), (132, leaf 11520), (136, leaf 11521), (144, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)]), (145, leaf 11522), (160, branch [(0, leaf 14474), (1, leaf 14475), (3, leaf 14467)]), (161, branch [(0, leaf 14468), (1, leaf 14469), (3, leaf 14470)]), (176, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)]), (192, branch [(0, leaf 14476), (1, leaf 14477), (3, leaf 14467)]), (193, branch [(0, leaf 14468), (1, leaf 14469), (3, leaf 14470)]), (208, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)]), (224, branch [(0, leaf 14474), (1, leaf 14475), (3, leaf 14467)]), (225, branch [(0, leaf 14468), (1, leaf 14469), (3, leaf 14470)]), (240, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)])],
  branch [(0, leaf 11523), (1, leaf 11524), (2, leaf 11374), (3, leaf 11525), (7, leaf 11526), (15, leaf 11527), (31, leaf 11528)],
  branch [(0, leaf 11529), (1, leaf 11530), (2, leaf 11531), (3, leaf 11532), (5, leaf 11533), (6, leaf 11534), (7, leaf 11535), (11, leaf 11536), (13, leaf 11537), (14, leaf 11538), (15, leaf 11539), (23, leaf 11540), (31, leaf 11541), (55, leaf 11542), (63, leaf 11543), (119, leaf 11544), (127, leaf 11545), (247, leaf 11546), (255, leaf 11547)],
  branch [(0, leaf 11548), (1, leaf 11010), (2, leaf 11374), (3, leaf 11525), (7, leaf 11549), (15, leaf 11550)],
  branch [(0, leaf 11551), (1, leaf 11552), (2, leaf 11285), (3, leaf 11011), (7, leaf 11553), (15, leaf 11554)],
  branch [(0, leaf 11555), (1, leaf 11284), (2, leaf 11374), (3, leaf 11525), (7, leaf 11556), (15, leaf 11550)],
  branch [(0, leaf 11557), (1, leaf 11558), (2, leaf 11559), (3, leaf 11560), (5, leaf 11561), (6, leaf 11562), (7, leaf 11348), (11, leaf 11300), (13, leaf 11563), (14, leaf 11564), (15, leaf 11565), (23, leaf 11349), (31, leaf 11566), (55, leaf 11350), (63, leaf 11567), (119, leaf 11307), (127, leaf 11308), (247, leaf 11309), (255, leaf 11310)],
  branch [(0, leaf 11568), (1, leaf 11569), (2, leaf 11570), (3, leaf 11571), (5, leaf 11572), (6, leaf 11573), (7, leaf 11574), (11, leaf 11575), (13, leaf 11537), (14, leaf 11275), (15, leaf 11576), (23, leaf 11577), (31, leaf 11578), (55, leaf 11579), (63, leaf 11580), (119, leaf 11581), (127, leaf 11545), (247, leaf 11582), (255, leaf 11547)],
  branch [(0, leaf 11583), (1, leaf 11584), (2, leaf 11585), (3, leaf 11586), (5, leaf 11587), (6, leaf 11588), (7, leaf 11589), (11, leaf 11590), (13, leaf 11591), (14, leaf 11592), (15, leaf 11593), (23, leaf 11594), (31, leaf 11595), (55, leaf 11596), (63, leaf 11597), (119, leaf 11307), (127, leaf 11545), (247, leaf 11598), (255, leaf 11547)],
  branch [(0, leaf 11599), (1, leaf 11010), (2, leaf 11285), (3, leaf 11011), (7, leaf 11553), (15, leaf 11554)],
  branch [(0, leaf 11583), (1, leaf 11284), (2, leaf 11600), (3, leaf 11601), (7, leaf 11556), (15, leaf 11550)],
  branch [(0, leaf 11529), (1, leaf 11602), (2, leaf 11531), (3, leaf 11532), (5, leaf 11533), (6, leaf 11534), (7, leaf 11535), (11, leaf 11536), (13, leaf 11537), (14, leaf 11538), (15, leaf 11539), (23, leaf 11540), (31, leaf 11541), (55, leaf 11542), (63, leaf 11543), (119, leaf 11544), (127, leaf 11545), (247, leaf 11546), (255, leaf 11547)],
  branch [(0, leaf 11548), (1, leaf 11010), (2, leaf 11374), (3, leaf 11525), (7, leaf 11549), (15, leaf 11603), (31, leaf 11528)],
  branch [(0, leaf 11604), (1, leaf 11524), (2, leaf 11285), (3, leaf 11011), (7, leaf 11553), (15, leaf 11605), (31, leaf 11606), (63, leaf 11607), (127, leaf 11608), (255, leaf 11609)],
  branch [(0, leaf 11548), (1, leaf 11558), (2, leaf 11610), (3, leaf 11611), (5, leaf 11561), (6, leaf 11612), (7, leaf 11613), (11, leaf 11536), (13, leaf 11563), (14, leaf 11538), (15, leaf 11565), (23, leaf 11614), (31, leaf 11566), (55, leaf 11615), (63, leaf 11567), (119, leaf 11544), (127, leaf 11308), (247, leaf 11546), (255, leaf 11310)],
  branch [(0, leaf 11568), (1, leaf 11569), (2, leaf 11570), (3, leaf 11571), (5, leaf 11572), (6, leaf 11573), (7, leaf 11616), (11, leaf 11575), (13, leaf 11537), (14, leaf 11275), (15, leaf 11576), (23, leaf 11577), (31, leaf 11578), (55, leaf 11579), (63, leaf 11580), (119, leaf 11581), (127, leaf 11545), (247, leaf 11582), (255, leaf 11547)],
  branch [(0, leaf 11555), (1, leaf 11584), (2, leaf 11617), (3, leaf 11618), (5, leaf 11587), (6, leaf 11619), (7, leaf 11620), (11, leaf 11621), (13, leaf 11591), (14, leaf 11622), (15, leaf 11593), (23, leaf 11623), (31, leaf 11595), (55, leaf 11624), (63, leaf 11597), (119, leaf 11625), (127, leaf 11545), (247, leaf 11626), (255, leaf 11547)],
  branch [(0, leaf 11599), (1, leaf 11010), (2, leaf 11285), (3, leaf 11011), (7, leaf 11553), (15, leaf 11554)],
  branch [(0, leaf 11555), (1, leaf 11284), (2, leaf 11374), (3, leaf 11525), (7, leaf 11556), (15, leaf 11550)],
  branch [(0, leaf 11627), (1, leaf 11284), (2, leaf 11285), (3, leaf 11011), (7, leaf 11556), (15, leaf 11554)],
  branch [(0, leaf 11628), (1, leaf 11558), (2, leaf 11629), (3, leaf 11630), (5, leaf 11561), (7, leaf 11631), (13, leaf 11563), (15, leaf 11632), (31, leaf 11633), (34, leaf 11634), (35, leaf 11635), (39, leaf 11636), (63, leaf 11637), (98, leaf 11638), (99, leaf 11639), (103, leaf 11640), (127, leaf 11641), (226, branch [(0, leaf 14478), (2, leaf 14479)]), (227, branch [(0, leaf 14480), (2, leaf 14481)]), (230, branch [(0, leaf 14478), (2, leaf 14482)]), (231, branch [(0, leaf 14483), (2, leaf 14484)]), (242, branch [(0, leaf 14478), (2, leaf 14485)]), (243, branch [(0, leaf 14480), (2, leaf 14486)]), (246, branch [(0, leaf 14478), (2, leaf 14482)]), (247, branch [(0, leaf 14483), (2, leaf 14484)]), (250, leaf 11642), (251, leaf 11643), (255, leaf 11644)],
  branch [(0, leaf 11568), (1, leaf 11569), (2, leaf 11570), (3, leaf 11571), (5, leaf 11572), (6, leaf 11573), (7, leaf 11577), (11, leaf 11575), (13, leaf 11537), (14, leaf 11275), (15, leaf 11576), (31, leaf 11578), (39, leaf 11579), (63, leaf 11580), (103, leaf 11581), (127, leaf 11545), (231, leaf 11582), (255, leaf 11547)],
  branch [(0, leaf 11599), (1, leaf 11645), (2, leaf 11646), (3, leaf 11647), (5, leaf 11648), (6, leaf 11649), (7, leaf 11650), (11, leaf 11575), (13, leaf 11563), (14, leaf 11275), (15, leaf 11302), (23, leaf 11651), (31, leaf 11304), (55, leaf 11652), (63, leaf 11306), (119, leaf 11581), (127, leaf 11308), (247, leaf 11582), (255, leaf 11310)],
  branch [(0, leaf 11653), (1, leaf 11654), (2, leaf 11655), (3, leaf 11656), (5, leaf 11657), (7, leaf 11658), (13, leaf 11591), (15, leaf 11659), (31, leaf 11660), (34, leaf 11661), (35, leaf 11662), (39, leaf 11663), (63, leaf 11664), (98, leaf 11665), (99, leaf 11666), (103, leaf 11667), (127, leaf 11641), (226, branch [(0, leaf 14487), (2, leaf 14488)]), (227, branch [(0, leaf 14489), (2, leaf 14490)]), (230, branch [(0, leaf 14487), (2, leaf 14491)]), (231, branch [(0, leaf 14492), (2, leaf 14493)]), (242, branch [(0, leaf 14487), (2, leaf 14494)]), (243, branch [(0, leaf 14489), (2, leaf 14495)]), (246, branch [(0, leaf 14487), (2, leaf 14491)]), (247, branch [(0, leaf 14492), (2, leaf 14493)]), (250, leaf 11668), (251, leaf 11669), (255, leaf 11644)],
  branch [(0, leaf 11627), (1, leaf 11670), (2, leaf 11671), (3, leaf 11672), (5, leaf 11673), (6, leaf 11674), (7, leaf 11675), (11, leaf 11676), (13, leaf 11677), (14, leaf 7637), (15, leaf 11593), (23, leaf 11678), (31, leaf 11595), (55, leaf 11679), (63, leaf 11597), (119, leaf 11680), (127, leaf 11545), (247, leaf 11681), (255, leaf 11547)],
  branch [(0, leaf 11373), (1, leaf 11552), (2, leaf 11374), (3, leaf 11525), (7, leaf 11682), (15, leaf 11550)],
  branch [(0, leaf 11683), (1, leaf 11524), (2, leaf 11600), (3, leaf 11601), (7, leaf 11526), (15, leaf 11527), (31, leaf 11528)],
  branch [(0, leaf 11684), (1, leaf 11685), (2, leaf 11686), (3, leaf 11687), (5, leaf 11688), (6, leaf 11689), (7, leaf 11325), (11, leaf 11300), (13, leaf 11537), (14, leaf 11564), (15, leaf 11539), (23, leaf 11326), (31, leaf 11541), (55, leaf 11327), (63, leaf 11543), (119, leaf 11307), (127, leaf 11545), (247, leaf 11309), (255, leaf 11547)],
  branch [(0, leaf 11557), (1, leaf 11010), (2, leaf 11600), (3, leaf 11601), (7, leaf 11549), (15, leaf 11550)],
  branch [(0, leaf 11690), (1, leaf 11329), (2, leaf 11285), (3, leaf 11011), (7, leaf 11553), (15, leaf 11554)],
  branch [(0, leaf 11583), (1, leaf 11284), (2, leaf 11600), (3, leaf 11601), (7, leaf 11556), (15, leaf 11550)],
  branch [(0, leaf 11523), (1, leaf 11524), (2, leaf 11374), (3, leaf 11525), (7, leaf 11526), (15, leaf 11527), (31, leaf 11528)],
  branch [(0, leaf 11529), (1, leaf 11530), (2, leaf 11531), (3, leaf 11532), (5, leaf 11533), (6, leaf 11534), (7, leaf 11535), (11, leaf 11536), (13, leaf 11537), (14, leaf 11538), (15, leaf 11539), (23, leaf 11540), (31, leaf 11541), (55, leaf 11542), (63, leaf 11543), (119, leaf 11544), (127, leaf 11545), (247, leaf 11546), (255, leaf 11547)],
  branch [(0, leaf 11548), (1, leaf 11010), (2, leaf 11374), (3, leaf 11525), (7, leaf 11549), (15, leaf 11550)],
  branch [(0, leaf 11551), (1, leaf 11552), (2, leaf 11285), (3, leaf 11011), (7, leaf 11553), (15, leaf 11554)],
  branch [(0, leaf 11555), (1, leaf 11284), (2, leaf 11374), (3, leaf 11525), (7, leaf 11556), (15, leaf 11550)],
  branch [(0, leaf 11691), (1, leaf 11602), (2, leaf 11692), (3, leaf 11693), (5, leaf 11694), (7, leaf 11695), (15, leaf 11539), (31, leaf 11541), (34, leaf 11696), (35, leaf 11697), (37, leaf 11698), (39, leaf 11699), (63, leaf 11543), (98, leaf 11700), (99, leaf 11701), (101, leaf 11702), (103, leaf 11703), (226, branch [(0, leaf 14496), (2, leaf 14497)]), (227, branch [(0, leaf 14498), (2, leaf 14499)]), (229, leaf 11704), (230, branch [(0, leaf 14496), (2, leaf 14500)]), (231, branch [(0, leaf 14501), (1, leaf 14502), (2, leaf 14503)]), (242, branch [(0, leaf 14496), (2, leaf 14504)]), (243, branch [(0, leaf 14498), (2, leaf 14505)]), (246, branch [(0, leaf 14496), (2, leaf 14500)]), (247, branch [(0, leaf 14501), (1, leaf 14506), (2, leaf 14503)]), (250, leaf 11705), (251, leaf 11706), (255, leaf 11547)],
  branch [(0, leaf 11707), (1, leaf 11010), (2, leaf 11708), (3, leaf 11709), (34, leaf 11710), (35, leaf 11711), (98, leaf 11712), (99, leaf 11713), (103, leaf 11549), (111, leaf 11603), (127, leaf 11528)],
  branch [(0, leaf 11604), (1, leaf 11524), (2, leaf 11285), (3, leaf 11011), (7, leaf 11553), (15, leaf 11605), (31, leaf 11606), (63, leaf 11607), (127, leaf 11608), (255, leaf 11609)],
  branch [(0, leaf 11714), (1, leaf 11284), (2, leaf 11715), (3, leaf 11716), (34, leaf 11717), (35, leaf 11718), (98, leaf 11719), (99, leaf 11720), (103, leaf 11556), (111, leaf 11721), (127, leaf 11528)],
  branch [(0, leaf 11628), (1, leaf 11558), (2, leaf 11629), (3, leaf 11630), (5, leaf 11561), (7, leaf 11631), (13, leaf 11563), (15, leaf 11565), (31, leaf 11566), (34, leaf 11634), (35, leaf 11635), (39, leaf 11636), (63, leaf 11567), (98, leaf 11638), (99, leaf 11639), (103, leaf 11640), (127, leaf 11308), (226, branch [(0, leaf 14478), (2, leaf 14507)]), (227, branch [(0, leaf 14480), (2, leaf 14508)]), (230, branch [(0, leaf 14478), (2, leaf 12651)]), (231, branch [(0, leaf 14483), (2, leaf 14509)]), (242, branch [(0, leaf 14478), (2, leaf 14485)]), (243, branch [(0, leaf 14480), (2, leaf 14486)]), (246, branch [(0, leaf 14478), (2, leaf 12651)]), (247, branch [(0, leaf 14483), (2, leaf 14509)]), (250, leaf 11722), (251, leaf 11723), (255, leaf 11310)],
  branch [(0, leaf 11568), (1, leaf 11569), (2, leaf 11570), (3, leaf 11571), (5, leaf 11572), (6, leaf 11573), (7, leaf 11577), (11, leaf 11575), (13, leaf 11537), (14, leaf 11275), (15, leaf 11576), (31, leaf 11578), (39, leaf 11579), (63, leaf 11580), (103, leaf 11581), (127, leaf 11545), (231, leaf 11582), (255, leaf 11547)],
  branch [(0, leaf 11724), (1, leaf 11584), (2, leaf 11725), (3, leaf 11726), (5, leaf 11587), (7, leaf 11727), (13, leaf 11591), (15, leaf 11593), (31, leaf 11595), (34, leaf 11728), (35, leaf 11729), (39, leaf 11730), (63, leaf 11597), (98, leaf 11665), (99, leaf 11666), (103, leaf 11667), (127, leaf 11545), (226, branch [(0, leaf 14510), (2, leaf 14511)]), (227, branch [(0, leaf 14512), (2, leaf 14513)]), (230, branch [(0, leaf 14510), (2, leaf 14491)]), (231, branch [(0, leaf 14514), (2, leaf 14493)]), (242, branch [(0, leaf 14510), (2, leaf 14515)]), (243, branch [(0, leaf 14512), (2, leaf 14516)]), (246, branch [(0, leaf 14510), (2, leaf 14491)]), (247, branch [(0, leaf 14514), (2, leaf 14493)]), (250, leaf 11731), (251, leaf 11732), (255, leaf 11547)],
  branch [(0, leaf 11599), (1, leaf 11010), (2, leaf 11285), (3, leaf 11011), (7, leaf 11553), (15, leaf 11554)],
  branch [(0, leaf 11653), (1, leaf 11284), (2, leaf 11655), (3, leaf 11716), (34, leaf 11661), (35, leaf 11718), (98, leaf 11719), (99, leaf 11720), (103, leaf 11556), (111, leaf 11550)],
  branch [(0, leaf 11627), (1, leaf 11284), (2, leaf 11285), (3, leaf 11011), (7, leaf 11556), (15, leaf 11554)],
  branch [(0, leaf 11398), (1, leaf 11329), (3, leaf 11601), (7, leaf 11733), (15, leaf 11550), (128, leaf 11404)],
  branch [(0, leaf 11734), (1, leaf 11552), (3, leaf 11525), (7, leaf 11682), (15, leaf 11550), (128, leaf 11408)],
  branch [(0, leaf 11735), (2, leaf 11736), (34, leaf 11737), (98, leaf 11738), (99, leaf 11739), (103, leaf 11526), (111, leaf 11527), (127, leaf 11528), (128, leaf 11740)],
  branch [(0, leaf 11702), (2, leaf 11741), (34, leaf 11413), (98, leaf 11700), (99, leaf 11701), (103, leaf 11703), (128, leaf 11704), (130, leaf 11742), (162, leaf 11416), (226, branch [(0, leaf 14517), (1, leaf 14518), (2, leaf 14519)]), (227, branch [(0, leaf 14520), (1, leaf 14521), (2, leaf 14522)]), (230, branch [(0, leaf 14517), (1, leaf 14523), (2, leaf 14524)]), (231, branch [(0, leaf 14525), (1, leaf 14526), (2, leaf 14527)]), (234, leaf 11705), (235, leaf 11706), (239, leaf 11539), (242, branch [(0, leaf 14517), (1, leaf 14528), (2, leaf 14504)]), (243, branch [(0, leaf 14520), (1, leaf 14529), (2, leaf 14505)]), (246, branch [(0, leaf 14517), (1, leaf 14523), (2, leaf 14524)]), (247, branch [(0, leaf 14525), (1, leaf 14526), (2, leaf 14527)]), (255, leaf 11547)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 1920) (leaf 0))

private theorem checked1920_1924 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1924) :
    checkRoot i = true :=
  checkBlock_sound (start := 1920) (count := 4) (by decide +kernel) i hl hh
private theorem checked1924_1928 (i : Nat) (hl : 1924 ≤ i) (hh : i < 1928) :
    checkRoot i = true :=
  checkBlock_sound (start := 1924) (count := 4) (by decide +kernel) i hl hh
private theorem checked1920_1928 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1928) :
    checkRoot i = true :=
  replay_split checked1920_1924 checked1924_1928 i hl hh
private theorem checked1928_1932 (i : Nat) (hl : 1928 ≤ i) (hh : i < 1932) :
    checkRoot i = true :=
  checkBlock_sound (start := 1928) (count := 4) (by decide +kernel) i hl hh
private theorem checked1932_1936 (i : Nat) (hl : 1932 ≤ i) (hh : i < 1936) :
    checkRoot i = true :=
  checkBlock_sound (start := 1932) (count := 4) (by decide +kernel) i hl hh
private theorem checked1928_1936 (i : Nat) (hl : 1928 ≤ i) (hh : i < 1936) :
    checkRoot i = true :=
  replay_split checked1928_1932 checked1932_1936 i hl hh
private theorem checked1920_1936 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1936) :
    checkRoot i = true :=
  replay_split checked1920_1928 checked1928_1936 i hl hh
private theorem checked1936_1940 (i : Nat) (hl : 1936 ≤ i) (hh : i < 1940) :
    checkRoot i = true :=
  checkBlock_sound (start := 1936) (count := 4) (by decide +kernel) i hl hh
private theorem checked1940_1944 (i : Nat) (hl : 1940 ≤ i) (hh : i < 1944) :
    checkRoot i = true :=
  checkBlock_sound (start := 1940) (count := 4) (by decide +kernel) i hl hh
private theorem checked1936_1944 (i : Nat) (hl : 1936 ≤ i) (hh : i < 1944) :
    checkRoot i = true :=
  replay_split checked1936_1940 checked1940_1944 i hl hh
private theorem checked1944_1948 (i : Nat) (hl : 1944 ≤ i) (hh : i < 1948) :
    checkRoot i = true :=
  checkBlock_sound (start := 1944) (count := 4) (by decide +kernel) i hl hh
private theorem checked1948_1952 (i : Nat) (hl : 1948 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  checkBlock_sound (start := 1948) (count := 4) (by decide +kernel) i hl hh
private theorem checked1944_1952 (i : Nat) (hl : 1944 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  replay_split checked1944_1948 checked1948_1952 i hl hh
private theorem checked1936_1952 (i : Nat) (hl : 1936 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  replay_split checked1936_1944 checked1944_1952 i hl hh
private theorem checked1920_1952 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  replay_split checked1920_1936 checked1936_1952 i hl hh
private theorem checked1952_1956 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1956) :
    checkRoot i = true :=
  checkBlock_sound (start := 1952) (count := 4) (by decide +kernel) i hl hh
private theorem checked1956_1960 (i : Nat) (hl : 1956 ≤ i) (hh : i < 1960) :
    checkRoot i = true :=
  checkBlock_sound (start := 1956) (count := 4) (by decide +kernel) i hl hh
private theorem checked1952_1960 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1960) :
    checkRoot i = true :=
  replay_split checked1952_1956 checked1956_1960 i hl hh
private theorem checked1960_1964 (i : Nat) (hl : 1960 ≤ i) (hh : i < 1964) :
    checkRoot i = true :=
  checkBlock_sound (start := 1960) (count := 4) (by decide +kernel) i hl hh
private theorem checked1964_1968 (i : Nat) (hl : 1964 ≤ i) (hh : i < 1968) :
    checkRoot i = true :=
  checkBlock_sound (start := 1964) (count := 4) (by decide +kernel) i hl hh
private theorem checked1960_1968 (i : Nat) (hl : 1960 ≤ i) (hh : i < 1968) :
    checkRoot i = true :=
  replay_split checked1960_1964 checked1964_1968 i hl hh
private theorem checked1952_1968 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1968) :
    checkRoot i = true :=
  replay_split checked1952_1960 checked1960_1968 i hl hh
private theorem checked1968_1972 (i : Nat) (hl : 1968 ≤ i) (hh : i < 1972) :
    checkRoot i = true :=
  checkBlock_sound (start := 1968) (count := 4) (by decide +kernel) i hl hh
private theorem checked1972_1976 (i : Nat) (hl : 1972 ≤ i) (hh : i < 1976) :
    checkRoot i = true :=
  checkBlock_sound (start := 1972) (count := 4) (by decide +kernel) i hl hh
private theorem checked1968_1976 (i : Nat) (hl : 1968 ≤ i) (hh : i < 1976) :
    checkRoot i = true :=
  replay_split checked1968_1972 checked1972_1976 i hl hh
private theorem checked1976_1980 (i : Nat) (hl : 1976 ≤ i) (hh : i < 1980) :
    checkRoot i = true :=
  checkBlock_sound (start := 1976) (count := 4) (by decide +kernel) i hl hh
private theorem checked1980_1984 (i : Nat) (hl : 1980 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  checkBlock_sound (start := 1980) (count := 4) (by decide +kernel) i hl hh
private theorem checked1976_1984 (i : Nat) (hl : 1976 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1976_1980 checked1980_1984 i hl hh
private theorem checked1968_1984 (i : Nat) (hl : 1968 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1968_1976 checked1976_1984 i hl hh
private theorem checked1952_1984 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1952_1968 checked1968_1984 i hl hh
private theorem checked1920_1984 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1920_1952 checked1952_1984 i hl hh
private theorem checked1984_1988 (i : Nat) (hl : 1984 ≤ i) (hh : i < 1988) :
    checkRoot i = true :=
  checkBlock_sound (start := 1984) (count := 4) (by decide +kernel) i hl hh
private theorem checked1988_1992 (i : Nat) (hl : 1988 ≤ i) (hh : i < 1992) :
    checkRoot i = true :=
  checkBlock_sound (start := 1988) (count := 4) (by decide +kernel) i hl hh
private theorem checked1984_1992 (i : Nat) (hl : 1984 ≤ i) (hh : i < 1992) :
    checkRoot i = true :=
  replay_split checked1984_1988 checked1988_1992 i hl hh
private theorem checked1992_1996 (i : Nat) (hl : 1992 ≤ i) (hh : i < 1996) :
    checkRoot i = true :=
  checkBlock_sound (start := 1992) (count := 4) (by decide +kernel) i hl hh
private theorem checked1996_2000 (i : Nat) (hl : 1996 ≤ i) (hh : i < 2000) :
    checkRoot i = true :=
  checkBlock_sound (start := 1996) (count := 4) (by decide +kernel) i hl hh
private theorem checked1992_2000 (i : Nat) (hl : 1992 ≤ i) (hh : i < 2000) :
    checkRoot i = true :=
  replay_split checked1992_1996 checked1996_2000 i hl hh
private theorem checked1984_2000 (i : Nat) (hl : 1984 ≤ i) (hh : i < 2000) :
    checkRoot i = true :=
  replay_split checked1984_1992 checked1992_2000 i hl hh
private theorem checked2000_2004 (i : Nat) (hl : 2000 ≤ i) (hh : i < 2004) :
    checkRoot i = true :=
  checkBlock_sound (start := 2000) (count := 4) (by decide +kernel) i hl hh
private theorem checked2004_2008 (i : Nat) (hl : 2004 ≤ i) (hh : i < 2008) :
    checkRoot i = true :=
  checkBlock_sound (start := 2004) (count := 4) (by decide +kernel) i hl hh
private theorem checked2000_2008 (i : Nat) (hl : 2000 ≤ i) (hh : i < 2008) :
    checkRoot i = true :=
  replay_split checked2000_2004 checked2004_2008 i hl hh
private theorem checked2008_2012 (i : Nat) (hl : 2008 ≤ i) (hh : i < 2012) :
    checkRoot i = true :=
  checkBlock_sound (start := 2008) (count := 4) (by decide +kernel) i hl hh
private theorem checked2012_2016 (i : Nat) (hl : 2012 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  checkBlock_sound (start := 2012) (count := 4) (by decide +kernel) i hl hh
private theorem checked2008_2016 (i : Nat) (hl : 2008 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  replay_split checked2008_2012 checked2012_2016 i hl hh
private theorem checked2000_2016 (i : Nat) (hl : 2000 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  replay_split checked2000_2008 checked2008_2016 i hl hh
private theorem checked1984_2016 (i : Nat) (hl : 1984 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  replay_split checked1984_2000 checked2000_2016 i hl hh
private theorem checked2016_2020 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2020) :
    checkRoot i = true :=
  checkBlock_sound (start := 2016) (count := 4) (by decide +kernel) i hl hh
private theorem checked2020_2024 (i : Nat) (hl : 2020 ≤ i) (hh : i < 2024) :
    checkRoot i = true :=
  checkBlock_sound (start := 2020) (count := 4) (by decide +kernel) i hl hh
private theorem checked2016_2024 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2024) :
    checkRoot i = true :=
  replay_split checked2016_2020 checked2020_2024 i hl hh
private theorem checked2024_2028 (i : Nat) (hl : 2024 ≤ i) (hh : i < 2028) :
    checkRoot i = true :=
  checkBlock_sound (start := 2024) (count := 4) (by decide +kernel) i hl hh
private theorem checked2028_2032 (i : Nat) (hl : 2028 ≤ i) (hh : i < 2032) :
    checkRoot i = true :=
  checkBlock_sound (start := 2028) (count := 4) (by decide +kernel) i hl hh
private theorem checked2024_2032 (i : Nat) (hl : 2024 ≤ i) (hh : i < 2032) :
    checkRoot i = true :=
  replay_split checked2024_2028 checked2028_2032 i hl hh
private theorem checked2016_2032 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2032) :
    checkRoot i = true :=
  replay_split checked2016_2024 checked2024_2032 i hl hh
private theorem checked2032_2036 (i : Nat) (hl : 2032 ≤ i) (hh : i < 2036) :
    checkRoot i = true :=
  checkBlock_sound (start := 2032) (count := 4) (by decide +kernel) i hl hh
private theorem checked2036_2040 (i : Nat) (hl : 2036 ≤ i) (hh : i < 2040) :
    checkRoot i = true :=
  checkBlock_sound (start := 2036) (count := 4) (by decide +kernel) i hl hh
private theorem checked2032_2040 (i : Nat) (hl : 2032 ≤ i) (hh : i < 2040) :
    checkRoot i = true :=
  replay_split checked2032_2036 checked2036_2040 i hl hh
private theorem checked2040_2044 (i : Nat) (hl : 2040 ≤ i) (hh : i < 2044) :
    checkRoot i = true :=
  checkBlock_sound (start := 2040) (count := 4) (by decide +kernel) i hl hh
private theorem checked2044_2048 (i : Nat) (hl : 2044 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  checkBlock_sound (start := 2044) (count := 4) (by decide +kernel) i hl hh
private theorem checked2040_2048 (i : Nat) (hl : 2040 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked2040_2044 checked2044_2048 i hl hh
private theorem checked2032_2048 (i : Nat) (hl : 2032 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked2032_2040 checked2040_2048 i hl hh
private theorem checked2016_2048 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked2016_2032 checked2032_2048 i hl hh
private theorem checked1984_2048 (i : Nat) (hl : 1984 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked1984_2016 checked2016_2048 i hl hh
private theorem checked1920_2048 (i : Nat) (hl : 1920 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked1920_1984 checked1984_2048 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1920 ≤ i)
    (hh : i < 2048) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1920_2048 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1920
