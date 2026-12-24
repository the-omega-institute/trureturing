/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots4608
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 4608. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4608

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 20100), (1, leaf 20101), (3, leaf 18471), (16, leaf 20053), (128, leaf 20102)],
  branch [(0, leaf 19991), (1, leaf 18490), (2, leaf 18349), (3, leaf 18488)],
  branch [(0, leaf 20051), (1, leaf 20103), (3, leaf 18488), (16, leaf 20029), (128, leaf 20038)],
  branch [(0, leaf 20104), (1, leaf 18490), (3, leaf 18488), (64, leaf 20105), (128, leaf 20106)],
  branch [(0, leaf 20107), (1, leaf 18494), (3, leaf 18488)],
  branch [(0, leaf 18504), (128, branch [(0, leaf 16689), (1, leaf 16532)]), (129, leaf 18505), (130, leaf 18506), (132, leaf 18507), (136, leaf 18508), (144, branch [(0, leaf 16690), (1, leaf 16534)]), (160, branch [(0, leaf 16525), (1, leaf 16535)]), (176, branch [(0, leaf 16690), (1, leaf 16534)]), (192, branch [(0, leaf 16676), (1, leaf 16537)]), (208, branch [(0, leaf 16690), (1, leaf 16534)]), (224, branch [(0, leaf 16525), (1, leaf 16535)]), (240, branch [(0, leaf 16690), (1, leaf 16534)])],
  branch [(0, leaf 20036), (1, leaf 20037), (3, leaf 18397), (16, leaf 20029), (128, leaf 20038)],
  branch [(0, leaf 20108), (1, leaf 18515), (3, leaf 20109)],
  branch [(0, leaf 20110), (1, leaf 20111), (2, leaf 19203), (3, leaf 20112)],
  branch [(0, leaf 20113), (1, leaf 20114), (2, leaf 19206), (3, leaf 20115)],
  branch [(0, leaf 20116), (1, leaf 20117), (3, leaf 20112), (32, leaf 20118)],
  branch [(0, leaf 20119), (1, leaf 20120), (3, leaf 20115), (32, leaf 20118), (64, leaf 20121)],
  branch [(0, leaf 20122), (1, leaf 20123), (3, leaf 20115), (32, leaf 20124)],
  branch [(0, leaf 20125), (1, leaf 20126), (3, leaf 20112), (32, leaf 20127), (64, leaf 20128)],
  branch [(0, leaf 20129), (1, leaf 20123), (2, leaf 20130), (3, leaf 20115)],
  branch [(0, leaf 20131), (1, leaf 20132), (3, leaf 20133), (4, leaf 20134)],
  branch [(0, leaf 20135), (1, leaf 20136), (3, leaf 20112), (128, leaf 20137)],
  branch [(0, leaf 20138), (1, leaf 20114), (3, leaf 20115)],
  branch [(0, leaf 20139), (1, leaf 20117), (3, leaf 20112)],
  branch [(0, leaf 20140), (1, leaf 20123), (3, leaf 20115), (128, leaf 20141)],
  branch [(0, leaf 20142), (128, branch [(0, leaf 16691), (1, leaf 16692)]), (129, leaf 20143), (130, leaf 20144), (132, leaf 20145), (136, leaf 20146), (144, branch [(0, leaf 16693), (1, leaf 16694)]), (160, branch [(0, leaf 16695), (1, leaf 16696)]), (176, branch [(0, leaf 16693), (1, leaf 16694)]), (192, branch [(0, leaf 16697), (1, leaf 16698)]), (208, branch [(0, leaf 16693), (1, leaf 16694)]), (224, branch [(0, leaf 16695), (1, leaf 16696)]), (240, branch [(0, leaf 16693), (1, leaf 16694)])],
  branch [(0, leaf 20147), (1, leaf 20148), (2, leaf 20149), (3, leaf 19397)],
  branch [(0, leaf 20113), (1, leaf 20150), (2, leaf 19206), (3, leaf 19397)],
  branch [(0, leaf 20135), (1, leaf 20151), (3, leaf 19397), (128, leaf 20152)],
  branch [(0, leaf 20153), (1, leaf 20154), (3, leaf 20155)],
  branch [(0, leaf 20156), (1, leaf 20157), (2, leaf 18727), (3, leaf 20158)],
  branch [(0, leaf 18713), (1, leaf 20159), (2, leaf 20160), (3, leaf 20158)],
  branch [(0, leaf 20161), (1, leaf 20162), (2, leaf 18727), (3, leaf 20163)],
  branch [(0, leaf 20164), (1, leaf 20165), (2, leaf 20160), (3, leaf 20166), (7, leaf 20167), (15, leaf 20168)],
  branch [(0, leaf 20169), (1, leaf 20162), (2, leaf 20160), (3, leaf 20163)],
  branch [(0, leaf 20170), (1, leaf 20171), (2, leaf 20172), (3, leaf 20158)],
  branch [(0, leaf 20173), (1, leaf 20174), (2, leaf 20175), (3, leaf 20158)],
  branch [(0, leaf 20176), (1, leaf 20157), (3, leaf 20158), (128, leaf 20177)],
  branch [(0, leaf 20178), (1, leaf 20159), (3, leaf 20158), (128, leaf 20179)],
  branch [(0, leaf 20180), (1, leaf 20181), (3, leaf 20182), (7, leaf 20183), (15, leaf 20184)],
  branch [(0, leaf 20185), (1, leaf 20186), (2, leaf 20187), (3, leaf 20188), (7, leaf 20189), (15, leaf 20184)],
  branch [(0, leaf 20190), (1, leaf 20191), (3, leaf 20192), (7, leaf 20193), (15, leaf 20194), (31, leaf 20195), (60, leaf 20196), (61, leaf 20197), (63, leaf 20198), (127, leaf 20199), (255, leaf 20200)],
  branch [(0, leaf 20201), (1, leaf 20202), (3, leaf 20203), (7, leaf 20204), (15, leaf 20184), (16, leaf 20205)],
  branch [(0, leaf 20206), (1, leaf 20207), (2, leaf 20208), (3, leaf 20209), (7, leaf 20210), (15, leaf 20184)],
  branch [(0, leaf 20211), (1, leaf 20186), (3, leaf 20188), (7, leaf 20189), (15, leaf 20184), (128, leaf 20212)],
  branch [(0, leaf 20213), (1, leaf 20214), (3, leaf 20215), (7, leaf 20216), (15, leaf 20217), (16, leaf 20218)],
  branch [(0, leaf 20219), (1, leaf 20220), (2, leaf 20221), (3, leaf 20222)],
  branch [(0, leaf 20223), (1, leaf 20224), (3, leaf 20222), (128, leaf 20225)],
  branch [(0, leaf 20226), (1, leaf 20227), (3, leaf 20228), (16, leaf 20229)],
  branch [(0, leaf 20230), (1, leaf 20231), (2, leaf 20232), (3, leaf 20228)],
  branch [(0, leaf 18854), (1, leaf 20231), (2, leaf 20232), (3, leaf 20228)],
  branch [(0, leaf 20233), (1, leaf 20234), (3, leaf 20228), (16, leaf 20235)],
  branch [(0, leaf 20236), (1, leaf 20237), (3, leaf 20238), (7, leaf 20239), (15, leaf 20240), (16, leaf 20241)],
  branch [(0, leaf 20242), (1, leaf 20243), (3, leaf 20244), (16, leaf 20241)],
  branch [(0, leaf 20245), (1, leaf 20246), (2, leaf 20221), (3, leaf 20228)],
  branch [(0, leaf 20247), (1, leaf 20234), (2, leaf 20248), (3, leaf 20228)],
  branch [(0, leaf 20249), (2, leaf 20250), (3, leaf 20251), (7, leaf 20252), (15, leaf 20240), (16, leaf 20253)],
  branch [(0, leaf 20254), (1, leaf 20234), (3, leaf 20228), (16, leaf 20255)],
  branch [(0, leaf 20256), (1, leaf 20231), (3, leaf 20228), (128, leaf 20257)],
  branch [(0, leaf 20258), (2, leaf 20250), (3, leaf 20228), (16, leaf 20253), (128, leaf 20259)],
  branch [(0, leaf 20230), (1, leaf 20260), (2, leaf 17986), (3, leaf 20261)],
  branch [(0, leaf 20262), (1, leaf 20260), (3, leaf 20261), (64, leaf 18000), (128, leaf 20263)],
  branch [(0, leaf 20264), (1, leaf 18367), (2, leaf 20265), (3, leaf 19204)],
  branch [(0, leaf 20266), (1, leaf 19205), (2, leaf 20267), (3, leaf 19207)],
  branch [(0, leaf 20268), (1, leaf 19197), (3, leaf 19199), (4, leaf 20269)],
  branch [(0, leaf 19214), (1, leaf 19215), (2, leaf 20267), (3, leaf 19216)],
  branch [(0, leaf 19196), (1, leaf 19197), (2, leaf 20270), (3, leaf 19199)],
  branch [(0, leaf 20271), (1, leaf 20272), (2, leaf 20267), (3, leaf 19207)],
  branch [(0, leaf 20273), (1, leaf 19210), (3, leaf 19207), (4, leaf 19221)],
  branch [(0, leaf 20274), (1, leaf 19200), (3, leaf 19202), (4, leaf 20275)],
  branch [(0, leaf 20276), (1, leaf 19197), (2, leaf 20277), (3, leaf 19199)],
  branch [(0, leaf 20278), (1, leaf 19200), (3, leaf 19229), (4, leaf 19230)],
  branch [(0, leaf 20279), (1, leaf 18367), (3, leaf 19204), (128, leaf 20280)],
  branch [(0, leaf 20281), (1, leaf 19205), (3, leaf 19207), (128, leaf 20282)],
  branch [(0, leaf 20283), (1, leaf 19210), (3, leaf 19207), (128, leaf 20284)],
  branch [(0, leaf 20285), (2, leaf 20277), (3, leaf 19199), (128, leaf 20286)],
  branch [(0, leaf 20287), (128, branch [(0, leaf 16699), (1, leaf 16619)]), (129, leaf 19246), (130, leaf 20288), (132, leaf 20289), (136, leaf 20290), (144, branch [(0, leaf 16620), (1, leaf 16621)]), (160, branch [(0, leaf 16622), (1, leaf 16623)]), (176, branch [(0, leaf 16620), (1, leaf 16621)]), (192, branch [(0, leaf 16700), (1, leaf 16625)]), (208, branch [(0, leaf 16620), (1, leaf 16621)]), (224, branch [(0, leaf 16622), (1, leaf 16623)]), (240, branch [(0, leaf 16620), (1, leaf 16621)])],
  branch [(0, leaf 20291), (1, leaf 20292), (3, leaf 19081), (16, leaf 20293)],
  branch [(0, leaf 20266), (1, leaf 20294), (2, leaf 19059), (3, leaf 19075)],
  branch [(0, leaf 20295), (1, leaf 20296), (3, leaf 19075), (32, leaf 20297), (64, leaf 20298)],
  branch [(0, leaf 20299), (1, leaf 20300), (3, leaf 19075), (4, leaf 20301)],
  branch [(0, leaf 19109), (1, leaf 20302), (3, leaf 19090), (4, leaf 19110)],
  branch [(0, leaf 20303), (1, leaf 20304), (3, leaf 19071), (32, leaf 20305), (64, leaf 20306)],
  branch [(0, leaf 20307), (1, leaf 20302), (3, leaf 17679)],
  branch [(0, leaf 20308), (1, leaf 20294), (3, leaf 19075), (128, leaf 20309)],
  branch [(0, leaf 20310), (2, leaf 20311), (3, leaf 19071)],
  branch [(0, leaf 20312), (1, leaf 20313), (3, leaf 19282), (16, leaf 20314)],
  branch [(0, leaf 20315), (1, leaf 20316), (3, leaf 19285), (16, leaf 20317)],
  branch [(0, leaf 20318), (1, leaf 20319), (2, leaf 19142), (3, leaf 19282)],
  branch [(0, leaf 20320), (1, leaf 20321), (3, leaf 19282), (4, leaf 20322)],
  branch [(0, leaf 20323), (1, leaf 20316), (3, leaf 19290)],
  branch [(0, leaf 20324), (1, leaf 19294), (3, leaf 19282), (128, leaf 20325)],
  branch [(0, leaf 20326), (1, leaf 20321), (3, leaf 19282)],
  branch [(0, leaf 20327), (128, branch [(0, leaf 16701), (1, leaf 16627)]), (129, leaf 19311), (130, leaf 20328), (132, leaf 19312), (136, leaf 19313), (144, branch [(0, leaf 16620), (1, leaf 16628)]), (160, branch [(0, leaf 16622), (1, leaf 16629)]), (176, branch [(0, leaf 16620), (1, leaf 16628)]), (192, branch [(0, leaf 16639), (1, leaf 16630)]), (208, branch [(0, leaf 16620), (1, leaf 16628)]), (224, branch [(0, leaf 16622), (1, leaf 16629)]), (240, branch [(0, leaf 16620), (1, leaf 16628)])],
  branch [(0, leaf 20266), (1, leaf 18490), (2, leaf 20267), (3, leaf 19397)],
  branch [(0, leaf 20329), (1, leaf 18490), (3, leaf 19397), (64, leaf 20330), (128, leaf 20331)],
  branch [(0, leaf 20310), (2, leaf 20311), (3, leaf 20332)],
  branch [(0, leaf 20333), (4, leaf 20334), (5, leaf 20335), (7, leaf 19282), (8, leaf 20336)],
  branch [(0, leaf 20337), (1, leaf 20338), (3, leaf 20339)],
  branch [(0, leaf 20340), (1, leaf 20341), (2, leaf 20342), (3, leaf 20343), (7, leaf 20344), (15, leaf 20345), (31, leaf 20346)],
  branch [(0, leaf 20347), (1, leaf 20348), (2, leaf 20349), (3, leaf 20350), (5, leaf 20351), (6, leaf 20352), (7, leaf 20353), (15, leaf 20354), (27, leaf 20355), (29, leaf 20356), (30, leaf 20357), (31, leaf 20358), (63, leaf 20359), (127, leaf 20360), (255, leaf 20361)],
  branch [(0, leaf 20362), (1, leaf 20363), (2, leaf 20364), (3, leaf 20365), (7, leaf 20366), (15, leaf 20367)],
  branch [(0, leaf 20368), (1, leaf 20369), (2, leaf 20370), (3, leaf 20371), (5, leaf 20372), (6, leaf 20373), (7, leaf 20374), (15, leaf 20375), (19, leaf 20376), (21, leaf 20377), (22, leaf 20378), (23, leaf 20379), (31, leaf 20380), (51, leaf 20381), (53, leaf 20382), (54, leaf 20383), (55, leaf 20384), (63, leaf 20385), (127, leaf 20360), (255, leaf 20361)],
  branch [(0, leaf 20386), (1, leaf 20387), (2, leaf 20388), (3, leaf 20365), (7, leaf 20389), (15, leaf 20367)],
  branch [(0, leaf 20390), (1, leaf 20391), (2, leaf 20392), (3, leaf 20371), (5, leaf 20393), (6, leaf 20394), (7, leaf 20395), (15, leaf 20354), (27, leaf 20355), (29, leaf 20356), (30, leaf 20357), (31, leaf 20358), (63, leaf 20359), (127, leaf 20360), (255, leaf 20361)],
  branch [(0, leaf 20368), (1, leaf 20363), (2, leaf 20364), (3, leaf 20396), (7, leaf 20366), (15, leaf 20367)],
  branch [(0, leaf 20397), (1, leaf 20398), (3, leaf 20396), (7, leaf 20399), (15, leaf 20367), (128, leaf 20400)],
  branch [(0, leaf 20401), (1, leaf 20402), (3, leaf 20381), (7, leaf 20403), (23, leaf 20404), (55, leaf 20405), (119, leaf 20406), (247, branch [(0, leaf 16702), (1, leaf 16703), (3, leaf 16704)]), (255, leaf 20361)],
  branch [(0, leaf 20406), (128, branch [(0, leaf 16705), (1, leaf 16706), (3, leaf 16707), (7, leaf 16708), (15, leaf 16709)]), (129, branch [(0, leaf 16710), (1, leaf 16711), (3, leaf 16712), (7, leaf 16713), (15, leaf 16714)]), (130, branch [(0, leaf 16715), (1, leaf 16716), (3, leaf 16717), (7, leaf 16718), (15, leaf 16719)]), (131, branch [(0, leaf 16720), (1, leaf 16711), (3, leaf 16721), (7, leaf 16722), (15, leaf 16714)]), (132, branch [(0, leaf 16723), (1, leaf 16724), (3, leaf 16725), (7, leaf 16726), (15, leaf 16727)]), (133, branch [(0, leaf 16710), (1, leaf 16728), (3, leaf 16712), (7, leaf 16713), (15, leaf 16714)]), (134, branch [(0, leaf 16729), (1, leaf 16716), (3, leaf 16717), (7, leaf 16718), (15, leaf 16719)]), (135, branch [(0, leaf 16730), (1, leaf 16728), (3, leaf 16721), (7, leaf 16731), (15, leaf 16714)]), (136, leaf 20407), (144, branch [(0, leaf 16732), (1, leaf 16733)]), (145, leaf 20408), (146, leaf 20409), (148, leaf 20410), (160, branch [(0, leaf 16734), (1, leaf 16735)]), (161, leaf 20411), (162, leaf 20412), (164, leaf 20413), (176, branch [(0, leaf 16732), (1, leaf 16736)]), (192, branch [(0, leaf 16737), (1, leaf 16738)]), (193, leaf 20414), (194, leaf 20415), (196, leaf 20416), (208, branch [(0, leaf 16732), (1, leaf 16739)]), (224, branch [(0, leaf 16734), (1, leaf 16740)]), (240, branch [(0, leaf 16732), (1, leaf 16736)])],
  branch [(0, leaf 20417), (1, leaf 20418), (2, leaf 20419), (3, leaf 20420), (7, leaf 20421), (15, leaf 20422), (31, leaf 20423)],
  branch [(0, leaf 20424), (1, leaf 20425), (2, leaf 20426), (3, leaf 20427), (7, leaf 20428), (15, leaf 20429)],
  branch [(0, leaf 20430), (1, leaf 20431), (2, leaf 20432), (3, leaf 20433)],
  branch [(0, leaf 20434), (1, leaf 20431), (2, leaf 20432), (3, leaf 20435), (7, leaf 20436), (15, leaf 20429)],
  branch [(0, leaf 20437), (1, leaf 20438), (2, leaf 20439), (3, leaf 20440), (7, leaf 20441), (15, leaf 20442)],
  branch [(0, leaf 20443), (1, leaf 20444), (2, leaf 20439), (3, leaf 20445)],
  branch [(0, leaf 20446), (1, leaf 20447), (2, leaf 20448), (3, leaf 20449)],
  branch [(0, leaf 20450), (1, leaf 20451), (2, leaf 20432), (3, leaf 20452), (7, leaf 20453), (15, leaf 20454)],
  branch [(0, leaf 20430), (1, leaf 20431), (2, leaf 20432), (3, leaf 20435), (7, leaf 20436), (15, leaf 20429)],
  branch [(0, leaf 20437), (1, leaf 20438), (2, leaf 20439), (3, leaf 20440), (7, leaf 20441), (15, leaf 20442)],
  branch [(0, leaf 20443), (1, leaf 20455), (2, leaf 20439), (3, leaf 20456), (7, leaf 20457), (15, leaf 20454)],
  branch [(0, leaf 20446), (1, leaf 20447), (2, leaf 20448), (3, leaf 20449)],
  branch [(0, leaf 20443), (1, leaf 20444), (2, leaf 20439), (3, leaf 20458), (7, leaf 20459), (15, leaf 20460)],
  branch [(0, leaf 20446), (1, leaf 20447), (2, leaf 20448), (3, leaf 20461), (7, leaf 20462), (15, leaf 20463)],
  branch [(0, leaf 20446), (1, leaf 20464), (2, leaf 20465), (3, leaf 20466), (7, leaf 20467), (15, leaf 20468)],
  branch [(0, leaf 20469), (1, leaf 20470), (2, leaf 20471), (3, leaf 20433)],
  branch [(0, leaf 20472), (1, leaf 20425), (2, leaf 20426), (3, leaf 20427), (7, leaf 20428), (15, leaf 20429)],
  branch [(0, leaf 20434), (1, leaf 20431), (2, leaf 20432), (3, leaf 20433)],
  branch [(0, leaf 20473), (1, leaf 20438), (3, leaf 20449), (16, leaf 20474)],
  branch [(0, leaf 20417), (1, leaf 20475), (2, leaf 20419), (3, leaf 20476), (7, leaf 20477), (15, leaf 20454)],
  branch [(0, leaf 20424), (1, leaf 20425), (2, leaf 20426), (3, leaf 20427), (7, leaf 20428), (15, leaf 20429)],
  branch [(0, leaf 20430), (1, leaf 20431), (2, leaf 20432), (3, leaf 20433)],
  branch [(0, leaf 20478), (1, leaf 20438), (2, leaf 20439), (3, leaf 20449)],
  branch [(0, leaf 20479), (1, leaf 20431), (3, leaf 20435), (7, leaf 20436), (15, leaf 20429), (16, leaf 20480)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 4608) (leaf 0))

private theorem checked4608_4612 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4612) :
    checkRoot i = true :=
  checkBlock_sound (start := 4608) (count := 4) (by decide +kernel) i hl hh
private theorem checked4612_4616 (i : Nat) (hl : 4612 ≤ i) (hh : i < 4616) :
    checkRoot i = true :=
  checkBlock_sound (start := 4612) (count := 4) (by decide +kernel) i hl hh
private theorem checked4608_4616 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4616) :
    checkRoot i = true :=
  replay_split checked4608_4612 checked4612_4616 i hl hh
private theorem checked4616_4620 (i : Nat) (hl : 4616 ≤ i) (hh : i < 4620) :
    checkRoot i = true :=
  checkBlock_sound (start := 4616) (count := 4) (by decide +kernel) i hl hh
private theorem checked4620_4624 (i : Nat) (hl : 4620 ≤ i) (hh : i < 4624) :
    checkRoot i = true :=
  checkBlock_sound (start := 4620) (count := 4) (by decide +kernel) i hl hh
private theorem checked4616_4624 (i : Nat) (hl : 4616 ≤ i) (hh : i < 4624) :
    checkRoot i = true :=
  replay_split checked4616_4620 checked4620_4624 i hl hh
private theorem checked4608_4624 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4624) :
    checkRoot i = true :=
  replay_split checked4608_4616 checked4616_4624 i hl hh
private theorem checked4624_4628 (i : Nat) (hl : 4624 ≤ i) (hh : i < 4628) :
    checkRoot i = true :=
  checkBlock_sound (start := 4624) (count := 4) (by decide +kernel) i hl hh
private theorem checked4628_4632 (i : Nat) (hl : 4628 ≤ i) (hh : i < 4632) :
    checkRoot i = true :=
  checkBlock_sound (start := 4628) (count := 4) (by decide +kernel) i hl hh
private theorem checked4624_4632 (i : Nat) (hl : 4624 ≤ i) (hh : i < 4632) :
    checkRoot i = true :=
  replay_split checked4624_4628 checked4628_4632 i hl hh
private theorem checked4632_4636 (i : Nat) (hl : 4632 ≤ i) (hh : i < 4636) :
    checkRoot i = true :=
  checkBlock_sound (start := 4632) (count := 4) (by decide +kernel) i hl hh
private theorem checked4636_4640 (i : Nat) (hl : 4636 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  checkBlock_sound (start := 4636) (count := 4) (by decide +kernel) i hl hh
private theorem checked4632_4640 (i : Nat) (hl : 4632 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  replay_split checked4632_4636 checked4636_4640 i hl hh
private theorem checked4624_4640 (i : Nat) (hl : 4624 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  replay_split checked4624_4632 checked4632_4640 i hl hh
private theorem checked4608_4640 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  replay_split checked4608_4624 checked4624_4640 i hl hh
private theorem checked4640_4644 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4644) :
    checkRoot i = true :=
  checkBlock_sound (start := 4640) (count := 4) (by decide +kernel) i hl hh
private theorem checked4644_4648 (i : Nat) (hl : 4644 ≤ i) (hh : i < 4648) :
    checkRoot i = true :=
  checkBlock_sound (start := 4644) (count := 4) (by decide +kernel) i hl hh
private theorem checked4640_4648 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4648) :
    checkRoot i = true :=
  replay_split checked4640_4644 checked4644_4648 i hl hh
private theorem checked4648_4652 (i : Nat) (hl : 4648 ≤ i) (hh : i < 4652) :
    checkRoot i = true :=
  checkBlock_sound (start := 4648) (count := 4) (by decide +kernel) i hl hh
private theorem checked4652_4656 (i : Nat) (hl : 4652 ≤ i) (hh : i < 4656) :
    checkRoot i = true :=
  checkBlock_sound (start := 4652) (count := 4) (by decide +kernel) i hl hh
private theorem checked4648_4656 (i : Nat) (hl : 4648 ≤ i) (hh : i < 4656) :
    checkRoot i = true :=
  replay_split checked4648_4652 checked4652_4656 i hl hh
private theorem checked4640_4656 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4656) :
    checkRoot i = true :=
  replay_split checked4640_4648 checked4648_4656 i hl hh
private theorem checked4656_4660 (i : Nat) (hl : 4656 ≤ i) (hh : i < 4660) :
    checkRoot i = true :=
  checkBlock_sound (start := 4656) (count := 4) (by decide +kernel) i hl hh
private theorem checked4660_4664 (i : Nat) (hl : 4660 ≤ i) (hh : i < 4664) :
    checkRoot i = true :=
  checkBlock_sound (start := 4660) (count := 4) (by decide +kernel) i hl hh
private theorem checked4656_4664 (i : Nat) (hl : 4656 ≤ i) (hh : i < 4664) :
    checkRoot i = true :=
  replay_split checked4656_4660 checked4660_4664 i hl hh
private theorem checked4664_4668 (i : Nat) (hl : 4664 ≤ i) (hh : i < 4668) :
    checkRoot i = true :=
  checkBlock_sound (start := 4664) (count := 4) (by decide +kernel) i hl hh
private theorem checked4668_4672 (i : Nat) (hl : 4668 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  checkBlock_sound (start := 4668) (count := 4) (by decide +kernel) i hl hh
private theorem checked4664_4672 (i : Nat) (hl : 4664 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4664_4668 checked4668_4672 i hl hh
private theorem checked4656_4672 (i : Nat) (hl : 4656 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4656_4664 checked4664_4672 i hl hh
private theorem checked4640_4672 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4640_4656 checked4656_4672 i hl hh
private theorem checked4608_4672 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4608_4640 checked4640_4672 i hl hh
private theorem checked4672_4676 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4676) :
    checkRoot i = true :=
  checkBlock_sound (start := 4672) (count := 4) (by decide +kernel) i hl hh
private theorem checked4676_4680 (i : Nat) (hl : 4676 ≤ i) (hh : i < 4680) :
    checkRoot i = true :=
  checkBlock_sound (start := 4676) (count := 4) (by decide +kernel) i hl hh
private theorem checked4672_4680 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4680) :
    checkRoot i = true :=
  replay_split checked4672_4676 checked4676_4680 i hl hh
private theorem checked4680_4684 (i : Nat) (hl : 4680 ≤ i) (hh : i < 4684) :
    checkRoot i = true :=
  checkBlock_sound (start := 4680) (count := 4) (by decide +kernel) i hl hh
private theorem checked4684_4688 (i : Nat) (hl : 4684 ≤ i) (hh : i < 4688) :
    checkRoot i = true :=
  checkBlock_sound (start := 4684) (count := 4) (by decide +kernel) i hl hh
private theorem checked4680_4688 (i : Nat) (hl : 4680 ≤ i) (hh : i < 4688) :
    checkRoot i = true :=
  replay_split checked4680_4684 checked4684_4688 i hl hh
private theorem checked4672_4688 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4688) :
    checkRoot i = true :=
  replay_split checked4672_4680 checked4680_4688 i hl hh
private theorem checked4688_4692 (i : Nat) (hl : 4688 ≤ i) (hh : i < 4692) :
    checkRoot i = true :=
  checkBlock_sound (start := 4688) (count := 4) (by decide +kernel) i hl hh
private theorem checked4692_4696 (i : Nat) (hl : 4692 ≤ i) (hh : i < 4696) :
    checkRoot i = true :=
  checkBlock_sound (start := 4692) (count := 4) (by decide +kernel) i hl hh
private theorem checked4688_4696 (i : Nat) (hl : 4688 ≤ i) (hh : i < 4696) :
    checkRoot i = true :=
  replay_split checked4688_4692 checked4692_4696 i hl hh
private theorem checked4696_4700 (i : Nat) (hl : 4696 ≤ i) (hh : i < 4700) :
    checkRoot i = true :=
  checkBlock_sound (start := 4696) (count := 4) (by decide +kernel) i hl hh
private theorem checked4700_4704 (i : Nat) (hl : 4700 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  checkBlock_sound (start := 4700) (count := 4) (by decide +kernel) i hl hh
private theorem checked4696_4704 (i : Nat) (hl : 4696 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  replay_split checked4696_4700 checked4700_4704 i hl hh
private theorem checked4688_4704 (i : Nat) (hl : 4688 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  replay_split checked4688_4696 checked4696_4704 i hl hh
private theorem checked4672_4704 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  replay_split checked4672_4688 checked4688_4704 i hl hh
private theorem checked4704_4708 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4708) :
    checkRoot i = true :=
  checkBlock_sound (start := 4704) (count := 4) (by decide +kernel) i hl hh
private theorem checked4708_4712 (i : Nat) (hl : 4708 ≤ i) (hh : i < 4712) :
    checkRoot i = true :=
  checkBlock_sound (start := 4708) (count := 4) (by decide +kernel) i hl hh
private theorem checked4704_4712 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4712) :
    checkRoot i = true :=
  replay_split checked4704_4708 checked4708_4712 i hl hh
private theorem checked4712_4716 (i : Nat) (hl : 4712 ≤ i) (hh : i < 4716) :
    checkRoot i = true :=
  checkBlock_sound (start := 4712) (count := 4) (by decide +kernel) i hl hh
private theorem checked4716_4720 (i : Nat) (hl : 4716 ≤ i) (hh : i < 4720) :
    checkRoot i = true :=
  checkBlock_sound (start := 4716) (count := 4) (by decide +kernel) i hl hh
private theorem checked4712_4720 (i : Nat) (hl : 4712 ≤ i) (hh : i < 4720) :
    checkRoot i = true :=
  replay_split checked4712_4716 checked4716_4720 i hl hh
private theorem checked4704_4720 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4720) :
    checkRoot i = true :=
  replay_split checked4704_4712 checked4712_4720 i hl hh
private theorem checked4720_4724 (i : Nat) (hl : 4720 ≤ i) (hh : i < 4724) :
    checkRoot i = true :=
  checkBlock_sound (start := 4720) (count := 4) (by decide +kernel) i hl hh
private theorem checked4724_4728 (i : Nat) (hl : 4724 ≤ i) (hh : i < 4728) :
    checkRoot i = true :=
  checkBlock_sound (start := 4724) (count := 4) (by decide +kernel) i hl hh
private theorem checked4720_4728 (i : Nat) (hl : 4720 ≤ i) (hh : i < 4728) :
    checkRoot i = true :=
  replay_split checked4720_4724 checked4724_4728 i hl hh
private theorem checked4728_4732 (i : Nat) (hl : 4728 ≤ i) (hh : i < 4732) :
    checkRoot i = true :=
  checkBlock_sound (start := 4728) (count := 4) (by decide +kernel) i hl hh
private theorem checked4732_4736 (i : Nat) (hl : 4732 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  checkBlock_sound (start := 4732) (count := 4) (by decide +kernel) i hl hh
private theorem checked4728_4736 (i : Nat) (hl : 4728 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4728_4732 checked4732_4736 i hl hh
private theorem checked4720_4736 (i : Nat) (hl : 4720 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4720_4728 checked4728_4736 i hl hh
private theorem checked4704_4736 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4704_4720 checked4720_4736 i hl hh
private theorem checked4672_4736 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4672_4704 checked4704_4736 i hl hh
private theorem checked4608_4736 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4608_4672 checked4672_4736 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4608 ≤ i)
    (hh : i < 4736) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4608_4736 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4608
