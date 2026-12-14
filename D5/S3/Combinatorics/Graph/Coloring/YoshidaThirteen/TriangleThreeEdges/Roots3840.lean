/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots3840
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 3840. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3840

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 18261), (1, leaf 18262), (3, leaf 18198), (128, leaf 18263)],
  branch [(0, leaf 18264), (1, leaf 18237), (3, leaf 18198), (128, leaf 18265)],
  branch [(0, leaf 18266), (1, leaf 18239), (3, leaf 18240), (7, leaf 18241), (15, leaf 18191), (128, leaf 18267)],
  branch [(0, leaf 18268), (1, leaf 18243), (3, leaf 18244), (7, leaf 18245), (15, leaf 18246), (128, leaf 18269)],
  branch [(0, leaf 18270), (1, leaf 18196), (3, leaf 18198), (128, leaf 18271)],
  branch [(0, leaf 18272), (1, leaf 18208), (3, leaf 18209), (7, leaf 18210), (15, leaf 18211), (128, leaf 18273)],
  branch [(0, leaf 18274), (2, leaf 18275), (3, leaf 18198), (128, leaf 18276)],
  branch [(0, leaf 18277), (128, branch [(0, leaf 16507), (1, leaf 16508), (3, leaf 16509)]), (129, leaf 18278), (130, leaf 18279), (132, leaf 18280), (136, leaf 18281), (144, branch [(0, leaf 16510), (1, leaf 16508), (3, leaf 16509)]), (160, branch [(0, leaf 16511), (1, leaf 16508), (3, leaf 16509)]), (176, branch [(0, leaf 16510), (1, leaf 16508), (3, leaf 16509)]), (192, branch [(0, leaf 16512), (1, leaf 16508), (3, leaf 16509)]), (208, branch [(0, leaf 16510), (1, leaf 16508), (3, leaf 16509)]), (224, branch [(0, leaf 16511), (1, leaf 16508), (3, leaf 16509)]), (240, branch [(0, leaf 16510), (1, leaf 16508), (3, leaf 16509)])],
  branch [(0, leaf 18282), (1, leaf 18283), (2, leaf 18284), (3, leaf 18285), (7, leaf 18286), (15, leaf 18287), (31, leaf 18288)],
  branch [(0, leaf 18289), (1, leaf 18290), (2, leaf 18291), (3, leaf 18292)],
  branch [(0, leaf 18293), (1, leaf 18294), (2, leaf 18295), (3, leaf 18296), (7, leaf 18297), (15, leaf 18298), (31, leaf 18288)],
  branch [(0, leaf 18299), (1, leaf 18300), (2, leaf 18301), (3, leaf 18302)],
  branch [(0, leaf 18289), (1, leaf 18303), (2, leaf 18304), (3, leaf 18305)],
  branch [(0, leaf 18306), (1, leaf 18307), (2, leaf 18301), (3, leaf 18308)],
  branch [(0, leaf 18289), (1, leaf 18309), (2, leaf 18304), (3, leaf 18308)],
  branch [(0, leaf 18282), (1, leaf 18310), (2, leaf 18284), (3, leaf 18302)],
  branch [(0, leaf 18311), (1, leaf 18309), (2, leaf 18304), (3, leaf 18308)],
  branch [(0, leaf 18289), (1, leaf 18290), (2, leaf 18291), (3, leaf 18292)],
  branch [(0, leaf 18312), (1, leaf 18313), (3, leaf 18314), (4, leaf 18315)],
  branch [(0, leaf 18282), (1, leaf 18283), (2, leaf 18284), (3, leaf 18285), (7, leaf 18286), (15, leaf 18287), (31, leaf 18288)],
  branch [(0, leaf 18311), (1, leaf 18309), (2, leaf 18304), (3, leaf 18308)],
  branch [(0, leaf 18316), (1, leaf 18317), (2, leaf 18318), (3, leaf 18302)],
  branch [(0, leaf 18319), (1, leaf 18320), (2, leaf 18295), (3, leaf 18308)],
  branch [(0, leaf 18321), (1, leaf 18300), (2, leaf 18301), (3, leaf 18302)],
  branch [(0, leaf 18289), (1, leaf 18309), (2, leaf 18304), (3, leaf 18308)],
  branch [(0, leaf 18293), (1, leaf 18322), (2, leaf 18295), (3, leaf 18323)],
  branch [(0, leaf 18299), (1, leaf 18300), (2, leaf 18301), (3, leaf 18302)],
  branch [(0, leaf 18324), (1, leaf 18325), (3, leaf 18323), (4, leaf 18326)],
  branch [(0, leaf 18306), (1, leaf 18307), (2, leaf 18301), (3, leaf 18308)],
  branch [(0, leaf 18327), (1, leaf 18309), (3, leaf 18308), (4, leaf 18326)],
  branch [(0, leaf 18282), (1, leaf 18310), (2, leaf 18284), (3, leaf 18302)],
  branch [(0, leaf 18311), (1, leaf 18309), (2, leaf 18304), (3, leaf 18308)],
  branch [(0, leaf 18312), (1, leaf 18290), (3, leaf 18292), (4, leaf 18328)],
  branch [(0, leaf 18329), (1, leaf 18330), (3, leaf 18302), (128, leaf 18331)],
  branch [(0, leaf 18332), (1, leaf 18317), (3, leaf 18302), (128, leaf 18333)],
  branch [(0, leaf 18334), (1, leaf 18320), (3, leaf 18308), (128, leaf 18335)],
  branch [(0, leaf 18336), (1, leaf 18300), (3, leaf 18302), (128, leaf 18337)],
  branch [(0, leaf 18338), (1, leaf 18309), (3, leaf 18308), (128, leaf 18339)],
  branch [(0, leaf 18340), (128, branch [(0, leaf 16513), (1, leaf 16514), (3, leaf 16515)]), (129, leaf 18341), (130, leaf 18342), (132, branch [(0, leaf 16516), (1, leaf 16514), (3, leaf 16515)]), (136, branch [(0, leaf 16517), (1, leaf 16514), (3, leaf 16515)]), (140, branch [(0, leaf 16516), (1, leaf 16514), (3, leaf 16515)]), (144, branch [(0, leaf 16518), (1, leaf 16514), (3, leaf 16515)]), (148, branch [(0, leaf 16516), (1, leaf 16514), (3, leaf 16515)]), (152, branch [(0, leaf 16517), (1, leaf 16514), (3, leaf 16515)]), (156, branch [(0, leaf 16516), (1, leaf 16514), (3, leaf 16515)]), (160, branch [(0, leaf 16519), (1, leaf 16514), (3, leaf 16515)]), (164, leaf 18343), (168, leaf 18344), (176, branch [(0, leaf 16518), (1, leaf 16514), (3, leaf 16515)]), (192, branch [(0, leaf 16520), (1, leaf 16514), (3, leaf 16515)]), (196, leaf 18345), (200, leaf 18346), (208, branch [(0, leaf 16518), (1, leaf 16514), (3, leaf 16515)]), (224, branch [(0, leaf 16519), (1, leaf 16514), (3, leaf 16515)]), (240, branch [(0, leaf 16518), (1, leaf 16514), (3, leaf 16515)])],
  branch [(0, leaf 18347), (1, leaf 18348), (2, leaf 18349), (3, leaf 18350), (7, leaf 18351), (15, leaf 18352), (31, leaf 18353)],
  branch [(0, leaf 18120), (1, leaf 18354), (2, leaf 18355), (3, leaf 18356)],
  branch [(0, leaf 18357), (1, leaf 18358), (2, leaf 18359), (3, leaf 18360)],
  branch [(0, leaf 18361), (1, leaf 18362), (2, leaf 18363), (3, leaf 18356)],
  branch [(0, leaf 18364), (1, leaf 18365), (2, leaf 18359), (3, leaf 18366)],
  branch [(0, leaf 18113), (1, leaf 18367), (2, leaf 18368), (3, leaf 18356)],
  branch [(0, leaf 18120), (1, leaf 18354), (2, leaf 18355), (3, leaf 18356)],
  branch [(0, leaf 18347), (1, leaf 18369), (2, leaf 18349), (3, leaf 18370)],
  branch [(0, leaf 18371), (1, leaf 18354), (3, leaf 18356), (64, leaf 18372)],
  branch [(0, leaf 18357), (1, leaf 18373), (2, leaf 18359), (3, leaf 18370)],
  branch [(0, leaf 18374), (1, leaf 18362), (3, leaf 18356), (64, leaf 18375)],
  branch [(0, leaf 18364), (1, leaf 18365), (2, leaf 18359), (3, leaf 18366)],
  branch [(0, leaf 18376), (1, leaf 18377), (3, leaf 18356), (128, leaf 18378)],
  branch [(0, leaf 18379), (1, leaf 18367), (3, leaf 18356), (128, leaf 18380)],
  branch [(0, leaf 18381), (1, leaf 18354), (3, leaf 18356), (64, leaf 18372), (128, leaf 18382)],
  branch [(0, leaf 18383), (128, branch [(0, leaf 16521), (1, leaf 16522)]), (129, leaf 18384), (130, leaf 18385), (132, leaf 18386), (136, leaf 18387), (144, branch [(0, leaf 16523), (1, leaf 16524)]), (160, branch [(0, leaf 16525), (1, leaf 16526)]), (176, branch [(0, leaf 16523), (1, leaf 16524)]), (192, branch [(0, leaf 16527), (1, leaf 16528)]), (208, branch [(0, leaf 16523), (1, leaf 16524)]), (224, branch [(0, leaf 16525), (1, leaf 16526)]), (240, branch [(0, leaf 16523), (1, leaf 16524)])],
  branch [(0, leaf 18388), (1, leaf 18389), (2, leaf 18077), (3, leaf 18390), (7, leaf 18391), (15, leaf 18392)],
  branch [(0, leaf 18393), (1, leaf 18394), (2, leaf 18077), (3, leaf 18395)],
  branch [(0, leaf 18046), (1, leaf 18396), (2, leaf 18048), (3, leaf 18397)],
  branch [(0, leaf 18398), (1, leaf 18399), (2, leaf 18400), (3, leaf 18397)],
  branch [(0, leaf 18116), (1, leaf 18401), (2, leaf 18077), (3, leaf 18397)],
  branch [(0, leaf 18402), (1, leaf 18389), (2, leaf 18400), (3, leaf 18390), (7, leaf 18391), (15, leaf 18392)],
  branch [(0, leaf 18403), (1, leaf 18394), (2, leaf 18400), (3, leaf 18395)],
  branch [(0, leaf 18122), (1, leaf 18396), (2, leaf 18048), (3, leaf 18397)],
  branch [(0, leaf 18388), (1, leaf 18389), (2, leaf 18077), (3, leaf 18390), (7, leaf 18391), (15, leaf 18392)],
  branch [(0, leaf 18393), (1, leaf 18394), (2, leaf 18077), (3, leaf 18395)],
  branch [(0, leaf 18046), (1, leaf 18396), (2, leaf 18048), (3, leaf 18397)],
  branch [(0, leaf 18064), (1, leaf 18396), (2, leaf 18048), (3, leaf 18404), (7, leaf 18405), (15, leaf 18406)],
  branch [(0, leaf 18066), (1, leaf 18407), (2, leaf 18048), (3, leaf 18395)],
  branch [(0, leaf 18058), (1, leaf 18408), (2, leaf 18060), (3, leaf 18397)],
  branch [(0, leaf 18124), (1, leaf 18409), (3, leaf 18397), (128, leaf 18126)],
  branch [(0, leaf 18129), (1, leaf 18401), (3, leaf 18397), (128, leaf 18130)],
  branch [(0, leaf 18135), (1, leaf 18396), (3, leaf 18397), (128, leaf 18136)],
  branch [(0, leaf 18242), (1, leaf 18410), (2, leaf 18411), (3, leaf 18412)],
  branch [(0, leaf 18236), (1, leaf 18413), (2, leaf 18414), (3, leaf 18415)],
  branch [(0, leaf 18116), (1, leaf 18416), (2, leaf 18193), (3, leaf 18412)],
  branch [(0, leaf 18242), (1, leaf 18417), (2, leaf 18411), (3, leaf 18415)],
  branch [(0, leaf 18122), (1, leaf 18418), (2, leaf 18182), (3, leaf 18412)],
  branch [(0, leaf 18419), (1, leaf 18420), (3, leaf 18421), (4, leaf 18422)],
  branch [(0, leaf 18423), (1, leaf 18417), (3, leaf 18415), (64, leaf 18424)],
  branch [(0, leaf 18425), (1, leaf 18426), (3, leaf 18427), (4, leaf 18428)],
  branch [(0, leaf 18429), (1, leaf 18420), (3, leaf 18421), (4, leaf 18430)],
  branch [(0, leaf 18431), (1, leaf 18410), (3, leaf 18412), (64, leaf 18424)],
  branch [(0, leaf 18432), (1, leaf 18433), (3, leaf 18415), (64, leaf 18434)],
  branch [(0, leaf 18180), (1, leaf 18418), (2, leaf 18182), (3, leaf 18412)],
  branch [(0, leaf 18435), (1, leaf 18420), (3, leaf 18421), (64, leaf 18436)],
  branch [(0, leaf 18437), (1, leaf 18438), (3, leaf 18439), (4, leaf 18440)],
  branch [(0, leaf 18441), (1, leaf 18262), (3, leaf 18415), (128, leaf 18442)],
  branch [(0, leaf 18443), (1, leaf 18413), (3, leaf 18415), (128, leaf 18444)],
  branch [(0, leaf 18266), (1, leaf 18416), (3, leaf 18412), (128, leaf 18267)],
  branch [(0, leaf 18445), (1, leaf 18417), (3, leaf 18415), (64, leaf 18424), (128, leaf 18446)],
  branch [(0, leaf 18272), (1, leaf 18418), (3, leaf 18412), (128, leaf 18273)],
  branch [(0, leaf 18274), (2, leaf 18447), (3, leaf 18421), (128, leaf 18276)],
  branch [(0, leaf 18448), (128, branch [(0, leaf 16507), (1, leaf 16529), (3, leaf 16530)]), (129, leaf 18449), (130, leaf 18450), (132, leaf 18451), (136, leaf 18281), (144, branch [(0, leaf 16510), (1, leaf 16529), (3, leaf 16530)]), (160, branch [(0, leaf 16511), (1, leaf 16529), (3, leaf 16530)]), (176, branch [(0, leaf 16510), (1, leaf 16529), (3, leaf 16530)]), (192, branch [(0, leaf 16512), (1, leaf 16529), (3, leaf 16530)]), (208, branch [(0, leaf 16510), (1, leaf 16529), (3, leaf 16530)]), (224, branch [(0, leaf 16511), (1, leaf 16529), (3, leaf 16530)]), (240, branch [(0, leaf 16510), (1, leaf 16529), (3, leaf 16530)])],
  branch [(0, leaf 18173), (1, leaf 18143), (2, leaf 18452), (3, leaf 18145)],
  branch [(0, leaf 18169), (1, leaf 18170), (2, leaf 18159), (3, leaf 18145)],
  branch [(0, leaf 18171), (1, leaf 18147), (2, leaf 18453), (3, leaf 18145)],
  branch [(0, leaf 18172), (1, leaf 18150), (2, leaf 18159), (3, leaf 18151), (7, leaf 18152), (15, leaf 18153)],
  branch [(0, leaf 18173), (1, leaf 18155), (2, leaf 18454), (3, leaf 18145)],
  branch [(0, leaf 18455), (1, leaf 18155), (3, leaf 18164), (7, leaf 18165), (15, leaf 18166), (64, leaf 18456)],
  branch [(0, leaf 18457), (1, leaf 18143), (3, leaf 18145), (64, leaf 18458)],
  branch [(0, leaf 18175), (1, leaf 18176), (3, leaf 18145), (128, leaf 18177)],
  branch [(0, leaf 18459), (1, leaf 18147), (3, leaf 18145), (64, leaf 18460), (128, leaf 18461)],
  branch [(0, leaf 18462), (1, leaf 18155), (3, leaf 18145), (64, leaf 18456), (128, leaf 18463)],
  branch [(0, leaf 18464), (1, leaf 18199), (2, leaf 18465), (3, leaf 18183), (7, leaf 18184), (15, leaf 18185)],
  branch [(0, leaf 18247), (1, leaf 18466), (2, leaf 18467), (3, leaf 18468), (7, leaf 18469)],
  branch [(0, leaf 18236), (1, leaf 18470), (2, leaf 18238), (3, leaf 18471)],
  branch [(0, leaf 18472), (1, leaf 18243), (2, leaf 18465), (3, leaf 18244), (7, leaf 18245), (15, leaf 18246)],
  branch [(0, leaf 18247), (1, leaf 18473), (2, leaf 18474), (3, leaf 18475), (7, leaf 18469)],
  branch [(0, leaf 18476), (4, leaf 18477), (5, leaf 18215), (7, leaf 18223), (15, leaf 18478), (64, leaf 18479)],
  branch [(0, leaf 18480), (1, leaf 18466), (3, leaf 18468), (7, leaf 18469), (64, leaf 18481)],
  branch [(0, leaf 18261), (1, leaf 18482), (3, leaf 18471), (128, leaf 18263)],
  branch [(0, leaf 18264), (1, leaf 18470), (3, leaf 18471), (128, leaf 18265)],
  branch [(0, leaf 18483), (1, leaf 18473), (3, leaf 18475), (7, leaf 18469), (64, leaf 18484), (128, leaf 18485)],
  branch [(0, leaf 18486), (1, leaf 18487), (3, leaf 18488), (16, leaf 18489)],
  branch [(0, leaf 18116), (1, leaf 18490), (2, leaf 18349), (3, leaf 18488)],
  branch [(0, leaf 18491), (1, leaf 18492), (2, leaf 18493), (3, leaf 18488)],
  branch [(0, leaf 18122), (1, leaf 18494), (2, leaf 18359), (3, leaf 18488)],
  branch [(0, leaf 18495), (1, leaf 18496), (3, leaf 18488), (128, leaf 18497)],
  branch [(0, leaf 18498), (1, leaf 18490), (3, leaf 18488), (64, leaf 18499), (128, leaf 18500)],
  branch [(0, leaf 18501), (1, leaf 18494), (3, leaf 18488), (64, leaf 18502), (128, leaf 18503)],
  branch [(0, leaf 18504), (128, branch [(0, leaf 16531), (1, leaf 16532)]), (129, leaf 18505), (130, leaf 18506), (132, leaf 18507), (136, leaf 18508), (144, branch [(0, leaf 16533), (1, leaf 16534)]), (160, branch [(0, leaf 16525), (1, leaf 16535)]), (176, branch [(0, leaf 16533), (1, leaf 16534)]), (192, branch [(0, leaf 16536), (1, leaf 16537)]), (208, branch [(0, leaf 16533), (1, leaf 16534)]), (224, branch [(0, leaf 16525), (1, leaf 16535)]), (240, branch [(0, leaf 16533), (1, leaf 16534)])],
  branch [(0, leaf 18402), (1, leaf 18509), (2, leaf 18400), (3, leaf 18510), (7, leaf 18511), (15, leaf 18392)],
  branch [(0, leaf 18403), (1, leaf 18512), (2, leaf 18400), (3, leaf 18395)],
  branch [(0, leaf 18464), (1, leaf 18513), (2, leaf 18400), (3, leaf 18397)],
  branch [(0, leaf 18124), (1, leaf 18409), (3, leaf 18397), (128, leaf 18126)],
  branch [(0, leaf 18514), (1, leaf 18515), (3, leaf 18516), (64, leaf 18517), (128, leaf 18518)],
  branch [(0, leaf 18519), (1, leaf 18520), (2, leaf 18521), (3, leaf 18522), (7, leaf 18523), (15, leaf 18524), (31, leaf 18525)],
  branch [(0, leaf 16998), (1, leaf 16959), (2, leaf 16999), (3, leaf 17000), (5, leaf 16940), (6, leaf 17001), (7, leaf 18526), (13, leaf 18527), (14, leaf 18528), (15, leaf 18529), (27, leaf 18530), (31, leaf 18531), (39, leaf 18532), (63, leaf 18533), (127, leaf 18534), (167, leaf 18535), (255, leaf 18536)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 3840) (leaf 0))

private theorem checked3840_3844 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3844) :
    checkRoot i = true :=
  checkBlock_sound (start := 3840) (count := 4) (by decide +kernel) i hl hh
private theorem checked3844_3848 (i : Nat) (hl : 3844 ≤ i) (hh : i < 3848) :
    checkRoot i = true :=
  checkBlock_sound (start := 3844) (count := 4) (by decide +kernel) i hl hh
private theorem checked3840_3848 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3848) :
    checkRoot i = true :=
  replay_split checked3840_3844 checked3844_3848 i hl hh
private theorem checked3848_3852 (i : Nat) (hl : 3848 ≤ i) (hh : i < 3852) :
    checkRoot i = true :=
  checkBlock_sound (start := 3848) (count := 4) (by decide +kernel) i hl hh
private theorem checked3852_3856 (i : Nat) (hl : 3852 ≤ i) (hh : i < 3856) :
    checkRoot i = true :=
  checkBlock_sound (start := 3852) (count := 4) (by decide +kernel) i hl hh
private theorem checked3848_3856 (i : Nat) (hl : 3848 ≤ i) (hh : i < 3856) :
    checkRoot i = true :=
  replay_split checked3848_3852 checked3852_3856 i hl hh
private theorem checked3840_3856 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3856) :
    checkRoot i = true :=
  replay_split checked3840_3848 checked3848_3856 i hl hh
private theorem checked3856_3860 (i : Nat) (hl : 3856 ≤ i) (hh : i < 3860) :
    checkRoot i = true :=
  checkBlock_sound (start := 3856) (count := 4) (by decide +kernel) i hl hh
private theorem checked3860_3864 (i : Nat) (hl : 3860 ≤ i) (hh : i < 3864) :
    checkRoot i = true :=
  checkBlock_sound (start := 3860) (count := 4) (by decide +kernel) i hl hh
private theorem checked3856_3864 (i : Nat) (hl : 3856 ≤ i) (hh : i < 3864) :
    checkRoot i = true :=
  replay_split checked3856_3860 checked3860_3864 i hl hh
private theorem checked3864_3868 (i : Nat) (hl : 3864 ≤ i) (hh : i < 3868) :
    checkRoot i = true :=
  checkBlock_sound (start := 3864) (count := 4) (by decide +kernel) i hl hh
private theorem checked3868_3872 (i : Nat) (hl : 3868 ≤ i) (hh : i < 3872) :
    checkRoot i = true :=
  checkBlock_sound (start := 3868) (count := 4) (by decide +kernel) i hl hh
private theorem checked3864_3872 (i : Nat) (hl : 3864 ≤ i) (hh : i < 3872) :
    checkRoot i = true :=
  replay_split checked3864_3868 checked3868_3872 i hl hh
private theorem checked3856_3872 (i : Nat) (hl : 3856 ≤ i) (hh : i < 3872) :
    checkRoot i = true :=
  replay_split checked3856_3864 checked3864_3872 i hl hh
private theorem checked3840_3872 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3872) :
    checkRoot i = true :=
  replay_split checked3840_3856 checked3856_3872 i hl hh
private theorem checked3872_3876 (i : Nat) (hl : 3872 ≤ i) (hh : i < 3876) :
    checkRoot i = true :=
  checkBlock_sound (start := 3872) (count := 4) (by decide +kernel) i hl hh
private theorem checked3876_3880 (i : Nat) (hl : 3876 ≤ i) (hh : i < 3880) :
    checkRoot i = true :=
  checkBlock_sound (start := 3876) (count := 4) (by decide +kernel) i hl hh
private theorem checked3872_3880 (i : Nat) (hl : 3872 ≤ i) (hh : i < 3880) :
    checkRoot i = true :=
  replay_split checked3872_3876 checked3876_3880 i hl hh
private theorem checked3880_3884 (i : Nat) (hl : 3880 ≤ i) (hh : i < 3884) :
    checkRoot i = true :=
  checkBlock_sound (start := 3880) (count := 4) (by decide +kernel) i hl hh
private theorem checked3884_3888 (i : Nat) (hl : 3884 ≤ i) (hh : i < 3888) :
    checkRoot i = true :=
  checkBlock_sound (start := 3884) (count := 4) (by decide +kernel) i hl hh
private theorem checked3880_3888 (i : Nat) (hl : 3880 ≤ i) (hh : i < 3888) :
    checkRoot i = true :=
  replay_split checked3880_3884 checked3884_3888 i hl hh
private theorem checked3872_3888 (i : Nat) (hl : 3872 ≤ i) (hh : i < 3888) :
    checkRoot i = true :=
  replay_split checked3872_3880 checked3880_3888 i hl hh
private theorem checked3888_3892 (i : Nat) (hl : 3888 ≤ i) (hh : i < 3892) :
    checkRoot i = true :=
  checkBlock_sound (start := 3888) (count := 4) (by decide +kernel) i hl hh
private theorem checked3892_3896 (i : Nat) (hl : 3892 ≤ i) (hh : i < 3896) :
    checkRoot i = true :=
  checkBlock_sound (start := 3892) (count := 4) (by decide +kernel) i hl hh
private theorem checked3888_3896 (i : Nat) (hl : 3888 ≤ i) (hh : i < 3896) :
    checkRoot i = true :=
  replay_split checked3888_3892 checked3892_3896 i hl hh
private theorem checked3896_3900 (i : Nat) (hl : 3896 ≤ i) (hh : i < 3900) :
    checkRoot i = true :=
  checkBlock_sound (start := 3896) (count := 4) (by decide +kernel) i hl hh
private theorem checked3900_3904 (i : Nat) (hl : 3900 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  checkBlock_sound (start := 3900) (count := 4) (by decide +kernel) i hl hh
private theorem checked3896_3904 (i : Nat) (hl : 3896 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  replay_split checked3896_3900 checked3900_3904 i hl hh
private theorem checked3888_3904 (i : Nat) (hl : 3888 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  replay_split checked3888_3896 checked3896_3904 i hl hh
private theorem checked3872_3904 (i : Nat) (hl : 3872 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  replay_split checked3872_3888 checked3888_3904 i hl hh
private theorem checked3840_3904 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  replay_split checked3840_3872 checked3872_3904 i hl hh
private theorem checked3904_3908 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3908) :
    checkRoot i = true :=
  checkBlock_sound (start := 3904) (count := 4) (by decide +kernel) i hl hh
private theorem checked3908_3912 (i : Nat) (hl : 3908 ≤ i) (hh : i < 3912) :
    checkRoot i = true :=
  checkBlock_sound (start := 3908) (count := 4) (by decide +kernel) i hl hh
private theorem checked3904_3912 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3912) :
    checkRoot i = true :=
  replay_split checked3904_3908 checked3908_3912 i hl hh
private theorem checked3912_3916 (i : Nat) (hl : 3912 ≤ i) (hh : i < 3916) :
    checkRoot i = true :=
  checkBlock_sound (start := 3912) (count := 4) (by decide +kernel) i hl hh
private theorem checked3916_3920 (i : Nat) (hl : 3916 ≤ i) (hh : i < 3920) :
    checkRoot i = true :=
  checkBlock_sound (start := 3916) (count := 4) (by decide +kernel) i hl hh
private theorem checked3912_3920 (i : Nat) (hl : 3912 ≤ i) (hh : i < 3920) :
    checkRoot i = true :=
  replay_split checked3912_3916 checked3916_3920 i hl hh
private theorem checked3904_3920 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3920) :
    checkRoot i = true :=
  replay_split checked3904_3912 checked3912_3920 i hl hh
private theorem checked3920_3924 (i : Nat) (hl : 3920 ≤ i) (hh : i < 3924) :
    checkRoot i = true :=
  checkBlock_sound (start := 3920) (count := 4) (by decide +kernel) i hl hh
private theorem checked3924_3928 (i : Nat) (hl : 3924 ≤ i) (hh : i < 3928) :
    checkRoot i = true :=
  checkBlock_sound (start := 3924) (count := 4) (by decide +kernel) i hl hh
private theorem checked3920_3928 (i : Nat) (hl : 3920 ≤ i) (hh : i < 3928) :
    checkRoot i = true :=
  replay_split checked3920_3924 checked3924_3928 i hl hh
private theorem checked3928_3932 (i : Nat) (hl : 3928 ≤ i) (hh : i < 3932) :
    checkRoot i = true :=
  checkBlock_sound (start := 3928) (count := 4) (by decide +kernel) i hl hh
private theorem checked3932_3936 (i : Nat) (hl : 3932 ≤ i) (hh : i < 3936) :
    checkRoot i = true :=
  checkBlock_sound (start := 3932) (count := 4) (by decide +kernel) i hl hh
private theorem checked3928_3936 (i : Nat) (hl : 3928 ≤ i) (hh : i < 3936) :
    checkRoot i = true :=
  replay_split checked3928_3932 checked3932_3936 i hl hh
private theorem checked3920_3936 (i : Nat) (hl : 3920 ≤ i) (hh : i < 3936) :
    checkRoot i = true :=
  replay_split checked3920_3928 checked3928_3936 i hl hh
private theorem checked3904_3936 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3936) :
    checkRoot i = true :=
  replay_split checked3904_3920 checked3920_3936 i hl hh
private theorem checked3936_3940 (i : Nat) (hl : 3936 ≤ i) (hh : i < 3940) :
    checkRoot i = true :=
  checkBlock_sound (start := 3936) (count := 4) (by decide +kernel) i hl hh
private theorem checked3940_3944 (i : Nat) (hl : 3940 ≤ i) (hh : i < 3944) :
    checkRoot i = true :=
  checkBlock_sound (start := 3940) (count := 4) (by decide +kernel) i hl hh
private theorem checked3936_3944 (i : Nat) (hl : 3936 ≤ i) (hh : i < 3944) :
    checkRoot i = true :=
  replay_split checked3936_3940 checked3940_3944 i hl hh
private theorem checked3944_3948 (i : Nat) (hl : 3944 ≤ i) (hh : i < 3948) :
    checkRoot i = true :=
  checkBlock_sound (start := 3944) (count := 4) (by decide +kernel) i hl hh
private theorem checked3948_3952 (i : Nat) (hl : 3948 ≤ i) (hh : i < 3952) :
    checkRoot i = true :=
  checkBlock_sound (start := 3948) (count := 4) (by decide +kernel) i hl hh
private theorem checked3944_3952 (i : Nat) (hl : 3944 ≤ i) (hh : i < 3952) :
    checkRoot i = true :=
  replay_split checked3944_3948 checked3948_3952 i hl hh
private theorem checked3936_3952 (i : Nat) (hl : 3936 ≤ i) (hh : i < 3952) :
    checkRoot i = true :=
  replay_split checked3936_3944 checked3944_3952 i hl hh
private theorem checked3952_3956 (i : Nat) (hl : 3952 ≤ i) (hh : i < 3956) :
    checkRoot i = true :=
  checkBlock_sound (start := 3952) (count := 4) (by decide +kernel) i hl hh
private theorem checked3956_3960 (i : Nat) (hl : 3956 ≤ i) (hh : i < 3960) :
    checkRoot i = true :=
  checkBlock_sound (start := 3956) (count := 4) (by decide +kernel) i hl hh
private theorem checked3952_3960 (i : Nat) (hl : 3952 ≤ i) (hh : i < 3960) :
    checkRoot i = true :=
  replay_split checked3952_3956 checked3956_3960 i hl hh
private theorem checked3960_3964 (i : Nat) (hl : 3960 ≤ i) (hh : i < 3964) :
    checkRoot i = true :=
  checkBlock_sound (start := 3960) (count := 4) (by decide +kernel) i hl hh
private theorem checked3964_3968 (i : Nat) (hl : 3964 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  checkBlock_sound (start := 3964) (count := 4) (by decide +kernel) i hl hh
private theorem checked3960_3968 (i : Nat) (hl : 3960 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3960_3964 checked3964_3968 i hl hh
private theorem checked3952_3968 (i : Nat) (hl : 3952 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3952_3960 checked3960_3968 i hl hh
private theorem checked3936_3968 (i : Nat) (hl : 3936 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3936_3952 checked3952_3968 i hl hh
private theorem checked3904_3968 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3904_3936 checked3936_3968 i hl hh
private theorem checked3840_3968 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3840_3904 checked3904_3968 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3840 ≤ i)
    (hh : i < 3968) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3840_3968 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3840
