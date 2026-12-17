/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots5504
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 5504. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5504

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 22822), (1, leaf 22992), (2, leaf 22993), (3, leaf 22775)],
  branch [(0, leaf 22928), (1, leaf 22994), (2, leaf 22995), (3, leaf 22989)],
  branch [(0, leaf 22996), (1, leaf 22997), (2, leaf 22998), (3, leaf 22775)],
  branch [(0, leaf 22830), (1, leaf 22999), (2, leaf 22850), (3, leaf 22990)],
  branch [(0, leaf 22937), (1, leaf 23000), (2, leaf 21619), (3, leaf 22989)],
  branch [(0, leaf 22832), (1, leaf 22984), (2, leaf 22833), (3, leaf 22775)],
  branch [(0, leaf 23001), (1, leaf 22997), (2, leaf 22993), (3, leaf 22775)],
  branch [(0, leaf 23002), (1, leaf 22984), (3, leaf 22775), (4, leaf 23003)],
  branch [(0, leaf 23004), (1, leaf 23005), (2, leaf 22995), (3, leaf 23006), (7, leaf 22810)],
  branch [(0, leaf 22792), (1, leaf 22999), (2, leaf 22850), (3, leaf 23007)],
  branch [(0, leaf 23008), (1, leaf 22837), (3, leaf 22775), (128, leaf 23009)],
  branch [(0, leaf 23010), (1, leaf 22992), (3, leaf 22775), (128, leaf 23011)],
  branch [(0, leaf 23012), (2, leaf 23013), (3, leaf 22775), (128, leaf 23014)],
  branch [(0, leaf 23015), (2, leaf 23016), (3, leaf 22775), (128, leaf 23017)],
  branch [(0, leaf 23018), (128, leaf 23019)],
  branch [(0, leaf 22922), (1, leaf 23020), (2, leaf 23021), (3, leaf 23022), (7, leaf 23023)],
  branch [(0, leaf 23024), (1, leaf 23025), (2, leaf 23026), (3, leaf 23027), (7, leaf 23023)],
  branch [(0, leaf 22922), (1, leaf 23028), (2, leaf 23029), (3, leaf 23030), (7, leaf 23031), (15, leaf 23032), (31, leaf 23033)],
  branch [(0, leaf 23034), (1, leaf 23035), (2, leaf 23029), (3, leaf 23036), (7, leaf 23037), (15, leaf 23038), (31, leaf 23033)],
  branch [(0, leaf 22822), (1, leaf 23039), (2, leaf 23040), (3, leaf 23041)],
  branch [(0, leaf 23042), (1, leaf 23043), (2, leaf 22998), (3, leaf 23044), (7, leaf 23045), (15, leaf 23046), (31, leaf 23047)],
  branch [(0, leaf 23048), (1, leaf 23049), (3, leaf 23050), (7, leaf 23051), (32, leaf 23052)],
  branch [(0, leaf 22832), (1, leaf 23053), (2, leaf 23054), (3, leaf 23041)],
  branch [(0, leaf 23055), (1, leaf 23043), (2, leaf 23040), (3, leaf 23044), (7, leaf 23045), (15, leaf 23046), (31, leaf 23047)],
  branch [(0, leaf 23056), (1, leaf 23053), (2, leaf 23057), (3, leaf 23041)],
  branch [(0, leaf 22721), (1, leaf 23058), (2, leaf 22723), (3, leaf 23059)],
  branch [(0, leaf 23060), (1, leaf 23061), (2, leaf 23062), (3, leaf 23063), (7, leaf 23064), (15, leaf 23065), (31, leaf 23066)],
  branch [(0, leaf 23067), (1, leaf 22668), (2, leaf 23062), (3, leaf 22670), (7, leaf 22671), (15, leaf 22672), (31, leaf 22673)],
  branch [(0, leaf 23068), (1, leaf 23069), (2, leaf 23062), (3, leaf 23070), (7, leaf 23071)],
  branch [(0, leaf 23072), (1, leaf 23073), (2, leaf 23062), (3, leaf 23059)],
  branch [(0, leaf 22746), (1, leaf 23074), (3, leaf 23059), (128, leaf 22751)],
  branch [(0, leaf 22822), (1, leaf 22823), (2, leaf 22824), (3, leaf 22775)],
  branch [(0, leaf 23075), (1, leaf 22773), (3, leaf 22775), (64, leaf 23076)],
  branch [(0, leaf 22781), (1, leaf 22768), (2, leaf 22782), (3, leaf 22775)],
  branch [(0, leaf 23077), (1, leaf 22768), (3, leaf 22770), (7, leaf 22771), (32, leaf 23078)],
  branch [(0, leaf 22836), (1, leaf 22837), (3, leaf 22775), (128, leaf 22838)],
  branch [(0, leaf 23079), (2, leaf 22842), (3, leaf 22775), (32, leaf 23080), (128, leaf 23081)],
  branch [(0, leaf 22882), (1, leaf 23082), (2, leaf 22884), (3, leaf 23083)],
  branch [(0, leaf 23084), (1, leaf 23085), (2, leaf 23086), (3, leaf 23083)],
  branch [(0, leaf 23087), (1, leaf 23088), (3, leaf 23089), (7, leaf 23090), (32, leaf 23052)],
  branch [(0, leaf 23091), (1, leaf 23092), (2, leaf 23086), (3, leaf 23083)],
  branch [(0, leaf 23093), (1, leaf 23088), (3, leaf 23089), (7, leaf 23090), (32, leaf 23052)],
  branch [(0, leaf 22890), (1, leaf 23074), (3, leaf 23083), (128, leaf 22891)],
  branch [(0, leaf 23094), (1, leaf 23088), (3, leaf 23089), (7, leaf 23090), (32, leaf 23052), (128, leaf 23095)],
  branch [(0, leaf 23096), (128, leaf 23097)],
  branch [(0, leaf 23098), (1, leaf 23099), (2, leaf 23100), (3, leaf 23101)],
  branch [(0, leaf 23102), (1, leaf 23103), (3, leaf 23101), (128, leaf 23104)],
  branch [(0, leaf 22922), (1, leaf 23105), (2, leaf 23106), (3, leaf 23107)],
  branch [(0, leaf 22975), (1, leaf 23108), (2, leaf 22977), (3, leaf 22974)],
  branch [(0, leaf 22822), (1, leaf 23109), (2, leaf 22993), (3, leaf 23110)],
  branch [(0, leaf 23008), (1, leaf 23111), (3, leaf 23110), (128, leaf 23009)],
  branch [(0, leaf 23112), (1, leaf 23109), (3, leaf 23110), (64, leaf 23113), (128, leaf 23114)],
  branch [(0, leaf 23115), (4, leaf 23116), (5, leaf 23117), (7, leaf 23110)],
  branch [(0, leaf 23118), (1, leaf 23119), (2, leaf 23120), (3, leaf 23121), (7, leaf 23122), (15, leaf 23123), (31, leaf 23124)],
  branch [(0, leaf 23125), (1, leaf 23126), (2, leaf 23127), (3, leaf 23128), (7, leaf 23129), (15, leaf 23130), (31, leaf 23131)],
  branch [(0, leaf 23132), (1, leaf 23133), (2, leaf 23134), (3, leaf 23135), (7, leaf 23136), (15, leaf 23137), (31, leaf 23138)],
  branch [(0, leaf 23139), (1, leaf 23140), (2, leaf 23127), (3, leaf 23141), (7, leaf 23122), (15, leaf 23142), (31, leaf 23143)],
  branch [(0, leaf 23144), (1, leaf 23145), (2, leaf 23146), (3, leaf 23147), (7, leaf 23148), (15, leaf 23149), (31, leaf 23150)],
  branch [(0, leaf 23151), (1, leaf 23133), (2, leaf 23134), (3, leaf 23135), (7, leaf 23136), (15, leaf 23137), (31, leaf 23152)],
  branch [(0, leaf 23153), (1, leaf 23140), (2, leaf 23154), (3, leaf 23155), (7, leaf 23156), (15, leaf 23157)],
  branch [(0, leaf 23139), (1, leaf 23158), (2, leaf 23127), (3, leaf 23159), (7, leaf 23160), (15, leaf 23161), (31, leaf 23162), (63, leaf 23163), (127, leaf 23164), (255, leaf 23165)],
  branch [(0, leaf 23166), (1, leaf 23119), (2, leaf 23134), (3, leaf 23121), (7, leaf 23167), (15, leaf 23168), (31, leaf 23169)],
  branch [(0, leaf 23151), (1, leaf 23133), (2, leaf 23134), (3, leaf 23135), (7, leaf 23136), (15, leaf 23137), (31, leaf 23170)],
  branch [(0, leaf 23171), (1, leaf 23172), (2, leaf 23173), (3, leaf 23174), (7, leaf 23175), (15, leaf 23176), (31, leaf 23131)],
  branch [(0, leaf 23177), (1, leaf 23126), (2, leaf 23127), (3, leaf 23128), (7, leaf 23129), (15, leaf 23130), (31, leaf 23131)],
  branch [(0, leaf 23178), (1, leaf 23179), (2, leaf 23180), (3, leaf 23181), (7, leaf 23182), (15, leaf 23183), (31, leaf 23131)],
  branch [(0, leaf 23118), (1, leaf 23184), (2, leaf 23120), (3, leaf 23185), (7, leaf 23186), (15, leaf 23187), (31, leaf 23188)],
  branch [(0, leaf 23125), (1, leaf 23126), (2, leaf 23127), (3, leaf 23128), (7, leaf 23129), (15, leaf 23130), (31, leaf 23131)],
  branch [(0, leaf 23132), (1, leaf 23133), (2, leaf 23134), (3, leaf 23135), (7, leaf 23136), (15, leaf 23137), (31, leaf 23138)],
  branch [(0, leaf 23189), (1, leaf 23179), (2, leaf 23190), (3, leaf 23181), (7, leaf 23182), (15, leaf 23183), (31, leaf 23131)],
  branch [(0, leaf 23191), (1, leaf 23172), (3, leaf 23174), (7, leaf 23175), (15, leaf 23176), (31, leaf 23131), (128, leaf 23192)],
  branch [(0, leaf 23193), (1, leaf 23194), (2, leaf 23195), (3, leaf 23196), (7, leaf 23197), (15, leaf 23198), (31, leaf 23199)],
  branch [(0, leaf 23200), (1, leaf 22539), (2, leaf 23201), (3, leaf 23202), (5, leaf 23203), (6, leaf 23204), (7, leaf 23205), (11, leaf 23206), (15, leaf 23207), (27, leaf 23208), (31, leaf 23209), (59, leaf 23210), (63, leaf 23211), (123, leaf 23212), (127, leaf 23213), (251, leaf 23214), (255, leaf 23215)],
  branch [(0, leaf 23216), (1, leaf 23217), (2, leaf 23218), (3, leaf 23219), (7, leaf 23220)],
  branch [(0, leaf 23200), (1, leaf 23221), (2, leaf 23201), (3, leaf 23222), (5, leaf 23223), (6, leaf 23204), (7, leaf 23205), (11, leaf 23224), (15, leaf 23207), (27, leaf 23225), (31, leaf 23209), (59, leaf 23226), (63, leaf 23211), (123, leaf 23227), (127, leaf 23213), (251, leaf 23228), (255, leaf 23215)],
  branch [(0, leaf 23229), (1, leaf 23217), (2, leaf 23218), (3, leaf 23219), (7, leaf 23220)],
  branch [(0, leaf 23230), (1, leaf 23231), (2, leaf 23232), (3, leaf 23233), (5, leaf 23234), (6, leaf 23235), (7, leaf 23236), (11, leaf 23237), (15, leaf 23238), (27, leaf 23239), (31, leaf 23240), (59, leaf 23241), (63, leaf 23242), (123, leaf 23243), (127, leaf 23244), (251, branch [(0, leaf 16867), (1, leaf 16868)]), (255, leaf 23245)],
  branch [(0, leaf 23246), (1, leaf 23247), (2, leaf 23248), (3, leaf 23249), (7, leaf 23220)],
  branch [(0, leaf 23250), (1, leaf 23251), (2, leaf 23248), (3, leaf 23252), (7, leaf 23220)],
  branch [(0, leaf 23230), (1, leaf 23253), (2, leaf 23248), (3, leaf 23254), (7, leaf 23220)],
  branch [(0, leaf 23255), (1, leaf 23256), (2, leaf 23257), (3, leaf 23258), (7, leaf 23259)],
  branch [(0, leaf 23260), (1, leaf 23261), (2, leaf 23262), (3, leaf 23263), (7, leaf 23264)],
  branch [(0, leaf 23260), (1, leaf 23265), (2, leaf 23266), (3, leaf 23267), (5, leaf 23268), (6, leaf 23269), (7, leaf 23270), (11, leaf 23271), (15, leaf 23272), (27, leaf 23273), (31, leaf 23274), (59, leaf 23275), (63, leaf 23276), (123, leaf 23277), (127, leaf 23278), (251, branch [(0, leaf 16869), (1, leaf 16870)]), (255, leaf 23279)],
  branch [(0, leaf 23280), (1, leaf 23281), (2, leaf 23282), (3, leaf 23283), (7, leaf 23259)],
  branch [(0, leaf 23284), (1, leaf 23256), (2, leaf 23262), (3, leaf 23285), (7, leaf 23259)],
  branch [(0, leaf 23260), (1, leaf 23261), (2, leaf 23262), (3, leaf 23263), (7, leaf 23286)],
  branch [(0, leaf 23171), (1, leaf 23287), (2, leaf 23288), (3, leaf 23289), (7, leaf 23290), (15, leaf 23291), (31, leaf 23292)],
  branch [(0, leaf 23177), (1, leaf 23293), (2, leaf 23294), (3, leaf 23295), (7, leaf 23296), (15, leaf 23297), (31, leaf 23292)],
  branch [(0, leaf 23298), (1, leaf 23299), (2, leaf 23120), (3, leaf 23300), (7, leaf 23301), (15, leaf 23302), (31, leaf 23303)],
  branch [(0, leaf 23304), (1, leaf 23305), (2, leaf 23306), (3, leaf 23307), (7, leaf 23308)],
  branch [(0, leaf 23309), (1, leaf 23310), (2, leaf 23306), (3, leaf 23311)],
  branch [(0, leaf 23312), (1, leaf 23299), (2, leaf 23306), (3, leaf 23311)],
  branch [(0, leaf 23178), (1, leaf 23313), (2, leaf 23180), (3, leaf 23311)],
  branch [(0, leaf 23118), (1, leaf 23314), (2, leaf 23120), (3, leaf 23315), (7, leaf 23316), (15, leaf 23317), (31, leaf 23303)],
  branch [(0, leaf 23318), (1, leaf 23319), (2, leaf 23154), (3, leaf 23311)],
  branch [(0, leaf 23144), (1, leaf 23313), (2, leaf 23146), (3, leaf 23320), (7, leaf 23321), (15, leaf 23322), (31, leaf 23323)],
  branch [(0, leaf 23153), (1, leaf 23319), (2, leaf 23154), (3, leaf 23311)],
  branch [(0, leaf 23324), (1, leaf 23313), (2, leaf 23325), (3, leaf 23311)],
  branch [(0, leaf 23326), (1, leaf 23327), (2, leaf 23201), (3, leaf 23328), (5, leaf 23223), (6, leaf 23204), (7, leaf 23329), (11, leaf 23330), (15, leaf 23331), (27, leaf 23332), (31, leaf 23333), (59, leaf 23334), (63, leaf 23211), (123, leaf 23335), (127, leaf 23336), (251, branch [(0, leaf 16871), (1, leaf 16872)]), (255, leaf 23337)],
  branch [(0, leaf 23246), (1, leaf 23338), (2, leaf 23248), (3, leaf 23339), (7, leaf 23220)],
  branch [(0, leaf 23250), (1, leaf 23340), (2, leaf 23248), (3, leaf 23341), (7, leaf 23220)],
  branch [(0, leaf 23342), (1, leaf 23343), (2, leaf 23344), (3, leaf 23345), (7, leaf 23220)],
  branch [(0, leaf 23346), (1, leaf 23347), (2, leaf 23348), (3, leaf 23349)],
  branch [(0, leaf 23350), (1, leaf 23351), (2, leaf 23352), (3, leaf 23349)],
  branch [(0, leaf 23246), (1, leaf 23247), (2, leaf 23248), (3, leaf 23249), (7, leaf 23220)],
  branch [(0, leaf 23353), (1, leaf 23354), (2, leaf 23355), (3, leaf 23356)],
  branch [(0, leaf 23309), (1, leaf 23357), (2, leaf 23306), (3, leaf 23311)],
  branch [(0, leaf 21401), (1, leaf 23358), (2, leaf 23359), (3, leaf 23360), (7, leaf 23361), (15, leaf 23362), (31, leaf 23363)],
  branch [(0, leaf 23364), (1, leaf 23365), (2, leaf 23366), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23370)],
  branch [(0, leaf 21425), (1, leaf 23371), (2, leaf 23359), (3, leaf 23372), (7, leaf 23373), (15, leaf 23374), (31, leaf 21431)],
  branch [(0, leaf 23375), (1, leaf 23376), (2, leaf 23377), (3, leaf 23378), (7, leaf 23379), (15, leaf 23380), (31, leaf 23363)],
  branch [(0, leaf 21446), (1, leaf 23371), (2, leaf 23381), (3, leaf 23382), (7, leaf 23383), (15, leaf 23384)],
  branch [(0, leaf 21451), (1, leaf 23365), (2, leaf 23385), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23370)],
  branch [(0, leaf 23386), (1, leaf 23365), (2, leaf 23387), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23388)],
  branch [(0, leaf 21425), (1, leaf 23389), (2, leaf 23359), (3, leaf 23390), (7, leaf 23391), (15, leaf 23392), (31, leaf 23393)],
  branch [(0, leaf 23394), (1, leaf 23395), (2, leaf 23377), (3, leaf 23396), (7, leaf 23397), (15, leaf 23398), (31, leaf 23399)],
  branch [(0, leaf 23400), (1, leaf 23401), (2, leaf 23402), (3, leaf 23403), (7, leaf 23404), (15, leaf 23405), (31, leaf 23406)],
  branch [(0, leaf 23375), (1, leaf 23376), (2, leaf 23377), (3, leaf 23378), (7, leaf 23379), (15, leaf 23380), (31, leaf 23363)],
  branch [(0, leaf 21446), (1, leaf 23407), (2, leaf 23381), (3, leaf 23408)],
  branch [(0, leaf 23409), (1, leaf 23395), (2, leaf 23381), (3, leaf 23410)],
  branch [(0, leaf 23386), (1, leaf 23365), (2, leaf 23387), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23388)],
  branch [(0, leaf 21453), (1, leaf 23401), (2, leaf 23411), (3, leaf 23408)],
  branch [(0, leaf 23375), (1, leaf 23371), (2, leaf 23377), (3, leaf 23372), (7, leaf 23397), (15, leaf 23398), (31, leaf 23412)],
  branch [(0, leaf 21451), (1, leaf 23401), (2, leaf 23385), (3, leaf 23403), (7, leaf 23404), (15, leaf 23405), (31, leaf 23406)],
  branch [(0, leaf 23386), (1, leaf 23413), (2, leaf 23387), (3, leaf 23414), (7, leaf 23415), (15, leaf 23416), (31, leaf 23417)],
  branch [(0, leaf 21453), (1, leaf 23413), (2, leaf 23411), (3, leaf 23414), (7, leaf 23415), (15, leaf 23416), (31, leaf 23418)],
  branch [(0, leaf 23409), (1, leaf 23371), (2, leaf 23381), (3, leaf 23382), (7, leaf 23383), (15, leaf 23384)],
  branch [(0, leaf 23386), (1, leaf 23365), (2, leaf 23419), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23420)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 5504) (leaf 0))

private theorem checked5504_5508 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5508) :
    checkRoot i = true :=
  checkBlock_sound (start := 5504) (count := 4) (by decide +kernel) i hl hh
private theorem checked5508_5512 (i : Nat) (hl : 5508 ≤ i) (hh : i < 5512) :
    checkRoot i = true :=
  checkBlock_sound (start := 5508) (count := 4) (by decide +kernel) i hl hh
private theorem checked5504_5512 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5512) :
    checkRoot i = true :=
  replay_split checked5504_5508 checked5508_5512 i hl hh
private theorem checked5512_5516 (i : Nat) (hl : 5512 ≤ i) (hh : i < 5516) :
    checkRoot i = true :=
  checkBlock_sound (start := 5512) (count := 4) (by decide +kernel) i hl hh
private theorem checked5516_5520 (i : Nat) (hl : 5516 ≤ i) (hh : i < 5520) :
    checkRoot i = true :=
  checkBlock_sound (start := 5516) (count := 4) (by decide +kernel) i hl hh
private theorem checked5512_5520 (i : Nat) (hl : 5512 ≤ i) (hh : i < 5520) :
    checkRoot i = true :=
  replay_split checked5512_5516 checked5516_5520 i hl hh
private theorem checked5504_5520 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5520) :
    checkRoot i = true :=
  replay_split checked5504_5512 checked5512_5520 i hl hh
private theorem checked5520_5524 (i : Nat) (hl : 5520 ≤ i) (hh : i < 5524) :
    checkRoot i = true :=
  checkBlock_sound (start := 5520) (count := 4) (by decide +kernel) i hl hh
private theorem checked5524_5528 (i : Nat) (hl : 5524 ≤ i) (hh : i < 5528) :
    checkRoot i = true :=
  checkBlock_sound (start := 5524) (count := 4) (by decide +kernel) i hl hh
private theorem checked5520_5528 (i : Nat) (hl : 5520 ≤ i) (hh : i < 5528) :
    checkRoot i = true :=
  replay_split checked5520_5524 checked5524_5528 i hl hh
private theorem checked5528_5532 (i : Nat) (hl : 5528 ≤ i) (hh : i < 5532) :
    checkRoot i = true :=
  checkBlock_sound (start := 5528) (count := 4) (by decide +kernel) i hl hh
private theorem checked5532_5536 (i : Nat) (hl : 5532 ≤ i) (hh : i < 5536) :
    checkRoot i = true :=
  checkBlock_sound (start := 5532) (count := 4) (by decide +kernel) i hl hh
private theorem checked5528_5536 (i : Nat) (hl : 5528 ≤ i) (hh : i < 5536) :
    checkRoot i = true :=
  replay_split checked5528_5532 checked5532_5536 i hl hh
private theorem checked5520_5536 (i : Nat) (hl : 5520 ≤ i) (hh : i < 5536) :
    checkRoot i = true :=
  replay_split checked5520_5528 checked5528_5536 i hl hh
private theorem checked5504_5536 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5536) :
    checkRoot i = true :=
  replay_split checked5504_5520 checked5520_5536 i hl hh
private theorem checked5536_5540 (i : Nat) (hl : 5536 ≤ i) (hh : i < 5540) :
    checkRoot i = true :=
  checkBlock_sound (start := 5536) (count := 4) (by decide +kernel) i hl hh
private theorem checked5540_5544 (i : Nat) (hl : 5540 ≤ i) (hh : i < 5544) :
    checkRoot i = true :=
  checkBlock_sound (start := 5540) (count := 4) (by decide +kernel) i hl hh
private theorem checked5536_5544 (i : Nat) (hl : 5536 ≤ i) (hh : i < 5544) :
    checkRoot i = true :=
  replay_split checked5536_5540 checked5540_5544 i hl hh
private theorem checked5544_5548 (i : Nat) (hl : 5544 ≤ i) (hh : i < 5548) :
    checkRoot i = true :=
  checkBlock_sound (start := 5544) (count := 4) (by decide +kernel) i hl hh
private theorem checked5548_5552 (i : Nat) (hl : 5548 ≤ i) (hh : i < 5552) :
    checkRoot i = true :=
  checkBlock_sound (start := 5548) (count := 4) (by decide +kernel) i hl hh
private theorem checked5544_5552 (i : Nat) (hl : 5544 ≤ i) (hh : i < 5552) :
    checkRoot i = true :=
  replay_split checked5544_5548 checked5548_5552 i hl hh
private theorem checked5536_5552 (i : Nat) (hl : 5536 ≤ i) (hh : i < 5552) :
    checkRoot i = true :=
  replay_split checked5536_5544 checked5544_5552 i hl hh
private theorem checked5552_5556 (i : Nat) (hl : 5552 ≤ i) (hh : i < 5556) :
    checkRoot i = true :=
  checkBlock_sound (start := 5552) (count := 4) (by decide +kernel) i hl hh
private theorem checked5556_5560 (i : Nat) (hl : 5556 ≤ i) (hh : i < 5560) :
    checkRoot i = true :=
  checkBlock_sound (start := 5556) (count := 4) (by decide +kernel) i hl hh
private theorem checked5552_5560 (i : Nat) (hl : 5552 ≤ i) (hh : i < 5560) :
    checkRoot i = true :=
  replay_split checked5552_5556 checked5556_5560 i hl hh
private theorem checked5560_5564 (i : Nat) (hl : 5560 ≤ i) (hh : i < 5564) :
    checkRoot i = true :=
  checkBlock_sound (start := 5560) (count := 4) (by decide +kernel) i hl hh
private theorem checked5564_5568 (i : Nat) (hl : 5564 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  checkBlock_sound (start := 5564) (count := 4) (by decide +kernel) i hl hh
private theorem checked5560_5568 (i : Nat) (hl : 5560 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  replay_split checked5560_5564 checked5564_5568 i hl hh
private theorem checked5552_5568 (i : Nat) (hl : 5552 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  replay_split checked5552_5560 checked5560_5568 i hl hh
private theorem checked5536_5568 (i : Nat) (hl : 5536 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  replay_split checked5536_5552 checked5552_5568 i hl hh
private theorem checked5504_5568 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  replay_split checked5504_5536 checked5536_5568 i hl hh
private theorem checked5568_5572 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5572) :
    checkRoot i = true :=
  checkBlock_sound (start := 5568) (count := 4) (by decide +kernel) i hl hh
private theorem checked5572_5576 (i : Nat) (hl : 5572 ≤ i) (hh : i < 5576) :
    checkRoot i = true :=
  checkBlock_sound (start := 5572) (count := 4) (by decide +kernel) i hl hh
private theorem checked5568_5576 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5576) :
    checkRoot i = true :=
  replay_split checked5568_5572 checked5572_5576 i hl hh
private theorem checked5576_5580 (i : Nat) (hl : 5576 ≤ i) (hh : i < 5580) :
    checkRoot i = true :=
  checkBlock_sound (start := 5576) (count := 4) (by decide +kernel) i hl hh
private theorem checked5580_5584 (i : Nat) (hl : 5580 ≤ i) (hh : i < 5584) :
    checkRoot i = true :=
  checkBlock_sound (start := 5580) (count := 4) (by decide +kernel) i hl hh
private theorem checked5576_5584 (i : Nat) (hl : 5576 ≤ i) (hh : i < 5584) :
    checkRoot i = true :=
  replay_split checked5576_5580 checked5580_5584 i hl hh
private theorem checked5568_5584 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5584) :
    checkRoot i = true :=
  replay_split checked5568_5576 checked5576_5584 i hl hh
private theorem checked5584_5588 (i : Nat) (hl : 5584 ≤ i) (hh : i < 5588) :
    checkRoot i = true :=
  checkBlock_sound (start := 5584) (count := 4) (by decide +kernel) i hl hh
private theorem checked5588_5592 (i : Nat) (hl : 5588 ≤ i) (hh : i < 5592) :
    checkRoot i = true :=
  checkBlock_sound (start := 5588) (count := 4) (by decide +kernel) i hl hh
private theorem checked5584_5592 (i : Nat) (hl : 5584 ≤ i) (hh : i < 5592) :
    checkRoot i = true :=
  replay_split checked5584_5588 checked5588_5592 i hl hh
private theorem checked5592_5596 (i : Nat) (hl : 5592 ≤ i) (hh : i < 5596) :
    checkRoot i = true :=
  checkBlock_sound (start := 5592) (count := 4) (by decide +kernel) i hl hh
private theorem checked5596_5600 (i : Nat) (hl : 5596 ≤ i) (hh : i < 5600) :
    checkRoot i = true :=
  checkBlock_sound (start := 5596) (count := 4) (by decide +kernel) i hl hh
private theorem checked5592_5600 (i : Nat) (hl : 5592 ≤ i) (hh : i < 5600) :
    checkRoot i = true :=
  replay_split checked5592_5596 checked5596_5600 i hl hh
private theorem checked5584_5600 (i : Nat) (hl : 5584 ≤ i) (hh : i < 5600) :
    checkRoot i = true :=
  replay_split checked5584_5592 checked5592_5600 i hl hh
private theorem checked5568_5600 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5600) :
    checkRoot i = true :=
  replay_split checked5568_5584 checked5584_5600 i hl hh
private theorem checked5600_5604 (i : Nat) (hl : 5600 ≤ i) (hh : i < 5604) :
    checkRoot i = true :=
  checkBlock_sound (start := 5600) (count := 4) (by decide +kernel) i hl hh
private theorem checked5604_5608 (i : Nat) (hl : 5604 ≤ i) (hh : i < 5608) :
    checkRoot i = true :=
  checkBlock_sound (start := 5604) (count := 4) (by decide +kernel) i hl hh
private theorem checked5600_5608 (i : Nat) (hl : 5600 ≤ i) (hh : i < 5608) :
    checkRoot i = true :=
  replay_split checked5600_5604 checked5604_5608 i hl hh
private theorem checked5608_5612 (i : Nat) (hl : 5608 ≤ i) (hh : i < 5612) :
    checkRoot i = true :=
  checkBlock_sound (start := 5608) (count := 4) (by decide +kernel) i hl hh
private theorem checked5612_5616 (i : Nat) (hl : 5612 ≤ i) (hh : i < 5616) :
    checkRoot i = true :=
  checkBlock_sound (start := 5612) (count := 4) (by decide +kernel) i hl hh
private theorem checked5608_5616 (i : Nat) (hl : 5608 ≤ i) (hh : i < 5616) :
    checkRoot i = true :=
  replay_split checked5608_5612 checked5612_5616 i hl hh
private theorem checked5600_5616 (i : Nat) (hl : 5600 ≤ i) (hh : i < 5616) :
    checkRoot i = true :=
  replay_split checked5600_5608 checked5608_5616 i hl hh
private theorem checked5616_5620 (i : Nat) (hl : 5616 ≤ i) (hh : i < 5620) :
    checkRoot i = true :=
  checkBlock_sound (start := 5616) (count := 4) (by decide +kernel) i hl hh
private theorem checked5620_5624 (i : Nat) (hl : 5620 ≤ i) (hh : i < 5624) :
    checkRoot i = true :=
  checkBlock_sound (start := 5620) (count := 4) (by decide +kernel) i hl hh
private theorem checked5616_5624 (i : Nat) (hl : 5616 ≤ i) (hh : i < 5624) :
    checkRoot i = true :=
  replay_split checked5616_5620 checked5620_5624 i hl hh
private theorem checked5624_5628 (i : Nat) (hl : 5624 ≤ i) (hh : i < 5628) :
    checkRoot i = true :=
  checkBlock_sound (start := 5624) (count := 4) (by decide +kernel) i hl hh
private theorem checked5628_5632 (i : Nat) (hl : 5628 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  checkBlock_sound (start := 5628) (count := 4) (by decide +kernel) i hl hh
private theorem checked5624_5632 (i : Nat) (hl : 5624 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5624_5628 checked5628_5632 i hl hh
private theorem checked5616_5632 (i : Nat) (hl : 5616 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5616_5624 checked5624_5632 i hl hh
private theorem checked5600_5632 (i : Nat) (hl : 5600 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5600_5616 checked5616_5632 i hl hh
private theorem checked5568_5632 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5568_5600 checked5600_5632 i hl hh
private theorem checked5504_5632 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5504_5568 checked5568_5632 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5504 ≤ i)
    (hh : i < 5632) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5504_5632 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5504
