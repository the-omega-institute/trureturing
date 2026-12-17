/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots3328
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 3328. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3328

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 16567), (1, leaf 16557), (3, leaf 16559), (7, leaf 16555), (64, leaf 16568), (128, leaf 16569)],
  branch [(0, leaf 16570), (1, leaf 16571), (17, leaf 16572), (19, leaf 16573), (64, leaf 16574), (128, leaf 16575)],
  branch [(0, leaf 16576), (1, leaf 16577), (3, leaf 16578), (7, leaf 16579), (15, leaf 16580), (28, leaf 16401), (29, leaf 16400), (31, leaf 16581), (63, leaf 16405), (127, leaf 16582), (255, leaf 16583)],
  branch [(0, leaf 16584), (1, leaf 16388), (3, leaf 16585), (7, leaf 16586), (15, leaf 16386), (16, leaf 16587)],
  branch [(0, leaf 16447), (1, leaf 16388), (3, leaf 16588), (7, leaf 16448), (15, leaf 16386), (128, leaf 16449)],
  branch [(0, leaf 16589), (1, leaf 16590), (3, leaf 16591), (7, leaf 16592), (64, leaf 16593), (128, leaf 16594)],
  branch [(0, leaf 16595), (1, leaf 16596), (2, leaf 16597), (3, leaf 16598), (5, leaf 16599), (6, leaf 16600), (7, leaf 16601), (11, leaf 16602), (13, leaf 16603), (14, leaf 16604), (15, leaf 16605), (23, leaf 16606), (31, leaf 16607), (55, leaf 16608), (63, leaf 16609), (119, leaf 16610), (127, leaf 16611), (247, leaf 16612), (255, branch [(0, leaf 16274), (1, leaf 16275), (3, leaf 16276), (7, leaf 16277), (15, leaf 16278)])],
  branch [(0, leaf 16612), (8, leaf 16613), (9, leaf 16614), (10, leaf 16615), (11, leaf 16616), (15, leaf 16617), (31, leaf 16618)],
  branch [(0, leaf 16619), (1, leaf 16620), (2, leaf 16621), (3, leaf 16622), (5, leaf 16623), (6, leaf 16624), (7, leaf 16625), (11, leaf 16602), (13, leaf 16626), (14, leaf 16627), (15, leaf 16628), (23, leaf 16629), (31, leaf 16630), (55, leaf 16631), (63, leaf 16632), (119, leaf 16633), (127, leaf 16634), (247, leaf 16635), (255, leaf 16636)],
  branch [(0, leaf 16637), (1, leaf 16638), (2, leaf 16639), (3, leaf 16640), (5, leaf 16641), (6, leaf 16642), (7, leaf 16643), (11, leaf 16644), (13, leaf 16603), (14, leaf 16645), (15, leaf 16646), (23, leaf 16647), (31, leaf 16648), (55, leaf 16649), (63, leaf 16650), (119, leaf 16651), (127, leaf 16634), (247, leaf 16652), (255, leaf 16636)],
  branch [(0, leaf 16653), (1, leaf 16654), (2, leaf 16655), (3, leaf 16656), (7, leaf 16657), (15, leaf 16658), (31, leaf 16659)],
  branch [(0, leaf 16660), (1, leaf 16661), (2, leaf 16662), (3, leaf 16616), (7, leaf 16663), (15, leaf 16664), (31, leaf 16618)],
  branch [(0, leaf 16665), (1, leaf 16666), (2, leaf 16667), (3, leaf 16668), (5, leaf 16669), (6, leaf 16670), (7, leaf 16671), (11, leaf 16602), (13, leaf 16603), (14, leaf 16604), (15, leaf 16672), (23, leaf 16673), (31, leaf 16674), (55, leaf 16675), (63, leaf 16676), (119, leaf 16677), (127, leaf 16634), (247, leaf 16678), (255, leaf 16636)],
  branch [(0, leaf 16679), (1, leaf 16614), (2, leaf 16615), (3, leaf 16680), (7, leaf 16681), (15, leaf 16682)],
  branch [(0, leaf 16683), (1, leaf 16684), (2, leaf 16655), (3, leaf 16685), (7, leaf 16686), (15, leaf 16682)],
  branch [(0, leaf 16619), (1, leaf 16620), (2, leaf 16621), (3, leaf 16622), (5, leaf 16623), (6, leaf 16624), (7, leaf 16625), (11, leaf 16602), (13, leaf 16626), (14, leaf 16627), (15, leaf 16628), (23, leaf 16629), (31, leaf 16630), (55, leaf 16631), (63, leaf 16632), (119, leaf 16633), (127, leaf 16634), (247, leaf 16635), (255, leaf 16636)],
  branch [(0, leaf 16687), (1, leaf 16688), (2, leaf 16689), (3, leaf 16690), (5, leaf 16691), (6, leaf 16692), (7, leaf 16693), (11, leaf 16694), (13, leaf 16695), (14, leaf 16696), (15, leaf 16697), (23, leaf 16698), (31, leaf 16699), (55, leaf 16700), (63, leaf 16701), (119, leaf 16702), (127, leaf 16703), (247, leaf 16704), (255, leaf 16705)],
  branch [(0, leaf 16706), (1, leaf 16684), (2, leaf 16707), (3, leaf 16680), (7, leaf 16708), (15, leaf 16682)],
  branch [(0, leaf 16709), (1, leaf 16710), (2, leaf 16711), (3, leaf 16712), (5, leaf 16713), (6, leaf 16714), (7, leaf 16715), (11, leaf 16602), (13, leaf 16603), (14, leaf 16604), (15, leaf 16672), (23, leaf 16716), (31, leaf 16674), (55, leaf 16717), (63, leaf 16676), (119, leaf 16718), (127, leaf 16634), (247, leaf 16719), (255, leaf 16636)],
  branch [(0, leaf 16720), (1, leaf 16614), (2, leaf 16615), (3, leaf 16721), (7, leaf 16681), (15, leaf 16682)],
  branch [(0, leaf 16722), (1, leaf 16654), (2, leaf 16723), (3, leaf 16656), (7, leaf 16657), (15, leaf 16724)],
  branch [(0, leaf 16725), (1, leaf 16726), (3, leaf 16721), (7, leaf 16727), (15, leaf 16682), (128, leaf 16728)],
  branch [(0, leaf 16729), (1, leaf 16730), (3, leaf 16731), (7, leaf 16732), (23, leaf 16733), (55, leaf 16734), (119, leaf 16735), (128, leaf 16736), (129, leaf 16737), (131, leaf 16738), (135, leaf 16739), (151, leaf 16740), (183, leaf 16741), (247, branch [(0, leaf 16279), (1, leaf 16280), (2, leaf 16281)]), (255, leaf 16636)],
  branch [(0, leaf 16735), (128, branch [(0, leaf 16282), (1, leaf 16283), (3, leaf 16284), (7, leaf 16285), (15, leaf 16286)]), (129, branch [(0, leaf 16287), (1, leaf 16288), (3, leaf 16289), (7, leaf 16290), (15, leaf 16291)]), (130, branch [(0, leaf 16292), (1, leaf 16293), (3, leaf 16294), (7, leaf 16295), (15, leaf 16296)]), (131, branch [(0, leaf 16297), (1, leaf 16288), (3, leaf 16298), (7, leaf 16299), (15, leaf 16291)]), (132, branch [(0, leaf 16300), (1, leaf 16301), (3, leaf 16302), (7, leaf 16303), (15, leaf 16304)]), (133, branch [(0, leaf 16287), (1, leaf 16305), (3, leaf 16289), (7, leaf 16290), (15, leaf 16291)]), (134, branch [(0, leaf 16306), (1, leaf 16293), (3, leaf 16294), (7, leaf 16295), (15, leaf 16296)]), (135, branch [(0, leaf 16307), (1, leaf 16305), (3, leaf 16298), (7, leaf 16308), (15, leaf 16291)]), (136, leaf 16742), (144, branch [(0, leaf 16309), (1, leaf 16310)]), (145, leaf 16743), (146, leaf 16744), (148, branch [(0, leaf 16300), (1, leaf 16311)]), (160, branch [(0, leaf 16312), (1, leaf 16313)]), (161, leaf 16745), (162, branch [(0, leaf 16292), (1, leaf 16314)]), (164, leaf 16746), (176, branch [(0, leaf 16309), (1, leaf 16315)]), (192, branch [(0, leaf 16316), (1, leaf 16317), (3, leaf 16318)]), (193, branch [(0, leaf 16287), (1, leaf 16319), (3, leaf 16318)]), (194, leaf 16747), (196, leaf 16748), (208, branch [(0, leaf 16309), (1, leaf 16320)]), (224, branch [(0, leaf 16312), (1, leaf 16321)]), (240, branch [(0, leaf 16309), (1, leaf 16315)])],
  branch [(0, leaf 16749), (1, leaf 16750), (2, leaf 16751), (3, leaf 16752), (7, leaf 16753), (15, leaf 16754), (31, leaf 16755)],
  branch [(0, leaf 16756), (1, leaf 16757), (2, leaf 16758), (3, leaf 16759), (7, leaf 16760), (15, leaf 16761), (31, leaf 16762)],
  branch [(0, leaf 16763), (1, leaf 16764), (2, leaf 16765), (3, leaf 16766), (7, leaf 16767), (15, leaf 16768), (31, leaf 16755)],
  branch [(0, leaf 16769), (1, leaf 16770), (2, leaf 16771), (3, leaf 16772), (7, leaf 16773), (15, leaf 16774), (31, leaf 16775), (63, leaf 16776), (127, leaf 16777), (255, leaf 16778)],
  branch [(0, leaf 16779), (1, leaf 16757), (2, leaf 16765), (3, leaf 16780), (7, leaf 16781), (15, leaf 16782)],
  branch [(0, leaf 16749), (1, leaf 16750), (2, leaf 16751), (3, leaf 16752), (7, leaf 16753), (15, leaf 16754), (31, leaf 16755)],
  branch [(0, leaf 16769), (1, leaf 16783), (2, leaf 16771), (3, leaf 16759), (7, leaf 16784), (15, leaf 16785)],
  branch [(0, leaf 16786), (1, leaf 16787), (2, leaf 16788), (3, leaf 16789), (7, leaf 16790), (15, leaf 16791), (31, leaf 16792), (63, leaf 16793), (127, leaf 16794), (255, leaf 16795)],
  branch [(0, leaf 16796), (1, leaf 16783), (2, leaf 16765), (3, leaf 16766), (7, leaf 16797)],
  branch [(0, leaf 16798), (1, leaf 16799), (2, leaf 16800), (3, leaf 16801), (7, leaf 16802), (15, leaf 16803), (31, leaf 16804)],
  branch [(0, leaf 16749), (1, leaf 16787), (2, leaf 16751), (3, leaf 16789), (7, leaf 16805)],
  branch [(0, leaf 16796), (1, leaf 16783), (2, leaf 16765), (3, leaf 16780), (7, leaf 16781), (15, leaf 16806), (31, leaf 16807), (63, leaf 16808), (127, leaf 16809), (255, leaf 16810)],
  branch [(0, leaf 16798), (1, leaf 16811), (2, leaf 16800), (3, leaf 16812), (7, leaf 16813), (15, leaf 16814)],
  branch [(0, leaf 16749), (1, leaf 16787), (2, leaf 16751), (3, leaf 16789), (7, leaf 16790), (15, leaf 16815)],
  branch [(0, leaf 16749), (1, leaf 16816), (2, leaf 16817), (3, leaf 16818), (7, leaf 16819), (15, leaf 16820), (31, leaf 16821)],
  branch [(0, leaf 16796), (1, leaf 16783), (2, leaf 16765), (3, leaf 16766), (7, leaf 16822), (15, leaf 16823)],
  branch [(0, leaf 16749), (1, leaf 16787), (2, leaf 16751), (3, leaf 16789), (7, leaf 16790), (15, leaf 16791), (31, leaf 16792), (63, leaf 16793), (127, leaf 16794), (255, leaf 16795)],
  branch [(0, leaf 16749), (1, leaf 16824), (2, leaf 16825), (3, leaf 16826), (7, leaf 16827), (15, leaf 16828), (31, leaf 16829), (63, leaf 16830), (127, leaf 16831), (255, branch [(0, leaf 16322), (1, leaf 16323)])],
  branch [(0, leaf 16832), (1, leaf 16764), (2, leaf 16833), (3, leaf 16834), (7, leaf 16760), (15, leaf 16835), (31, leaf 16804)],
  branch [(0, leaf 16836), (1, leaf 16837), (2, leaf 16758), (3, leaf 16838), (7, leaf 16839), (15, leaf 16840)],
  branch [(0, leaf 16841), (1, leaf 16842), (2, leaf 16765), (3, leaf 16780), (7, leaf 16843)],
  branch [(0, leaf 16756), (1, leaf 16844), (2, leaf 16758), (3, leaf 16845), (7, leaf 16846), (15, leaf 16847), (31, leaf 16848), (63, leaf 16849), (127, leaf 16794), (255, leaf 16795)],
  branch [(0, leaf 16850), (1, leaf 16783), (2, leaf 16771), (3, leaf 16834), (7, leaf 16797)],
  branch [(0, leaf 16763), (1, leaf 16851), (2, leaf 16765), (3, leaf 16852), (7, leaf 16805)],
  branch [(0, leaf 16853), (1, leaf 16787), (2, leaf 16854), (3, leaf 16789), (7, leaf 16805)],
  branch [(0, leaf 16769), (1, leaf 16770), (2, leaf 16771), (3, leaf 16772), (7, leaf 16773), (15, leaf 16814)],
  branch [(0, leaf 16779), (1, leaf 16851), (2, leaf 16765), (3, leaf 16852), (7, leaf 16855), (15, leaf 16815)],
  branch [(0, leaf 16786), (1, leaf 16811), (2, leaf 16788), (3, leaf 16812), (7, leaf 16813), (15, leaf 16840)],
  branch [(0, leaf 16796), (1, leaf 16783), (2, leaf 16765), (3, leaf 16780), (7, leaf 16843)],
  branch [(0, leaf 16798), (1, leaf 16811), (2, leaf 16800), (3, leaf 16812), (7, leaf 16856)],
  branch [(0, leaf 16749), (1, leaf 16787), (2, leaf 16751), (3, leaf 16789), (7, leaf 16805)],
  branch [(0, leaf 16769), (1, leaf 16783), (2, leaf 16771), (3, leaf 16759), (7, leaf 16784), (15, leaf 16785)],
  branch [(0, leaf 16779), (1, leaf 16851), (2, leaf 16765), (3, leaf 16852), (7, leaf 16855), (15, leaf 16857), (31, leaf 16858), (63, leaf 16859), (127, leaf 16794), (255, leaf 16795)],
  branch [(0, leaf 16786), (1, leaf 16787), (2, leaf 16788), (3, leaf 16789), (7, leaf 16790), (15, leaf 16791), (31, leaf 16792), (63, leaf 16793), (127, leaf 16794), (255, leaf 16795)],
  branch [(0, leaf 16749), (1, leaf 16787), (2, leaf 16751), (3, leaf 16789), (7, leaf 16805)],
  branch [(0, leaf 16796), (1, leaf 16783), (2, leaf 16765), (3, leaf 16780), (7, leaf 16781), (15, leaf 16860)],
  branch [(0, leaf 16749), (1, leaf 16787), (2, leaf 16751), (3, leaf 16789), (7, leaf 16790), (15, leaf 16815)],
  branch [(0, leaf 16861), (1, leaf 16862), (2, leaf 16863), (3, leaf 16864), (7, leaf 16856)],
  branch [(0, leaf 16865), (1, leaf 16866), (2, leaf 16833), (3, leaf 16867), (7, leaf 16805)],
  branch [(0, leaf 16868), (1, leaf 16837), (2, leaf 16758), (3, leaf 16838), (7, leaf 16839), (15, leaf 16840)],
  branch [(0, leaf 16869), (1, leaf 16770), (2, leaf 16771), (3, leaf 16772), (7, leaf 16856)],
  branch [(0, leaf 16870), (1, leaf 16851), (2, leaf 16765), (3, leaf 16852), (7, leaf 16805)],
  branch [(0, leaf 16871), (1, leaf 16811), (2, leaf 16872), (3, leaf 16812), (7, leaf 16856)],
  branch [(0, leaf 16756), (1, leaf 16844), (2, leaf 16758), (3, leaf 16845), (7, leaf 16846), (15, leaf 16847), (31, leaf 16848), (63, leaf 16849), (127, leaf 16794), (255, leaf 16795)],
  branch [(0, leaf 16763), (1, leaf 16851), (2, leaf 16765), (3, leaf 16852), (7, leaf 16805)],
  branch [(0, leaf 16769), (1, leaf 16770), (2, leaf 16771), (3, leaf 16772), (7, leaf 16773), (15, leaf 16814)],
  branch [(0, leaf 16779), (1, leaf 16851), (2, leaf 16765), (3, leaf 16852), (7, leaf 16855), (15, leaf 16815)],
  branch [(0, leaf 16786), (1, leaf 16811), (2, leaf 16788), (3, leaf 16812), (7, leaf 16813), (15, leaf 16840)],
  branch [(0, leaf 16749), (1, leaf 16787), (2, leaf 16751), (3, leaf 16789), (7, leaf 16805)],
  branch [(0, leaf 16873), (1, leaf 16874), (3, leaf 16875), (7, leaf 16856), (128, leaf 16876)],
  branch [(0, leaf 16877), (1, leaf 16866), (3, leaf 16867), (7, leaf 16805), (128, leaf 16878)],
  branch [(0, leaf 16879), (1, leaf 16837), (3, leaf 16838), (7, leaf 16839), (15, leaf 16840), (128, leaf 16880)],
  branch [(0, leaf 16881), (1, leaf 16851), (3, leaf 16852), (7, leaf 16805), (128, leaf 16882)],
  branch [(0, leaf 16883), (128, branch [(0, leaf 16324), (1, leaf 16325), (3, leaf 16326), (7, leaf 16327)]), (129, leaf 16778), (130, leaf 16810), (132, leaf 16884), (136, leaf 16885), (144, branch [(0, leaf 16328), (1, leaf 16329)]), (160, branch [(0, leaf 16330), (1, leaf 16331)]), (176, branch [(0, leaf 16328), (1, leaf 16329)]), (192, branch [(0, leaf 16332), (1, leaf 16325), (3, leaf 16333)]), (208, branch [(0, leaf 16328), (1, leaf 16329)]), (224, branch [(0, leaf 16330), (1, leaf 16331)]), (240, branch [(0, leaf 16328), (1, leaf 16329)])],
  branch [(0, leaf 16886), (1, leaf 16887), (2, leaf 16888), (3, leaf 16889), (7, leaf 16890), (15, leaf 16891)],
  branch [(0, leaf 16892), (1, leaf 16893), (2, leaf 16894), (3, leaf 16895), (5, leaf 16896), (6, leaf 16897), (7, leaf 16898), (11, leaf 16899), (13, leaf 16900), (14, leaf 16901), (15, leaf 16902), (23, leaf 16903), (31, leaf 16904), (55, leaf 16905), (63, leaf 16906), (119, leaf 16907), (127, leaf 16908), (247, leaf 16909), (255, leaf 16910)],
  branch [(0, leaf 16911), (1, leaf 16912), (2, leaf 16913), (3, leaf 16914), (5, leaf 16915), (6, leaf 16916), (7, leaf 16917), (11, leaf 16918), (13, leaf 16919), (14, leaf 16920), (15, leaf 16921), (23, leaf 16922), (31, leaf 16923), (55, leaf 16924), (63, leaf 16925), (119, leaf 16926), (127, leaf 16927), (247, leaf 16928), (255, leaf 16929)],
  branch [(0, leaf 16930), (1, leaf 16931), (2, leaf 16932), (3, leaf 16933), (7, leaf 16934), (15, leaf 16935)],
  branch [(0, leaf 16936), (1, leaf 16937), (2, leaf 16938), (3, leaf 16939), (5, leaf 16940), (6, leaf 16941), (7, leaf 16942), (11, leaf 16899), (13, leaf 16943), (14, leaf 16944), (15, leaf 16945), (31, leaf 16946), (63, leaf 16947), (71, leaf 16948), (127, leaf 16949), (199, leaf 16950), (255, leaf 16951)],
  branch [(0, leaf 16892), (1, leaf 16952), (2, leaf 16894), (3, leaf 16953), (5, leaf 16954), (6, leaf 16897), (7, leaf 16898), (13, leaf 16900), (14, leaf 16901), (15, leaf 16902), (19, leaf 16955), (23, leaf 16905), (31, leaf 16904), (63, leaf 16906), (83, leaf 16956), (87, leaf 16907), (127, leaf 16908), (211, leaf 16957), (215, leaf 16909), (255, leaf 16910)],
  branch [(0, leaf 16958), (1, leaf 16959), (2, leaf 16960), (3, leaf 16961), (5, leaf 16940), (6, leaf 16962), (7, leaf 16963), (11, leaf 16964), (13, leaf 16943), (14, leaf 16965), (15, leaf 16966), (23, leaf 16967), (31, leaf 16968), (55, leaf 16969), (63, leaf 16970), (119, leaf 16971), (127, leaf 16908), (247, leaf 16972), (255, leaf 16910)],
  branch [(0, leaf 16706), (1, leaf 16973), (2, leaf 16888), (3, leaf 16974), (7, leaf 16975), (15, leaf 16935)],
  branch [(0, leaf 16976), (1, leaf 16977), (2, leaf 16978), (3, leaf 16895), (5, leaf 16979), (6, leaf 16980), (7, leaf 16981), (11, leaf 16899), (13, leaf 16943), (14, leaf 16944), (15, leaf 16982), (31, leaf 16983), (63, leaf 16984), (71, leaf 16985), (127, leaf 16908), (199, leaf 16986), (255, leaf 16910)],
  branch [(0, leaf 16987), (1, leaf 16931), (2, leaf 16988), (3, leaf 16989), (7, leaf 16990), (15, leaf 16935)],
  branch [(0, leaf 16722), (1, leaf 16887), (2, leaf 16991), (3, leaf 16889), (7, leaf 16890), (15, leaf 16891)],
  branch [(0, leaf 16992), (1, leaf 16993), (2, leaf 16994), (3, leaf 16995), (7, leaf 16996), (15, leaf 16997)],
  branch [(0, leaf 16998), (1, leaf 16959), (2, leaf 16999), (3, leaf 17000), (5, leaf 16940), (6, leaf 17001), (7, leaf 17002), (13, leaf 16943), (14, leaf 16944), (15, leaf 16982), (27, leaf 16899), (31, leaf 16983), (63, leaf 16984), (71, leaf 17003), (127, leaf 16908), (199, leaf 17004), (255, leaf 16910)],
  branch [(0, leaf 17005), (1, leaf 16931), (2, leaf 16988), (3, leaf 16974), (7, leaf 16990), (15, leaf 16935)],
  branch [(0, leaf 16683), (1, leaf 16973), (2, leaf 16932), (3, leaf 16933), (7, leaf 16934), (15, leaf 16935)],
  branch [(0, leaf 17006), (1, leaf 17007), (3, leaf 16989), (7, leaf 17008), (15, leaf 16935), (128, leaf 17009)],
  branch [(0, leaf 17010), (1, leaf 16973), (3, leaf 16974), (7, leaf 16975), (15, leaf 16935), (128, leaf 17011)],
  branch [(0, leaf 17012), (1, leaf 17013), (3, leaf 16956), (7, leaf 17014), (23, leaf 17015), (55, leaf 17016), (119, leaf 17017), (128, leaf 17018), (129, leaf 17019), (131, leaf 16957), (135, leaf 17020), (151, leaf 17021), (183, leaf 17022), (247, branch [(0, leaf 16334), (1, leaf 16335), (16, leaf 16336)]), (255, leaf 16910)],
  branch [(0, leaf 17017), (128, branch [(0, leaf 16337), (1, leaf 16338), (3, leaf 16339), (7, leaf 16340), (15, leaf 16341)]), (129, branch [(0, leaf 16342), (1, leaf 16343), (3, leaf 16344), (7, leaf 16345), (15, leaf 16346)]), (130, branch [(0, leaf 16347), (1, leaf 16348), (3, leaf 16349), (7, leaf 16350), (15, leaf 16351)]), (131, branch [(0, leaf 16352), (1, leaf 16343), (3, leaf 16353), (7, leaf 16354), (15, leaf 16346)]), (132, branch [(0, leaf 16355), (1, leaf 16356), (3, leaf 16357), (7, leaf 16358), (15, leaf 16359)]), (133, branch [(0, leaf 16342), (1, leaf 16360), (3, leaf 16344), (7, leaf 16345), (15, leaf 16346)]), (134, branch [(0, leaf 16361), (1, leaf 16348), (3, leaf 16349), (7, leaf 16350), (15, leaf 16351)]), (135, branch [(0, leaf 16362), (1, leaf 16360), (3, leaf 16353), (7, leaf 16363), (15, leaf 16346)]), (136, leaf 17023), (144, branch [(0, leaf 16364), (1, leaf 16365)]), (145, leaf 17024), (146, leaf 17025), (148, branch [(0, leaf 16355), (1, leaf 16366)]), (160, branch [(0, leaf 16367), (1, leaf 16368)]), (161, leaf 17026), (162, branch [(0, leaf 16347), (1, leaf 16369)]), (164, leaf 17027), (176, branch [(0, leaf 16364), (1, leaf 16370)]), (192, branch [(0, leaf 16371), (1, leaf 16372), (3, leaf 16373)]), (193, leaf 17028), (194, leaf 17029), (196, leaf 17030), (208, branch [(0, leaf 16364), (1, leaf 16374)]), (224, branch [(0, leaf 16367), (1, leaf 16375)]), (240, branch [(0, leaf 16364), (1, leaf 16370)])],
  branch [(0, leaf 17031), (1, leaf 17032), (2, leaf 17033), (3, leaf 16759), (7, leaf 17034), (15, leaf 17035), (31, leaf 17036)],
  branch [(0, leaf 16850), (1, leaf 17037), (2, leaf 16771), (3, leaf 17038), (7, leaf 17039), (15, leaf 17040), (31, leaf 17041)],
  branch [(0, leaf 17042), (1, leaf 17032), (2, leaf 17043), (3, leaf 17044), (7, leaf 17045), (15, leaf 16782)],
  branch [(0, leaf 17046), (1, leaf 17047), (2, leaf 17048), (3, leaf 17049), (7, leaf 17050), (15, leaf 16840)],
  branch [(0, leaf 17051), (1, leaf 17037), (2, leaf 17043), (3, leaf 17044), (7, leaf 17045), (15, leaf 17052)],
  branch [(0, leaf 17053), (1, leaf 17054), (2, leaf 17055), (3, leaf 17056), (7, leaf 16657), (15, leaf 16658), (31, leaf 17057)],
  branch [(0, leaf 17058), (1, leaf 17059), (2, leaf 17060), (3, leaf 17038), (7, leaf 17034), (15, leaf 17061), (31, leaf 17041)],
  branch [(0, leaf 17062), (1, leaf 17063), (2, leaf 17033), (3, leaf 17064), (7, leaf 17065), (15, leaf 16840)],
  branch [(0, leaf 17066), (1, leaf 17067), (2, leaf 16771), (3, leaf 17068)],
  branch [(0, leaf 17069), (1, leaf 17070), (2, leaf 17043), (3, leaf 17071)],
  branch [(0, leaf 17072), (1, leaf 17047), (2, leaf 17073), (3, leaf 17068)],
  branch [(0, leaf 16769), (1, leaf 17067), (2, leaf 16771), (3, leaf 17074), (7, leaf 17075), (15, leaf 17076)],
  branch [(0, leaf 17046), (1, leaf 17047), (2, leaf 17048), (3, leaf 17049), (7, leaf 17050), (15, leaf 16840)],
  branch [(0, leaf 17051), (1, leaf 17037), (2, leaf 17043), (3, leaf 17071)],
  branch [(0, leaf 16798), (1, leaf 17047), (2, leaf 16800), (3, leaf 17068)],
  branch [(0, leaf 17077), (1, leaf 17078), (2, leaf 17079), (3, leaf 17080), (7, leaf 17081), (15, leaf 17082)],
  branch [(0, leaf 17046), (1, leaf 17047), (2, leaf 17048), (3, leaf 17049), (7, leaf 17050), (15, leaf 16840)],
  branch [(0, leaf 17083), (1, leaf 17084), (2, leaf 16863), (3, leaf 17068)],
  branch [(0, leaf 17085), (1, leaf 17063), (2, leaf 17033), (3, leaf 17064), (7, leaf 17065), (15, leaf 16840)],
  branch [(0, leaf 17086), (1, leaf 17067), (2, leaf 16771), (3, leaf 17068)],
  branch [(0, leaf 17087), (1, leaf 17047), (2, leaf 16872), (3, leaf 17068)],
  branch [(0, leaf 17058), (1, leaf 17088), (2, leaf 17060), (3, leaf 17089), (7, leaf 17090), (15, leaf 17082)],
  branch [(0, leaf 17062), (1, leaf 17063), (2, leaf 17033), (3, leaf 17064), (7, leaf 17065), (15, leaf 16840)],
  branch [(0, leaf 17066), (1, leaf 17067), (2, leaf 16771), (3, leaf 17068)],
  branch [(0, leaf 17069), (1, leaf 17091), (2, leaf 17043), (3, leaf 17092), (7, leaf 17093), (15, leaf 17094)],
  branch [(0, leaf 17072), (1, leaf 17047), (2, leaf 17073), (3, leaf 17068)],
  branch [(0, leaf 16769), (1, leaf 17067), (2, leaf 16771), (3, leaf 17074), (7, leaf 17075), (15, leaf 17076)],
  branch [(0, leaf 17046), (1, leaf 17047), (2, leaf 17048), (3, leaf 17049), (7, leaf 17050), (15, leaf 16840)],
  branch [(0, leaf 17051), (1, leaf 17091), (2, leaf 17043), (3, leaf 17092), (7, leaf 17093), (15, leaf 17095)],
  branch [(0, leaf 16798), (1, leaf 17047), (2, leaf 16800), (3, leaf 17068)],
  branch [(0, leaf 17096), (1, leaf 16874), (3, leaf 17068), (128, leaf 17097)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 3328) (leaf 0))

private theorem checked3328_3332 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3332) :
    checkRoot i = true :=
  checkBlock_sound (start := 3328) (count := 4) (by decide +kernel) i hl hh
private theorem checked3332_3336 (i : Nat) (hl : 3332 ≤ i) (hh : i < 3336) :
    checkRoot i = true :=
  checkBlock_sound (start := 3332) (count := 4) (by decide +kernel) i hl hh
private theorem checked3328_3336 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3336) :
    checkRoot i = true :=
  replay_split checked3328_3332 checked3332_3336 i hl hh
private theorem checked3336_3340 (i : Nat) (hl : 3336 ≤ i) (hh : i < 3340) :
    checkRoot i = true :=
  checkBlock_sound (start := 3336) (count := 4) (by decide +kernel) i hl hh
private theorem checked3340_3344 (i : Nat) (hl : 3340 ≤ i) (hh : i < 3344) :
    checkRoot i = true :=
  checkBlock_sound (start := 3340) (count := 4) (by decide +kernel) i hl hh
private theorem checked3336_3344 (i : Nat) (hl : 3336 ≤ i) (hh : i < 3344) :
    checkRoot i = true :=
  replay_split checked3336_3340 checked3340_3344 i hl hh
private theorem checked3328_3344 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3344) :
    checkRoot i = true :=
  replay_split checked3328_3336 checked3336_3344 i hl hh
private theorem checked3344_3348 (i : Nat) (hl : 3344 ≤ i) (hh : i < 3348) :
    checkRoot i = true :=
  checkBlock_sound (start := 3344) (count := 4) (by decide +kernel) i hl hh
private theorem checked3348_3352 (i : Nat) (hl : 3348 ≤ i) (hh : i < 3352) :
    checkRoot i = true :=
  checkBlock_sound (start := 3348) (count := 4) (by decide +kernel) i hl hh
private theorem checked3344_3352 (i : Nat) (hl : 3344 ≤ i) (hh : i < 3352) :
    checkRoot i = true :=
  replay_split checked3344_3348 checked3348_3352 i hl hh
private theorem checked3352_3356 (i : Nat) (hl : 3352 ≤ i) (hh : i < 3356) :
    checkRoot i = true :=
  checkBlock_sound (start := 3352) (count := 4) (by decide +kernel) i hl hh
private theorem checked3356_3360 (i : Nat) (hl : 3356 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  checkBlock_sound (start := 3356) (count := 4) (by decide +kernel) i hl hh
private theorem checked3352_3360 (i : Nat) (hl : 3352 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  replay_split checked3352_3356 checked3356_3360 i hl hh
private theorem checked3344_3360 (i : Nat) (hl : 3344 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  replay_split checked3344_3352 checked3352_3360 i hl hh
private theorem checked3328_3360 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  replay_split checked3328_3344 checked3344_3360 i hl hh
private theorem checked3360_3364 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3364) :
    checkRoot i = true :=
  checkBlock_sound (start := 3360) (count := 4) (by decide +kernel) i hl hh
private theorem checked3364_3368 (i : Nat) (hl : 3364 ≤ i) (hh : i < 3368) :
    checkRoot i = true :=
  checkBlock_sound (start := 3364) (count := 4) (by decide +kernel) i hl hh
private theorem checked3360_3368 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3368) :
    checkRoot i = true :=
  replay_split checked3360_3364 checked3364_3368 i hl hh
private theorem checked3368_3372 (i : Nat) (hl : 3368 ≤ i) (hh : i < 3372) :
    checkRoot i = true :=
  checkBlock_sound (start := 3368) (count := 4) (by decide +kernel) i hl hh
private theorem checked3372_3376 (i : Nat) (hl : 3372 ≤ i) (hh : i < 3376) :
    checkRoot i = true :=
  checkBlock_sound (start := 3372) (count := 4) (by decide +kernel) i hl hh
private theorem checked3368_3376 (i : Nat) (hl : 3368 ≤ i) (hh : i < 3376) :
    checkRoot i = true :=
  replay_split checked3368_3372 checked3372_3376 i hl hh
private theorem checked3360_3376 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3376) :
    checkRoot i = true :=
  replay_split checked3360_3368 checked3368_3376 i hl hh
private theorem checked3376_3380 (i : Nat) (hl : 3376 ≤ i) (hh : i < 3380) :
    checkRoot i = true :=
  checkBlock_sound (start := 3376) (count := 4) (by decide +kernel) i hl hh
private theorem checked3380_3384 (i : Nat) (hl : 3380 ≤ i) (hh : i < 3384) :
    checkRoot i = true :=
  checkBlock_sound (start := 3380) (count := 4) (by decide +kernel) i hl hh
private theorem checked3376_3384 (i : Nat) (hl : 3376 ≤ i) (hh : i < 3384) :
    checkRoot i = true :=
  replay_split checked3376_3380 checked3380_3384 i hl hh
private theorem checked3384_3388 (i : Nat) (hl : 3384 ≤ i) (hh : i < 3388) :
    checkRoot i = true :=
  checkBlock_sound (start := 3384) (count := 4) (by decide +kernel) i hl hh
private theorem checked3388_3392 (i : Nat) (hl : 3388 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  checkBlock_sound (start := 3388) (count := 4) (by decide +kernel) i hl hh
private theorem checked3384_3392 (i : Nat) (hl : 3384 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3384_3388 checked3388_3392 i hl hh
private theorem checked3376_3392 (i : Nat) (hl : 3376 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3376_3384 checked3384_3392 i hl hh
private theorem checked3360_3392 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3360_3376 checked3376_3392 i hl hh
private theorem checked3328_3392 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3328_3360 checked3360_3392 i hl hh
private theorem checked3392_3396 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3396) :
    checkRoot i = true :=
  checkBlock_sound (start := 3392) (count := 4) (by decide +kernel) i hl hh
private theorem checked3396_3400 (i : Nat) (hl : 3396 ≤ i) (hh : i < 3400) :
    checkRoot i = true :=
  checkBlock_sound (start := 3396) (count := 4) (by decide +kernel) i hl hh
private theorem checked3392_3400 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3400) :
    checkRoot i = true :=
  replay_split checked3392_3396 checked3396_3400 i hl hh
private theorem checked3400_3404 (i : Nat) (hl : 3400 ≤ i) (hh : i < 3404) :
    checkRoot i = true :=
  checkBlock_sound (start := 3400) (count := 4) (by decide +kernel) i hl hh
private theorem checked3404_3408 (i : Nat) (hl : 3404 ≤ i) (hh : i < 3408) :
    checkRoot i = true :=
  checkBlock_sound (start := 3404) (count := 4) (by decide +kernel) i hl hh
private theorem checked3400_3408 (i : Nat) (hl : 3400 ≤ i) (hh : i < 3408) :
    checkRoot i = true :=
  replay_split checked3400_3404 checked3404_3408 i hl hh
private theorem checked3392_3408 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3408) :
    checkRoot i = true :=
  replay_split checked3392_3400 checked3400_3408 i hl hh
private theorem checked3408_3412 (i : Nat) (hl : 3408 ≤ i) (hh : i < 3412) :
    checkRoot i = true :=
  checkBlock_sound (start := 3408) (count := 4) (by decide +kernel) i hl hh
private theorem checked3412_3416 (i : Nat) (hl : 3412 ≤ i) (hh : i < 3416) :
    checkRoot i = true :=
  checkBlock_sound (start := 3412) (count := 4) (by decide +kernel) i hl hh
private theorem checked3408_3416 (i : Nat) (hl : 3408 ≤ i) (hh : i < 3416) :
    checkRoot i = true :=
  replay_split checked3408_3412 checked3412_3416 i hl hh
private theorem checked3416_3420 (i : Nat) (hl : 3416 ≤ i) (hh : i < 3420) :
    checkRoot i = true :=
  checkBlock_sound (start := 3416) (count := 4) (by decide +kernel) i hl hh
private theorem checked3420_3424 (i : Nat) (hl : 3420 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  checkBlock_sound (start := 3420) (count := 4) (by decide +kernel) i hl hh
private theorem checked3416_3424 (i : Nat) (hl : 3416 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  replay_split checked3416_3420 checked3420_3424 i hl hh
private theorem checked3408_3424 (i : Nat) (hl : 3408 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  replay_split checked3408_3416 checked3416_3424 i hl hh
private theorem checked3392_3424 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  replay_split checked3392_3408 checked3408_3424 i hl hh
private theorem checked3424_3428 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3428) :
    checkRoot i = true :=
  checkBlock_sound (start := 3424) (count := 4) (by decide +kernel) i hl hh
private theorem checked3428_3432 (i : Nat) (hl : 3428 ≤ i) (hh : i < 3432) :
    checkRoot i = true :=
  checkBlock_sound (start := 3428) (count := 4) (by decide +kernel) i hl hh
private theorem checked3424_3432 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3432) :
    checkRoot i = true :=
  replay_split checked3424_3428 checked3428_3432 i hl hh
private theorem checked3432_3436 (i : Nat) (hl : 3432 ≤ i) (hh : i < 3436) :
    checkRoot i = true :=
  checkBlock_sound (start := 3432) (count := 4) (by decide +kernel) i hl hh
private theorem checked3436_3440 (i : Nat) (hl : 3436 ≤ i) (hh : i < 3440) :
    checkRoot i = true :=
  checkBlock_sound (start := 3436) (count := 4) (by decide +kernel) i hl hh
private theorem checked3432_3440 (i : Nat) (hl : 3432 ≤ i) (hh : i < 3440) :
    checkRoot i = true :=
  replay_split checked3432_3436 checked3436_3440 i hl hh
private theorem checked3424_3440 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3440) :
    checkRoot i = true :=
  replay_split checked3424_3432 checked3432_3440 i hl hh
private theorem checked3440_3444 (i : Nat) (hl : 3440 ≤ i) (hh : i < 3444) :
    checkRoot i = true :=
  checkBlock_sound (start := 3440) (count := 4) (by decide +kernel) i hl hh
private theorem checked3444_3448 (i : Nat) (hl : 3444 ≤ i) (hh : i < 3448) :
    checkRoot i = true :=
  checkBlock_sound (start := 3444) (count := 4) (by decide +kernel) i hl hh
private theorem checked3440_3448 (i : Nat) (hl : 3440 ≤ i) (hh : i < 3448) :
    checkRoot i = true :=
  replay_split checked3440_3444 checked3444_3448 i hl hh
private theorem checked3448_3452 (i : Nat) (hl : 3448 ≤ i) (hh : i < 3452) :
    checkRoot i = true :=
  checkBlock_sound (start := 3448) (count := 4) (by decide +kernel) i hl hh
private theorem checked3452_3456 (i : Nat) (hl : 3452 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  checkBlock_sound (start := 3452) (count := 4) (by decide +kernel) i hl hh
private theorem checked3448_3456 (i : Nat) (hl : 3448 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3448_3452 checked3452_3456 i hl hh
private theorem checked3440_3456 (i : Nat) (hl : 3440 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3440_3448 checked3448_3456 i hl hh
private theorem checked3424_3456 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3424_3440 checked3440_3456 i hl hh
private theorem checked3392_3456 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3392_3424 checked3424_3456 i hl hh
private theorem checked3328_3456 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3328_3392 checked3392_3456 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3328 ≤ i)
    (hh : i < 3456) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3328_3456 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3328
