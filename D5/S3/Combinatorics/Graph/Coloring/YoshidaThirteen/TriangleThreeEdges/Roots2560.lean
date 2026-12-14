/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots2560
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 2560. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2560

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 13763), (8, leaf 13764), (9, leaf 13765), (10, leaf 13766), (11, leaf 13767), (15, leaf 13768), (31, leaf 13769)],
  branch [(0, leaf 13770), (1, leaf 13771), (2, leaf 13772), (3, leaf 13773), (5, leaf 13774), (6, leaf 13751), (7, leaf 13775), (11, leaf 13776), (13, leaf 13777), (14, leaf 13755), (15, leaf 13778), (23, leaf 13779), (31, leaf 13780), (55, leaf 13781), (63, leaf 13782), (119, leaf 13783), (127, leaf 13784), (247, leaf 13785), (255, leaf 13786)],
  branch [(0, leaf 13787), (1, leaf 13788), (2, leaf 13789), (3, leaf 13790), (7, leaf 13791), (15, leaf 13792)],
  branch [(0, leaf 13746), (1, leaf 13747), (2, leaf 13748), (3, leaf 13749), (5, leaf 13750), (6, leaf 13751), (7, leaf 13757), (11, leaf 13753), (13, leaf 13754), (14, leaf 13755), (15, leaf 13793), (31, leaf 13794), (39, leaf 13761), (63, leaf 13795), (127, leaf 13796), (167, leaf 13797), (255, leaf 13798)],
  branch [(0, leaf 13799), (1, leaf 13800), (2, leaf 13801), (3, leaf 13802), (5, leaf 13803), (6, leaf 13804), (7, leaf 13805), (11, leaf 13753), (13, leaf 13806), (14, leaf 13807), (15, leaf 13808), (23, leaf 13809), (31, leaf 13810), (55, leaf 13811), (63, leaf 13812), (119, leaf 13761), (127, leaf 13796), (247, leaf 13813), (255, leaf 13798)],
  branch [(0, leaf 13814), (1, leaf 13815), (2, leaf 13816), (3, leaf 13817), (5, leaf 13818), (6, leaf 13819), (7, leaf 13820), (11, leaf 13821), (13, leaf 13822), (15, leaf 13823), (31, leaf 13824), (38, leaf 13825), (39, leaf 13826), (63, leaf 13827), (102, leaf 13828), (103, leaf 13829), (127, leaf 13796), (230, leaf 13830), (231, leaf 13831), (255, leaf 13798)],
  branch [(0, leaf 13832), (1, leaf 13788), (2, leaf 13833), (3, leaf 13834), (7, leaf 13835), (15, leaf 13836), (31, leaf 13769)],
  branch [(0, leaf 13837), (1, leaf 13838), (2, leaf 13789), (3, leaf 13839), (7, leaf 13840), (15, leaf 13841)],
  branch [(0, leaf 13832), (1, leaf 13842), (2, leaf 13843), (3, leaf 13844), (5, leaf 13845), (6, leaf 13846), (7, leaf 13847), (11, leaf 13848), (13, leaf 13806), (14, leaf 13849), (15, leaf 13850), (23, leaf 13851), (31, leaf 13852), (55, leaf 13853), (63, leaf 13854), (119, leaf 13855), (127, leaf 13784), (247, leaf 13856), (255, leaf 13786)],
  branch [(0, leaf 13857), (1, leaf 13858), (2, leaf 13859), (3, leaf 13790), (7, leaf 13791), (15, leaf 13792)],
  branch [(0, leaf 13571), (1, leaf 13765), (2, leaf 13766), (3, leaf 13767), (7, leaf 13860), (15, leaf 13841)],
  branch [(0, leaf 13861), (1, leaf 13862), (2, leaf 13863), (3, leaf 13864), (5, leaf 13865), (6, leaf 13751), (7, leaf 13866), (11, leaf 13867), (13, leaf 13868), (14, leaf 13755), (15, leaf 13778), (31, leaf 13780), (39, leaf 13869), (63, leaf 13782), (127, leaf 13784), (167, leaf 13870), (255, leaf 13786)],
  branch [(0, leaf 13871), (1, leaf 13788), (2, leaf 13789), (3, leaf 13872), (7, leaf 13873), (15, leaf 13792)],
  branch [(0, leaf 13874), (1, leaf 13838), (2, leaf 13875), (3, leaf 13839), (7, leaf 13840), (15, leaf 13841)],
  branch [(0, leaf 13746), (1, leaf 13747), (2, leaf 13748), (3, leaf 13749), (5, leaf 13750), (6, leaf 13819), (7, leaf 13757), (11, leaf 13753), (13, leaf 13754), (15, leaf 13793), (31, leaf 13794), (38, leaf 13876), (39, leaf 13761), (63, leaf 13795), (126, leaf 13755), (127, leaf 13796), (167, leaf 13797), (255, leaf 13798)],
  branch [(0, leaf 13877), (1, leaf 13788), (2, leaf 13789), (3, leaf 13767), (7, leaf 13860), (15, leaf 13841)],
  branch [(0, leaf 13878), (1, leaf 13838), (2, leaf 13766), (3, leaf 13839), (7, leaf 13840), (15, leaf 13841)],
  branch [(0, leaf 13799), (1, leaf 13800), (2, leaf 13801), (3, leaf 13879), (5, leaf 13803), (6, leaf 13804), (7, leaf 13880), (13, leaf 13806), (14, leaf 13807), (15, leaf 13881), (19, leaf 13882), (23, leaf 13883), (31, leaf 13884), (51, leaf 13885), (55, leaf 13886), (63, leaf 13887), (115, leaf 13888), (119, leaf 13889), (127, leaf 13784), (243, branch [(0, leaf 15488), (1, leaf 15489)]), (247, branch [(0, leaf 15490), (1, leaf 15491)]), (251, leaf 13890), (255, leaf 13786)],
  branch [(0, leaf 13832), (1, leaf 13788), (2, leaf 13833), (3, leaf 13834), (7, leaf 13835), (15, leaf 13792)],
  branch [(0, leaf 13891), (1, leaf 13892), (3, leaf 13872), (7, leaf 13873), (15, leaf 13792), (128, leaf 13893)],
  branch [(0, leaf 13894), (1, leaf 13765), (3, leaf 13767), (7, leaf 13860), (15, leaf 13841), (128, leaf 13895)],
  branch [(0, leaf 13896), (1, leaf 13897), (3, leaf 13898), (19, leaf 13899), (51, leaf 13900), (115, leaf 13901), (117, leaf 13902), (119, leaf 13903), (128, leaf 13904), (129, leaf 13905), (131, leaf 13906), (147, leaf 13907), (179, leaf 13908), (243, branch [(0, leaf 15492), (1, leaf 15493), (2, leaf 15494)]), (245, branch [(0, leaf 15495), (1, leaf 15496), (2, leaf 15494)]), (247, branch [(0, leaf 15497), (1, leaf 15498), (2, leaf 15494)]), (251, leaf 13909), (253, leaf 13910), (255, leaf 13786)],
  branch [(0, leaf 13911), (1, leaf 13788), (3, leaf 13912), (19, leaf 13913), (23, leaf 13914), (31, leaf 13792), (128, leaf 13915)],
  branch [(0, leaf 13903), (128, branch [(0, leaf 15499), (1, leaf 15500), (3, leaf 15501), (7, leaf 15502), (15, leaf 15503)]), (129, branch [(0, leaf 15504), (1, leaf 15505), (3, leaf 15506)]), (130, branch [(0, leaf 15507), (1, leaf 15508)]), (131, branch [(0, leaf 15509), (1, leaf 15510)]), (132, branch [(0, leaf 15511), (1, leaf 15512)]), (133, branch [(0, leaf 15504), (1, leaf 15513)]), (134, branch [(0, leaf 15514), (1, leaf 15515)]), (135, branch [(0, leaf 15516), (1, leaf 15510)]), (136, leaf 13786), (144, branch [(0, leaf 15517), (1, leaf 15518)]), (145, leaf 13916), (146, branch [(0, leaf 15507), (1, leaf 15519)]), (148, branch [(0, leaf 15511), (1, leaf 15520)]), (150, branch [(0, leaf 15514), (1, leaf 15515)]), (160, branch [(0, leaf 15521), (1, leaf 15522), (3, leaf 15523)]), (161, branch [(0, leaf 15504), (1, leaf 15505), (3, leaf 15524)]), (162, leaf 13917), (164, leaf 13918), (176, branch [(0, leaf 15517), (1, leaf 15525)]), (192, branch [(0, leaf 15526), (1, leaf 15527), (3, leaf 15528)]), (193, branch [(0, leaf 15504), (1, leaf 15505), (3, leaf 15529)]), (194, leaf 13919), (196, leaf 13920), (208, branch [(0, leaf 15517), (1, leaf 15530)]), (224, branch [(0, leaf 15521), (1, leaf 15522), (3, leaf 15523)]), (225, branch [(0, leaf 15504), (1, leaf 15505), (3, leaf 15524)]), (240, branch [(0, leaf 15517), (1, leaf 15525)])],
  branch [(0, leaf 13921), (1, leaf 13922), (2, leaf 13923), (3, leaf 13924), (7, leaf 13925), (15, leaf 13926), (31, leaf 13927)],
  branch [(0, leaf 13928), (1, leaf 13929), (2, leaf 13930), (3, leaf 13931), (7, leaf 13932), (15, leaf 13933)],
  branch [(0, leaf 10738), (1, leaf 13934), (2, leaf 13641), (3, leaf 13935)],
  branch [(0, leaf 13936), (1, leaf 13929), (2, leaf 13930), (3, leaf 13937), (7, leaf 13938), (15, leaf 13939)],
  branch [(0, leaf 13940), (1, leaf 13941), (2, leaf 13942), (3, leaf 13924), (7, leaf 13943)],
  branch [(0, leaf 13667), (1, leaf 13944), (2, leaf 13641), (3, leaf 13945), (7, leaf 13946)],
  branch [(0, leaf 13947), (1, leaf 13647), (2, leaf 13948), (3, leaf 13949), (7, leaf 13946)],
  branch [(0, leaf 13950), (1, leaf 13941), (2, leaf 13942), (3, leaf 13924), (7, leaf 13951), (15, leaf 13952)],
  branch [(0, leaf 13699), (1, leaf 13953), (2, leaf 13641), (3, leaf 13945), (7, leaf 13954), (15, leaf 13939)],
  branch [(0, leaf 13955), (1, leaf 13647), (2, leaf 13956), (3, leaf 13949), (7, leaf 13957), (15, leaf 13958)],
  branch [(0, leaf 13689), (1, leaf 13788), (2, leaf 13641), (3, leaf 13959), (7, leaf 13960), (15, leaf 13961)],
  branch [(0, leaf 13695), (1, leaf 13696), (2, leaf 13697), (3, leaf 13949), (7, leaf 13946)],
  branch [(0, leaf 13689), (1, leaf 13962), (2, leaf 13641), (3, leaf 13963), (7, leaf 13964), (15, leaf 13965), (31, leaf 13966), (63, leaf 13967), (127, leaf 13968), (255, leaf 13969)],
  branch [(0, leaf 13970), (1, leaf 13971), (2, leaf 13972), (3, leaf 13935)],
  branch [(0, leaf 13716), (1, leaf 13922), (2, leaf 13923), (3, leaf 13973), (7, leaf 13946)],
  branch [(0, leaf 13861), (1, leaf 13929), (2, leaf 13930), (3, leaf 13931), (7, leaf 13932), (15, leaf 13933)],
  branch [(0, leaf 13871), (1, leaf 13941), (2, leaf 13942), (3, leaf 13974), (7, leaf 13975)],
  branch [(0, leaf 13722), (1, leaf 13976), (2, leaf 13641), (3, leaf 13935)],
  branch [(0, leaf 13977), (1, leaf 13647), (2, leaf 13978), (3, leaf 13949), (7, leaf 13946)],
  branch [(0, leaf 13936), (1, leaf 13929), (2, leaf 13930), (3, leaf 13937), (7, leaf 13938), (15, leaf 13939)],
  branch [(0, leaf 13940), (1, leaf 13941), (2, leaf 13942), (3, leaf 13979), (7, leaf 13980), (15, leaf 13961)],
  branch [(0, leaf 13667), (1, leaf 13944), (2, leaf 13641), (3, leaf 13945), (7, leaf 13946)],
  branch [(0, leaf 13947), (1, leaf 13647), (2, leaf 13948), (3, leaf 13949), (7, leaf 13946)],
  branch [(0, leaf 13950), (1, leaf 13941), (2, leaf 13942), (3, leaf 13974), (7, leaf 13981), (15, leaf 13982)],
  branch [(0, leaf 13699), (1, leaf 13953), (2, leaf 13641), (3, leaf 13963), (7, leaf 13964), (15, leaf 13933)],
  branch [(0, leaf 13983), (1, leaf 13984), (3, leaf 13935), (128, leaf 13985)],
  branch [(0, leaf 13986), (1, leaf 13922), (3, leaf 13973), (7, leaf 13946), (128, leaf 13987)],
  branch [(0, leaf 13988), (1, leaf 13929), (3, leaf 13931), (7, leaf 13932), (15, leaf 13933), (128, leaf 13989)],
  branch [(0, leaf 13736), (1, leaf 13990), (5, leaf 13991), (128, leaf 13739)],
  branch [(0, leaf 13992), (128, branch [(0, leaf 15469), (1, leaf 15470), (3, leaf 15531)]), (129, branch [(0, leaf 15473), (1, leaf 15532), (3, leaf 15533)]), (130, leaf 13969), (132, leaf 13993), (136, leaf 13994), (144, branch [(0, leaf 14759), (1, leaf 15534)]), (145, leaf 13995), (160, branch [(0, leaf 15478), (1, leaf 15479), (3, leaf 15531)]), (161, branch [(0, leaf 15473), (1, leaf 15532), (3, leaf 15533)]), (176, branch [(0, leaf 14759), (1, leaf 15535)]), (192, branch [(0, leaf 15482), (1, leaf 15483), (3, leaf 15531)]), (193, branch [(0, leaf 15473), (1, leaf 15532), (3, leaf 15533)]), (208, branch [(0, leaf 14759), (1, leaf 15536)]), (224, branch [(0, leaf 15478), (1, leaf 15479), (3, leaf 15531)]), (225, branch [(0, leaf 15473), (1, leaf 15532), (3, leaf 15533)]), (240, branch [(0, leaf 14759), (1, leaf 15535)])],
  branch [(0, leaf 13996), (1, leaf 13997), (2, leaf 13998), (3, leaf 13999), (7, leaf 14000), (15, leaf 14001), (31, leaf 14002)],
  branch [(0, leaf 14003), (1, leaf 14004), (2, leaf 14005), (3, leaf 14006), (7, leaf 14007), (15, leaf 14008), (31, leaf 14009)],
  branch [(0, leaf 14010), (1, leaf 14011), (2, leaf 14012), (3, leaf 14013), (7, leaf 14014), (15, leaf 14015), (31, leaf 14016)],
  branch [(0, leaf 14017), (1, leaf 14018), (2, leaf 14019), (3, leaf 14020), (7, leaf 14021), (15, leaf 14022), (31, leaf 14023)],
  branch [(0, leaf 14024), (1, leaf 14025), (2, leaf 14026), (3, leaf 14027), (7, leaf 14028), (15, leaf 14029), (31, leaf 14009)],
  branch [(0, leaf 14030), (1, leaf 13997), (2, leaf 14031), (3, leaf 14032)],
  branch [(0, leaf 14033), (1, leaf 14011), (2, leaf 14012), (3, leaf 14034), (7, leaf 14035), (15, leaf 14036), (31, leaf 14037)],
  branch [(0, leaf 14038), (1, leaf 14018), (2, leaf 14019), (3, leaf 14020), (7, leaf 14021), (15, leaf 14022), (31, leaf 14023)],
  branch [(0, leaf 13996), (1, leaf 13997), (2, leaf 13998), (3, leaf 14039), (7, leaf 14040), (15, leaf 14041)],
  branch [(0, leaf 14042), (1, leaf 13997), (2, leaf 14043), (3, leaf 14044), (7, leaf 14045), (15, leaf 14046), (31, leaf 14016)],
  branch [(0, leaf 14047), (1, leaf 13997), (2, leaf 14048), (3, leaf 14044), (7, leaf 14045), (15, leaf 14049)],
  branch [(0, leaf 14050), (1, leaf 13997), (2, leaf 14051), (3, leaf 14039), (7, leaf 14040), (15, leaf 14041)],
  branch [(0, leaf 14052), (1, leaf 14053), (3, leaf 14054), (7, leaf 14055), (15, leaf 14056), (31, leaf 14009), (128, leaf 14057)],
  branch [(0, leaf 14058), (1, leaf 14004), (3, leaf 14006), (7, leaf 14007), (15, leaf 14008), (31, leaf 14009), (128, leaf 14059)],
  branch [(0, leaf 14060), (1, leaf 14011), (3, leaf 14013), (7, leaf 14014), (15, leaf 14015), (31, leaf 14016), (128, leaf 14061)],
  branch [(0, leaf 14062), (1, leaf 14018), (3, leaf 14020), (7, leaf 14021), (15, leaf 14022), (31, leaf 14023), (128, leaf 14063)],
  branch [(0, leaf 14064), (1, leaf 14025), (3, leaf 14027), (7, leaf 14028), (15, leaf 14029), (31, leaf 14009), (128, leaf 14065)],
  branch [(0, leaf 14066), (2, leaf 14067), (3, leaf 14032), (128, leaf 14068)],
  branch [(0, leaf 14069), (128, branch [(0, leaf 15537), (1, leaf 15538), (3, leaf 15539)]), (129, branch [(0, leaf 15540), (1, leaf 15541), (3, leaf 15542)]), (130, leaf 14070), (132, leaf 14071), (136, leaf 14072), (144, branch [(0, leaf 15543), (1, leaf 15544)]), (145, leaf 14073), (160, branch [(0, leaf 15545), (1, leaf 15546), (3, leaf 15547)]), (161, branch [(0, leaf 15540), (1, leaf 15541), (3, leaf 15542)]), (176, branch [(0, leaf 15543), (1, leaf 15548)]), (192, branch [(0, leaf 15549), (1, leaf 15550), (3, leaf 15551)]), (193, branch [(0, leaf 15540), (1, leaf 15541), (3, leaf 15542)]), (208, branch [(0, leaf 15543), (1, leaf 15552)]), (224, branch [(0, leaf 15545), (1, leaf 15546), (3, leaf 15547)]), (225, branch [(0, leaf 15540), (1, leaf 15541), (3, leaf 15542)]), (240, branch [(0, leaf 15543), (1, leaf 15548)])],
  branch [(0, leaf 14074), (1, leaf 13453), (2, leaf 14075), (3, leaf 14076), (7, leaf 14077), (15, leaf 14078)],
  branch [(0, leaf 14079), (1, leaf 14080), (2, leaf 14081), (3, leaf 13478), (5, leaf 13479), (6, leaf 14082), (7, leaf 13481), (11, leaf 13482), (13, leaf 13483), (14, leaf 13484), (15, leaf 14083), (23, leaf 14084), (31, leaf 14085), (55, leaf 13487), (63, leaf 14086), (119, leaf 13489), (127, leaf 14087), (247, leaf 14088), (255, leaf 14089)],
  branch [(0, leaf 14090), (1, leaf 13597), (2, leaf 14075), (3, leaf 14091), (7, leaf 14092), (15, leaf 14078)],
  branch [(0, leaf 13571), (1, leaf 13429), (2, leaf 13430), (3, leaf 14093), (7, leaf 14094), (15, leaf 14095), (31, leaf 14096)],
  branch [(0, leaf 13574), (1, leaf 14097), (2, leaf 13576), (3, leaf 14098), (5, leaf 14099), (6, leaf 13464), (7, leaf 13577), (11, leaf 14100), (13, leaf 14101), (14, leaf 13444), (15, leaf 14102), (31, leaf 14103), (63, leaf 14104), (127, leaf 14087), (135, leaf 14105), (255, leaf 14089)],
  branch [(0, leaf 13579), (1, leaf 13597), (2, leaf 13492), (3, leaf 14106), (7, leaf 14107), (15, leaf 14078)],
  branch [(0, leaf 13583), (1, leaf 13453), (2, leaf 13584), (3, leaf 14076), (7, leaf 14077), (15, leaf 14078)],
  branch [(0, leaf 14108), (1, leaf 14109), (2, leaf 14110), (3, leaf 14111), (6, leaf 14112), (7, leaf 14113), (17, leaf 14114), (19, leaf 14115), (22, leaf 14116), (23, leaf 13607), (71, leaf 14117), (81, leaf 14118), (83, leaf 14119), (86, leaf 13590), (87, leaf 14120), (151, leaf 14121), (209, branch [(0, leaf 15553), (1, leaf 15554)]), (211, branch [(0, leaf 15555), (1, leaf 15556)]), (213, branch [(0, leaf 15553), (1, leaf 13793)]), (214, leaf 14122), (215, branch [(0, leaf 15557), (1, leaf 15558), (2, leaf 15559)]), (217, leaf 14123), (219, leaf 14124), (223, leaf 14103), (241, branch [(0, leaf 15553), (1, leaf 15554)]), (243, branch [(0, leaf 15555), (1, leaf 15556)]), (245, branch [(0, leaf 15553), (1, leaf 13793)]), (247, branch [(0, leaf 15557), (1, leaf 15558), (2, leaf 15559)]), (255, leaf 14089)],
  branch [(0, leaf 14074), (1, leaf 13453), (2, leaf 14075), (3, leaf 14076), (7, leaf 14077), (15, leaf 14078)],
  branch [(0, leaf 14079), (1, leaf 14080), (2, leaf 14081), (3, leaf 14125), (5, leaf 14126), (6, leaf 14127), (7, leaf 13487), (15, leaf 14083), (31, leaf 14085), (59, leaf 13482), (61, leaf 13483), (63, leaf 14086), (70, leaf 14128), (71, leaf 13489), (127, leaf 14087), (198, leaf 14122), (199, leaf 14088), (255, leaf 14089)],
  branch [(0, leaf 13596), (1, leaf 13597), (3, leaf 14129), (7, leaf 14130), (15, leaf 14078), (128, leaf 13600)],
  branch [(0, leaf 14131), (1, leaf 13433), (17, leaf 14132), (19, leaf 14091), (23, leaf 14092), (31, leaf 14078), (128, leaf 14133)],
  branch [(0, leaf 13601), (1, leaf 13429), (3, leaf 14093), (7, leaf 14094), (15, leaf 14095), (31, leaf 14096), (128, leaf 13603)],
  branch [(0, leaf 13590), (1, leaf 14117), (17, leaf 13607), (81, leaf 14118), (83, leaf 14119), (87, leaf 14120), (144, leaf 14122), (145, leaf 14121), (209, branch [(0, leaf 15560), (1, leaf 13807), (2, leaf 15559)]), (211, branch [(0, leaf 15561), (1, leaf 15562), (2, leaf 15559)]), (213, branch [(0, leaf 15560), (1, leaf 13810), (2, leaf 15559)]), (215, branch [(0, leaf 15563), (1, leaf 15564), (2, leaf 15559)]), (217, leaf 14123), (219, leaf 14124), (223, leaf 14103), (241, branch [(0, leaf 15560), (1, leaf 13807), (2, leaf 15559)]), (243, branch [(0, leaf 15561), (1, leaf 15562), (2, leaf 15559)]), (245, branch [(0, leaf 15560), (1, leaf 13810), (2, leaf 15559)]), (247, branch [(0, leaf 15563), (1, leaf 15564), (2, leaf 15559)]), (255, leaf 14089)],
  branch [(0, leaf 14134), (1, leaf 14135), (17, leaf 14136), (19, leaf 14106), (23, leaf 14107), (31, leaf 14078), (128, leaf 13614)],
  branch [(0, leaf 14137), (2, leaf 14138), (3, leaf 14076), (7, leaf 14077), (15, leaf 14078), (128, leaf 13618)],
  branch [(0, leaf 14120), (128, branch [(0, leaf 15427), (1, leaf 15428), (3, leaf 15565)]), (129, branch [(0, leaf 15432), (1, leaf 15566), (3, leaf 15567)]), (130, leaf 14139), (132, leaf 14140), (136, leaf 14089), (144, branch [(0, leaf 15454), (1, leaf 15455)]), (145, leaf 13437), (160, branch [(0, leaf 15458), (1, leaf 15459), (3, leaf 15568)]), (161, branch [(0, leaf 15432), (1, leaf 15566), (3, leaf 15567)]), (176, branch [(0, leaf 15454), (1, leaf 15462)]), (192, branch [(0, leaf 15463), (1, leaf 15464), (3, leaf 15569)]), (193, branch [(0, leaf 15432), (1, leaf 15566), (3, leaf 15567)]), (208, branch [(0, leaf 15454), (1, leaf 15467)]), (224, branch [(0, leaf 15458), (1, leaf 15459), (3, leaf 15568)]), (225, branch [(0, leaf 15432), (1, leaf 15566), (3, leaf 15567)]), (240, branch [(0, leaf 15454), (1, leaf 15462)])],
  branch [(0, leaf 14141), (1, leaf 13647), (2, leaf 14142), (3, leaf 14143)],
  branch [(0, leaf 13686), (1, leaf 13647), (2, leaf 13687), (3, leaf 14144), (7, leaf 14145), (15, leaf 14146)],
  branch [(0, leaf 13692), (1, leaf 13647), (2, leaf 13693), (3, leaf 14147), (7, leaf 14148)],
  branch [(0, leaf 13695), (1, leaf 13696), (2, leaf 13697), (3, leaf 14143)],
  branch [(0, leaf 13710), (1, leaf 14149), (2, leaf 14150), (3, leaf 14143)],
  branch [(0, leaf 13716), (1, leaf 13624), (2, leaf 13625), (3, leaf 14151), (7, leaf 14152), (15, leaf 14153), (31, leaf 14154)],
  branch [(0, leaf 13720), (1, leaf 14149), (2, leaf 13635), (3, leaf 14155), (7, leaf 14156), (15, leaf 14157)],
  branch [(0, leaf 13721), (1, leaf 14149), (2, leaf 13663), (3, leaf 14158), (7, leaf 14148)],
  branch [(0, leaf 13722), (1, leaf 13723), (2, leaf 13641), (3, leaf 14143)],
  branch [(0, leaf 13724), (1, leaf 13647), (2, leaf 13725), (3, leaf 14143)],
  branch [(0, leaf 13623), (1, leaf 13624), (2, leaf 13625), (3, leaf 14151), (7, leaf 14152), (15, leaf 14153), (31, leaf 14154)],
  branch [(0, leaf 13633), (1, leaf 14159), (2, leaf 13635), (17, leaf 14160), (19, leaf 14155), (23, leaf 14156), (31, leaf 14157)],
  branch [(0, leaf 14161), (1, leaf 14162), (2, leaf 13663), (17, leaf 14163), (19, leaf 14158), (23, leaf 14148)],
  branch [(0, leaf 12325), (1, leaf 14164), (2, leaf 13641), (17, leaf 14165), (19, leaf 14143)],
  branch [(0, leaf 14141), (1, leaf 13647), (2, leaf 14142), (3, leaf 14143)],
  branch [(0, leaf 13653), (1, leaf 13624), (2, leaf 13635), (3, leaf 14166), (7, leaf 14167), (15, leaf 14168)],
  branch [(0, leaf 13673), (1, leaf 13647), (2, leaf 13674), (3, leaf 14147), (7, leaf 14169), (15, leaf 14170), (31, leaf 14154)],
  branch [(0, leaf 13686), (1, leaf 13647), (2, leaf 13687), (3, leaf 14144), (7, leaf 14145), (15, leaf 14146)],
  branch [(0, leaf 13692), (1, leaf 13647), (2, leaf 13693), (3, leaf 14147), (7, leaf 14148)],
  branch [(0, leaf 13695), (1, leaf 13696), (2, leaf 13697), (3, leaf 14143)],
  branch [(0, leaf 13726), (1, leaf 14149), (3, leaf 14143), (128, leaf 13731)],
  branch [(0, leaf 14171), (1, leaf 14172), (17, leaf 14173), (19, leaf 14143), (128, leaf 14174)],
  branch [(0, leaf 13732), (1, leaf 13624), (3, leaf 14151), (7, leaf 14152), (15, leaf 14153), (31, leaf 14154), (128, leaf 13733)],
  branch [(0, leaf 13734), (1, leaf 14159), (17, leaf 14160), (19, leaf 14155), (23, leaf 14156), (31, leaf 14157), (128, leaf 13735)],
  branch [(0, leaf 14175), (1, leaf 14162), (17, leaf 14163), (19, leaf 14158), (23, leaf 14148), (128, leaf 14176)],
  branch [(0, leaf 13736), (1, leaf 14164), (17, leaf 14165), (19, leaf 14143), (128, leaf 13739)],
  branch [(0, leaf 13740), (2, leaf 14177), (3, leaf 14143), (128, leaf 13742)],
  branch [(0, leaf 14178), (128, branch [(0, leaf 15469), (1, leaf 15470), (3, leaf 15570)]), (129, branch [(0, leaf 15473), (1, leaf 15571), (3, leaf 15572)]), (130, leaf 14179), (132, leaf 14180), (136, leaf 14181), (144, branch [(0, leaf 14759), (1, leaf 15477)]), (145, leaf 14182), (160, branch [(0, leaf 15478), (1, leaf 15479), (3, leaf 15570)]), (161, branch [(0, leaf 15473), (1, leaf 15571), (3, leaf 15572)]), (176, branch [(0, leaf 14759), (1, leaf 15481)]), (192, branch [(0, leaf 15482), (1, leaf 15483), (3, leaf 15570)]), (193, branch [(0, leaf 15473), (1, leaf 15571), (3, leaf 15572)]), (208, branch [(0, leaf 14759), (1, leaf 15485)]), (224, branch [(0, leaf 15478), (1, leaf 15479), (3, leaf 15570)]), (225, branch [(0, leaf 15473), (1, leaf 15571), (3, leaf 15572)]), (240, branch [(0, leaf 14759), (1, leaf 15481)])],
  branch [(0, leaf 13977), (1, leaf 14183), (2, leaf 13978), (3, leaf 14184), (7, leaf 14185), (15, leaf 14186), (31, leaf 14187)],
  branch [(0, leaf 14188), (1, leaf 14189), (2, leaf 13930), (3, leaf 14190), (7, leaf 14191), (15, leaf 14192)],
  branch [(0, leaf 14193), (1, leaf 13941), (2, leaf 13942), (3, leaf 13924), (7, leaf 13943)],
  branch [(0, leaf 14194), (1, leaf 13941), (2, leaf 13942), (3, leaf 14195), (7, leaf 14196), (15, leaf 14197)],
  branch [(0, leaf 14198), (1, leaf 14183), (2, leaf 13956), (3, leaf 14199), (7, leaf 14200), (15, leaf 14201)],
  branch [(0, leaf 14202), (1, leaf 13788), (2, leaf 14203), (3, leaf 14204)],
  branch [(0, leaf 14205), (1, leaf 14183), (2, leaf 14206), (3, leaf 14184), (7, leaf 13943)],
  branch [(0, leaf 14207), (1, leaf 14208), (2, leaf 14209), (3, leaf 14204)],
  branch [(0, leaf 14010), (1, leaf 14189), (2, leaf 13923), (3, leaf 14210)],
  branch [(0, leaf 13861), (1, leaf 13984), (2, leaf 13930), (3, leaf 14211), (7, leaf 14212), (15, leaf 14197)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 2560) (leaf 0))

private theorem checked2560_2564 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2564) :
    checkRoot i = true :=
  checkBlock_sound (start := 2560) (count := 4) (by decide +kernel) i hl hh
private theorem checked2564_2568 (i : Nat) (hl : 2564 ≤ i) (hh : i < 2568) :
    checkRoot i = true :=
  checkBlock_sound (start := 2564) (count := 4) (by decide +kernel) i hl hh
private theorem checked2560_2568 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2568) :
    checkRoot i = true :=
  replay_split checked2560_2564 checked2564_2568 i hl hh
private theorem checked2568_2572 (i : Nat) (hl : 2568 ≤ i) (hh : i < 2572) :
    checkRoot i = true :=
  checkBlock_sound (start := 2568) (count := 4) (by decide +kernel) i hl hh
private theorem checked2572_2576 (i : Nat) (hl : 2572 ≤ i) (hh : i < 2576) :
    checkRoot i = true :=
  checkBlock_sound (start := 2572) (count := 4) (by decide +kernel) i hl hh
private theorem checked2568_2576 (i : Nat) (hl : 2568 ≤ i) (hh : i < 2576) :
    checkRoot i = true :=
  replay_split checked2568_2572 checked2572_2576 i hl hh
private theorem checked2560_2576 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2576) :
    checkRoot i = true :=
  replay_split checked2560_2568 checked2568_2576 i hl hh
private theorem checked2576_2580 (i : Nat) (hl : 2576 ≤ i) (hh : i < 2580) :
    checkRoot i = true :=
  checkBlock_sound (start := 2576) (count := 4) (by decide +kernel) i hl hh
private theorem checked2580_2584 (i : Nat) (hl : 2580 ≤ i) (hh : i < 2584) :
    checkRoot i = true :=
  checkBlock_sound (start := 2580) (count := 4) (by decide +kernel) i hl hh
private theorem checked2576_2584 (i : Nat) (hl : 2576 ≤ i) (hh : i < 2584) :
    checkRoot i = true :=
  replay_split checked2576_2580 checked2580_2584 i hl hh
private theorem checked2584_2588 (i : Nat) (hl : 2584 ≤ i) (hh : i < 2588) :
    checkRoot i = true :=
  checkBlock_sound (start := 2584) (count := 4) (by decide +kernel) i hl hh
private theorem checked2588_2592 (i : Nat) (hl : 2588 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  checkBlock_sound (start := 2588) (count := 4) (by decide +kernel) i hl hh
private theorem checked2584_2592 (i : Nat) (hl : 2584 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  replay_split checked2584_2588 checked2588_2592 i hl hh
private theorem checked2576_2592 (i : Nat) (hl : 2576 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  replay_split checked2576_2584 checked2584_2592 i hl hh
private theorem checked2560_2592 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  replay_split checked2560_2576 checked2576_2592 i hl hh
private theorem checked2592_2596 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2596) :
    checkRoot i = true :=
  checkBlock_sound (start := 2592) (count := 4) (by decide +kernel) i hl hh
private theorem checked2596_2600 (i : Nat) (hl : 2596 ≤ i) (hh : i < 2600) :
    checkRoot i = true :=
  checkBlock_sound (start := 2596) (count := 4) (by decide +kernel) i hl hh
private theorem checked2592_2600 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2600) :
    checkRoot i = true :=
  replay_split checked2592_2596 checked2596_2600 i hl hh
private theorem checked2600_2604 (i : Nat) (hl : 2600 ≤ i) (hh : i < 2604) :
    checkRoot i = true :=
  checkBlock_sound (start := 2600) (count := 4) (by decide +kernel) i hl hh
private theorem checked2604_2608 (i : Nat) (hl : 2604 ≤ i) (hh : i < 2608) :
    checkRoot i = true :=
  checkBlock_sound (start := 2604) (count := 4) (by decide +kernel) i hl hh
private theorem checked2600_2608 (i : Nat) (hl : 2600 ≤ i) (hh : i < 2608) :
    checkRoot i = true :=
  replay_split checked2600_2604 checked2604_2608 i hl hh
private theorem checked2592_2608 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2608) :
    checkRoot i = true :=
  replay_split checked2592_2600 checked2600_2608 i hl hh
private theorem checked2608_2612 (i : Nat) (hl : 2608 ≤ i) (hh : i < 2612) :
    checkRoot i = true :=
  checkBlock_sound (start := 2608) (count := 4) (by decide +kernel) i hl hh
private theorem checked2612_2616 (i : Nat) (hl : 2612 ≤ i) (hh : i < 2616) :
    checkRoot i = true :=
  checkBlock_sound (start := 2612) (count := 4) (by decide +kernel) i hl hh
private theorem checked2608_2616 (i : Nat) (hl : 2608 ≤ i) (hh : i < 2616) :
    checkRoot i = true :=
  replay_split checked2608_2612 checked2612_2616 i hl hh
private theorem checked2616_2620 (i : Nat) (hl : 2616 ≤ i) (hh : i < 2620) :
    checkRoot i = true :=
  checkBlock_sound (start := 2616) (count := 4) (by decide +kernel) i hl hh
private theorem checked2620_2624 (i : Nat) (hl : 2620 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  checkBlock_sound (start := 2620) (count := 4) (by decide +kernel) i hl hh
private theorem checked2616_2624 (i : Nat) (hl : 2616 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2616_2620 checked2620_2624 i hl hh
private theorem checked2608_2624 (i : Nat) (hl : 2608 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2608_2616 checked2616_2624 i hl hh
private theorem checked2592_2624 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2592_2608 checked2608_2624 i hl hh
private theorem checked2560_2624 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2560_2592 checked2592_2624 i hl hh
private theorem checked2624_2628 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2628) :
    checkRoot i = true :=
  checkBlock_sound (start := 2624) (count := 4) (by decide +kernel) i hl hh
private theorem checked2628_2632 (i : Nat) (hl : 2628 ≤ i) (hh : i < 2632) :
    checkRoot i = true :=
  checkBlock_sound (start := 2628) (count := 4) (by decide +kernel) i hl hh
private theorem checked2624_2632 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2632) :
    checkRoot i = true :=
  replay_split checked2624_2628 checked2628_2632 i hl hh
private theorem checked2632_2636 (i : Nat) (hl : 2632 ≤ i) (hh : i < 2636) :
    checkRoot i = true :=
  checkBlock_sound (start := 2632) (count := 4) (by decide +kernel) i hl hh
private theorem checked2636_2640 (i : Nat) (hl : 2636 ≤ i) (hh : i < 2640) :
    checkRoot i = true :=
  checkBlock_sound (start := 2636) (count := 4) (by decide +kernel) i hl hh
private theorem checked2632_2640 (i : Nat) (hl : 2632 ≤ i) (hh : i < 2640) :
    checkRoot i = true :=
  replay_split checked2632_2636 checked2636_2640 i hl hh
private theorem checked2624_2640 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2640) :
    checkRoot i = true :=
  replay_split checked2624_2632 checked2632_2640 i hl hh
private theorem checked2640_2644 (i : Nat) (hl : 2640 ≤ i) (hh : i < 2644) :
    checkRoot i = true :=
  checkBlock_sound (start := 2640) (count := 4) (by decide +kernel) i hl hh
private theorem checked2644_2648 (i : Nat) (hl : 2644 ≤ i) (hh : i < 2648) :
    checkRoot i = true :=
  checkBlock_sound (start := 2644) (count := 4) (by decide +kernel) i hl hh
private theorem checked2640_2648 (i : Nat) (hl : 2640 ≤ i) (hh : i < 2648) :
    checkRoot i = true :=
  replay_split checked2640_2644 checked2644_2648 i hl hh
private theorem checked2648_2652 (i : Nat) (hl : 2648 ≤ i) (hh : i < 2652) :
    checkRoot i = true :=
  checkBlock_sound (start := 2648) (count := 4) (by decide +kernel) i hl hh
private theorem checked2652_2656 (i : Nat) (hl : 2652 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  checkBlock_sound (start := 2652) (count := 4) (by decide +kernel) i hl hh
private theorem checked2648_2656 (i : Nat) (hl : 2648 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  replay_split checked2648_2652 checked2652_2656 i hl hh
private theorem checked2640_2656 (i : Nat) (hl : 2640 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  replay_split checked2640_2648 checked2648_2656 i hl hh
private theorem checked2624_2656 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  replay_split checked2624_2640 checked2640_2656 i hl hh
private theorem checked2656_2660 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2660) :
    checkRoot i = true :=
  checkBlock_sound (start := 2656) (count := 4) (by decide +kernel) i hl hh
private theorem checked2660_2664 (i : Nat) (hl : 2660 ≤ i) (hh : i < 2664) :
    checkRoot i = true :=
  checkBlock_sound (start := 2660) (count := 4) (by decide +kernel) i hl hh
private theorem checked2656_2664 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2664) :
    checkRoot i = true :=
  replay_split checked2656_2660 checked2660_2664 i hl hh
private theorem checked2664_2668 (i : Nat) (hl : 2664 ≤ i) (hh : i < 2668) :
    checkRoot i = true :=
  checkBlock_sound (start := 2664) (count := 4) (by decide +kernel) i hl hh
private theorem checked2668_2672 (i : Nat) (hl : 2668 ≤ i) (hh : i < 2672) :
    checkRoot i = true :=
  checkBlock_sound (start := 2668) (count := 4) (by decide +kernel) i hl hh
private theorem checked2664_2672 (i : Nat) (hl : 2664 ≤ i) (hh : i < 2672) :
    checkRoot i = true :=
  replay_split checked2664_2668 checked2668_2672 i hl hh
private theorem checked2656_2672 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2672) :
    checkRoot i = true :=
  replay_split checked2656_2664 checked2664_2672 i hl hh
private theorem checked2672_2676 (i : Nat) (hl : 2672 ≤ i) (hh : i < 2676) :
    checkRoot i = true :=
  checkBlock_sound (start := 2672) (count := 4) (by decide +kernel) i hl hh
private theorem checked2676_2680 (i : Nat) (hl : 2676 ≤ i) (hh : i < 2680) :
    checkRoot i = true :=
  checkBlock_sound (start := 2676) (count := 4) (by decide +kernel) i hl hh
private theorem checked2672_2680 (i : Nat) (hl : 2672 ≤ i) (hh : i < 2680) :
    checkRoot i = true :=
  replay_split checked2672_2676 checked2676_2680 i hl hh
private theorem checked2680_2684 (i : Nat) (hl : 2680 ≤ i) (hh : i < 2684) :
    checkRoot i = true :=
  checkBlock_sound (start := 2680) (count := 4) (by decide +kernel) i hl hh
private theorem checked2684_2688 (i : Nat) (hl : 2684 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  checkBlock_sound (start := 2684) (count := 4) (by decide +kernel) i hl hh
private theorem checked2680_2688 (i : Nat) (hl : 2680 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2680_2684 checked2684_2688 i hl hh
private theorem checked2672_2688 (i : Nat) (hl : 2672 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2672_2680 checked2680_2688 i hl hh
private theorem checked2656_2688 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2656_2672 checked2672_2688 i hl hh
private theorem checked2624_2688 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2624_2656 checked2656_2688 i hl hh
private theorem checked2560_2688 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2560_2624 checked2624_2688 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2560 ≤ i)
    (hh : i < 2688) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2560_2688 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2560
