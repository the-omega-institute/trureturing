/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots2048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 2048. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2048

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 11743), (2, leaf 11744), (34, leaf 11745), (98, leaf 11712), (99, leaf 11713), (103, leaf 11549), (111, leaf 11550), (128, leaf 11746)],
  branch [(0, leaf 11747), (1, leaf 11011), (5, leaf 11748), (7, leaf 11553), (15, leaf 11554), (128, leaf 11420)],
  branch [(0, leaf 11749), (2, leaf 11750), (34, leaf 11751), (98, leaf 11719), (99, leaf 11720), (103, leaf 11556), (111, leaf 11550), (128, leaf 11752)],
  branch [(0, leaf 11703), (128, branch [(0, leaf 14436), (1, leaf 14437), (3, leaf 14530), (7, leaf 14531)]), (129, branch [(0, leaf 14446), (1, leaf 14532), (3, leaf 14533), (7, leaf 14534)]), (130, branch [(0, leaf 14535), (1, leaf 14536), (3, leaf 14537), (7, leaf 14538)]), (131, branch [(0, leaf 14539), (1, leaf 14532), (3, leaf 14540), (7, leaf 14538)]), (132, leaf 11609), (136, leaf 11547), (144, branch [(0, leaf 14450), (1, leaf 14541), (3, leaf 14542)]), (145, leaf 11423), (146, branch [(0, leaf 14535), (1, leaf 14543)]), (160, branch [(0, leaf 14454), (1, leaf 14455), (3, leaf 14544), (7, leaf 14545)]), (161, branch [(0, leaf 14446), (1, leaf 14532), (3, leaf 14533), (7, leaf 14534)]), (162, branch [(0, leaf 14546), (1, leaf 14536), (3, leaf 14547), (7, leaf 14538)]), (163, branch [(0, leaf 14548), (1, leaf 14532), (3, leaf 14549), (7, leaf 14538)]), (176, branch [(0, leaf 14450), (1, leaf 14541), (3, leaf 14542)]), (178, branch [(0, leaf 14546), (1, leaf 14543)]), (192, branch [(0, leaf 14458), (1, leaf 14459), (3, leaf 14550), (7, leaf 14551)]), (193, branch [(0, leaf 14446), (1, leaf 14532), (3, leaf 14552), (7, leaf 14553)]), (194, leaf 11753), (208, branch [(0, leaf 14450), (1, leaf 14554)]), (224, branch [(0, leaf 14454), (1, leaf 14455), (3, leaf 14555)]), (225, branch [(0, leaf 14446), (1, leaf 14532), (3, leaf 14555)]), (240, branch [(0, leaf 14450), (1, leaf 14554)])],
  branch [(0, leaf 11754), (1, leaf 10585), (2, leaf 10586), (3, leaf 11755), (7, leaf 11756), (15, leaf 11757), (31, leaf 11758), (63, leaf 11759), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11762), (1, leaf 11763), (2, leaf 11764), (3, leaf 11765), (5, leaf 11766), (6, leaf 11767), (7, leaf 11768), (11, leaf 11769), (13, leaf 11770), (14, leaf 11771), (15, leaf 11772), (23, leaf 10558), (31, leaf 11773), (55, leaf 10560), (63, leaf 11774), (119, leaf 10562), (127, leaf 11775), (247, leaf 11776), (255, leaf 11777)],
  branch [(0, leaf 11778), (1, leaf 10521), (2, leaf 10586), (3, leaf 11779), (7, leaf 11780), (15, leaf 11781), (31, leaf 11782), (63, leaf 11783), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11784), (1, leaf 11785), (2, leaf 11786), (3, leaf 11787), (5, leaf 11788), (6, leaf 11789), (7, leaf 10595), (11, leaf 11790), (13, leaf 11791), (15, leaf 11772), (31, leaf 11773), (38, leaf 11792), (39, leaf 10596), (63, leaf 11774), (102, leaf 10611), (103, leaf 10597), (127, leaf 11775), (230, leaf 11793), (231, leaf 11794), (255, leaf 11777)],
  branch [(0, leaf 11795), (1, leaf 10521), (2, leaf 11796), (3, leaf 11779), (7, leaf 11780), (15, leaf 11781), (31, leaf 11782), (63, leaf 11783), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11797), (1, leaf 10612), (2, leaf 11796), (3, leaf 11798), (7, leaf 11799), (15, leaf 11800), (31, leaf 11801), (63, leaf 11802), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11795), (1, leaf 11803), (2, leaf 11804), (3, leaf 11805), (5, leaf 11806), (6, leaf 11807), (7, leaf 11808), (11, leaf 11790), (13, leaf 10509), (14, leaf 11809), (15, leaf 11810), (23, leaf 11811), (31, leaf 11812), (55, leaf 11813), (63, leaf 11814), (119, leaf 10597), (127, leaf 11775), (247, leaf 11794), (255, leaf 11777)],
  branch [(0, leaf 11815), (1, leaf 10521), (2, leaf 11816), (3, leaf 11817), (7, leaf 11818), (15, leaf 11819), (31, leaf 11820), (63, leaf 11821), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11822), (1, leaf 11803), (2, leaf 11823), (3, leaf 11824), (5, leaf 11806), (7, leaf 11825), (13, leaf 10509), (15, leaf 11810), (31, leaf 11812), (34, leaf 11826), (35, leaf 11827), (39, leaf 11828), (63, leaf 11814), (98, leaf 11829), (99, leaf 11830), (103, leaf 11831), (127, leaf 11775), (226, branch [(0, leaf 14556), (2, leaf 14557)]), (227, branch [(0, leaf 14558), (2, leaf 14559)]), (230, branch [(0, leaf 14556), (2, leaf 14560)]), (231, branch [(0, leaf 14561), (2, leaf 14562)]), (242, branch [(0, leaf 14556), (2, leaf 14563)]), (243, branch [(0, leaf 14558), (2, leaf 14564)]), (246, branch [(0, leaf 14556), (2, leaf 14560)]), (247, branch [(0, leaf 14561), (2, leaf 14562)]), (250, leaf 11832), (251, leaf 11833), (255, leaf 11777)],
  branch [(0, leaf 11834), (2, leaf 11835), (4, leaf 11836), (6, leaf 11837), (32, leaf 11838), (34, leaf 11839), (36, leaf 11840), (38, leaf 11841), (70, leaf 11842), (96, leaf 11843), (98, leaf 11844), (100, leaf 11845), (102, leaf 11846), (166, leaf 11847), (198, leaf 11848), (224, leaf 11849), (226, branch [(0, leaf 14565), (2, leaf 14566)]), (227, branch [(0, leaf 14567), (2, leaf 14568)]), (228, branch [(0, leaf 14569), (4, leaf 14570)]), (229, branch [(0, leaf 14571), (4, leaf 14572)]), (230, branch [(0, leaf 14573), (2, leaf 14574), (4, leaf 14575), (32, leaf 14576)]), (231, branch [(0, leaf 14573), (2, leaf 14577), (4, leaf 14578), (32, leaf 14579)]), (234, leaf 11850), (235, leaf 11851), (237, leaf 11852), (239, leaf 11853), (242, branch [(0, leaf 14565), (2, leaf 14566)]), (243, branch [(0, leaf 14567), (2, leaf 14580)]), (244, branch [(0, leaf 14569), (4, leaf 14570)]), (245, branch [(0, leaf 14571), (4, leaf 14581)]), (246, branch [(0, leaf 14573), (2, leaf 14574), (4, leaf 14575), (32, leaf 14576)]), (247, branch [(0, leaf 14573), (2, leaf 14577), (4, leaf 14578), (32, leaf 14579)]), (255, leaf 11777)],
  branch [(0, leaf 11854), (1, leaf 10521), (2, leaf 11816), (3, leaf 11817), (7, leaf 11818), (15, leaf 11819), (31, leaf 11820), (63, leaf 11821), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11855), (1, leaf 10521), (2, leaf 11856), (3, leaf 11798), (7, leaf 11799), (15, leaf 11800), (31, leaf 11801), (63, leaf 11802), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11857), (1, leaf 11858), (2, leaf 11859), (3, leaf 11860), (5, leaf 11861), (6, leaf 11862), (7, leaf 11863), (11, leaf 11864), (13, leaf 10509), (15, leaf 10525), (31, leaf 11865), (38, leaf 11866), (39, leaf 11867), (63, leaf 11868), (102, leaf 11869), (103, leaf 11870), (127, leaf 10517), (230, leaf 11871), (231, leaf 11872), (255, leaf 10519)],
  branch [(0, leaf 10584), (1, leaf 10585), (2, leaf 10586), (3, leaf 11873), (7, leaf 11874), (15, leaf 11875), (31, leaf 11876), (63, leaf 11877), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11878), (1, leaf 10612), (2, leaf 11796), (3, leaf 11755), (7, leaf 11756), (15, leaf 11757), (31, leaf 11758), (63, leaf 11759), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11784), (1, leaf 11785), (2, leaf 11786), (3, leaf 11787), (5, leaf 11788), (6, leaf 11789), (7, leaf 10595), (11, leaf 11790), (13, leaf 11791), (15, leaf 11772), (31, leaf 11773), (38, leaf 11792), (39, leaf 10596), (63, leaf 11774), (102, leaf 10611), (103, leaf 10597), (127, leaf 11775), (230, leaf 11793), (231, leaf 11794), (255, leaf 11777)],
  branch [(0, leaf 11795), (1, leaf 10521), (2, leaf 11796), (3, leaf 11779), (7, leaf 11780), (15, leaf 11781), (31, leaf 11782), (63, leaf 11783), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11879), (2, leaf 11880), (4, leaf 11881), (6, leaf 11882), (32, leaf 11883), (34, leaf 11884), (36, leaf 11885), (38, leaf 10620), (70, leaf 10619), (96, leaf 11886), (98, leaf 11887), (100, leaf 11888), (102, leaf 11846), (166, leaf 11889), (198, leaf 11890), (224, leaf 11891), (226, branch [(0, leaf 14582), (2, leaf 14583)]), (227, branch [(0, leaf 14584), (2, leaf 14585)]), (228, branch [(0, leaf 14586), (4, leaf 14587)]), (229, branch [(0, leaf 14588), (4, leaf 14589)]), (230, branch [(0, leaf 14590), (2, leaf 14591), (4, leaf 14592), (32, leaf 14593)]), (231, branch [(0, leaf 14590), (2, leaf 14594), (4, leaf 14595), (32, leaf 14596)]), (234, leaf 11892), (235, leaf 11893), (237, leaf 11894), (239, leaf 11772), (242, branch [(0, leaf 14582), (2, leaf 14597)]), (243, branch [(0, leaf 14584), (2, leaf 14598)]), (244, branch [(0, leaf 14586), (4, leaf 14599)]), (245, branch [(0, leaf 14588), (4, leaf 14600)]), (246, branch [(0, leaf 14590), (2, leaf 14591), (4, leaf 14592), (32, leaf 14593)]), (247, branch [(0, leaf 14590), (2, leaf 14594), (4, leaf 14595), (32, leaf 14596)]), (255, leaf 11777)],
  branch [(0, leaf 11895), (1, leaf 10521), (2, leaf 11896), (3, leaf 11779), (7, leaf 11780), (15, leaf 11781), (31, leaf 11782), (63, leaf 11783), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11897), (2, leaf 11856), (3, leaf 11798), (4, leaf 11898), (5, leaf 11899), (7, leaf 11799), (15, leaf 11800), (31, leaf 11801), (32, leaf 11900), (63, leaf 11802), (127, leaf 11760), (255, leaf 11761)],
  branch [(0, leaf 11822), (1, leaf 11803), (2, leaf 11823), (3, leaf 11824), (5, leaf 11806), (7, leaf 11825), (13, leaf 10509), (15, leaf 11810), (31, leaf 11812), (34, leaf 11826), (35, leaf 11827), (39, leaf 11828), (63, leaf 11814), (98, leaf 11829), (99, leaf 11830), (103, leaf 11831), (127, leaf 11775), (226, branch [(0, leaf 14556), (2, leaf 14601)]), (227, branch [(0, leaf 14558), (2, leaf 14602)]), (230, branch [(0, leaf 14556), (2, leaf 14603)]), (231, branch [(0, leaf 14561), (2, leaf 14604)]), (242, branch [(0, leaf 14556), (2, leaf 14563)]), (243, branch [(0, leaf 14558), (2, leaf 14602)]), (246, branch [(0, leaf 14556), (2, leaf 14603)]), (247, branch [(0, leaf 14561), (2, leaf 14604)]), (250, leaf 11832), (251, leaf 11833), (255, leaf 11777)],
  branch [(0, leaf 11869), (1, leaf 10521), (3, leaf 11817), (7, leaf 11818), (15, leaf 11819), (31, leaf 11820), (63, leaf 11821), (127, leaf 11760), (128, leaf 11901), (255, leaf 11761)],
  branch [(0, leaf 10611), (1, leaf 10612), (3, leaf 11902), (7, leaf 11903), (15, leaf 11904), (31, leaf 11905), (63, leaf 11906), (127, leaf 11760), (128, leaf 10615), (255, leaf 11761)],
  branch [(0, leaf 11907), (2, leaf 11908), (3, leaf 11755), (4, leaf 11909), (5, leaf 11910), (7, leaf 11756), (15, leaf 11757), (31, leaf 11758), (63, leaf 11759), (127, leaf 11760), (128, leaf 11911), (255, leaf 11761)],
  branch [(0, leaf 11886), (2, leaf 10619), (34, leaf 10620), (98, leaf 11887), (100, leaf 11888), (102, leaf 11846), (128, leaf 11891), (130, leaf 11890), (162, leaf 11889), (226, branch [(0, leaf 14582), (2, leaf 14605)]), (227, branch [(0, leaf 14584), (2, leaf 14606)]), (228, branch [(0, leaf 14586), (4, leaf 14607)]), (229, branch [(0, leaf 14588), (4, leaf 14608)]), (230, branch [(0, leaf 14609), (2, leaf 14610), (4, leaf 14611), (32, leaf 14593)]), (231, branch [(0, leaf 14612), (2, leaf 14613), (4, leaf 14614), (32, leaf 14596)]), (234, leaf 11892), (235, leaf 11893), (237, leaf 11894), (239, leaf 11772), (242, branch [(0, leaf 14582), (2, leaf 14597)]), (243, branch [(0, leaf 14584), (2, leaf 14606)]), (244, branch [(0, leaf 14586), (4, leaf 14599)]), (245, branch [(0, leaf 14588), (4, leaf 14608)]), (246, branch [(0, leaf 14609), (2, leaf 14610), (4, leaf 14611), (32, leaf 14593)]), (247, branch [(0, leaf 14612), (2, leaf 14613), (4, leaf 14614), (32, leaf 14596)]), (255, leaf 11777)],
  branch [(0, leaf 11912), (2, leaf 11896), (3, leaf 11779), (7, leaf 11780), (15, leaf 11781), (31, leaf 11782), (63, leaf 11783), (127, leaf 11760), (128, leaf 11913), (255, leaf 11761)],
  branch [(0, leaf 11846), (128, branch [(0, leaf 14615), (1, leaf 14616), (3, leaf 14617), (7, leaf 14618), (15, leaf 14619), (31, leaf 14620), (63, leaf 14621), (127, leaf 14622), (255, leaf 14623), (511, leaf 14624)]), (129, branch [(0, leaf 14625), (1, leaf 14255), (3, leaf 14626), (7, leaf 14627)]), (130, leaf 11761), (132, leaf 11914), (136, leaf 11777), (144, branch [(0, leaf 14628), (1, leaf 14629), (3, leaf 14630), (7, leaf 14631)]), (145, leaf 10501), (160, branch [(0, leaf 14632), (1, leaf 14633), (3, leaf 14634)]), (161, branch [(0, leaf 14625), (1, leaf 14255), (3, leaf 14634)]), (176, branch [(0, leaf 14628), (1, leaf 14635)]), (192, branch [(0, leaf 14636), (1, leaf 14637), (3, leaf 14638)]), (193, branch [(0, leaf 14625), (1, leaf 14255), (3, leaf 14638)]), (208, branch [(0, leaf 14628), (1, leaf 14639)]), (224, branch [(0, leaf 14632), (1, leaf 14633), (3, leaf 14634)]), (225, branch [(0, leaf 14625), (1, leaf 14255), (3, leaf 14634)]), (240, branch [(0, leaf 14628), (1, leaf 14635)])],
  branch [(0, leaf 11915), (1, leaf 11425), (2, leaf 11916), (3, leaf 11427), (7, leaf 11917), (15, leaf 11509), (31, leaf 11918), (63, leaf 11919), (127, leaf 11920), (255, leaf 11522)],
  branch [(0, leaf 11921), (1, leaf 11922), (2, leaf 11923), (3, leaf 11464), (7, leaf 11465), (15, leaf 11924), (31, leaf 11925)],
  branch [(0, leaf 11467), (1, leaf 11926), (2, leaf 11426), (3, leaf 11483), (7, leaf 11484), (15, leaf 11485), (31, leaf 11927)],
  branch [(0, leaf 11928), (1, leaf 11431), (2, leaf 11929), (3, leaf 11930), (7, leaf 11931), (15, leaf 11932), (31, leaf 11933)],
  branch [(0, leaf 11934), (1, leaf 11922), (2, leaf 11923), (3, leaf 11471), (7, leaf 11472), (15, leaf 11935), (31, leaf 11936), (63, leaf 11937), (127, leaf 11438), (255, leaf 11439)],
  branch [(0, leaf 11474), (1, leaf 11926), (2, leaf 11426), (3, leaf 11427), (7, leaf 11428), (15, leaf 11938), (31, leaf 11939)],
  branch [(0, leaf 11940), (1, leaf 11431), (2, leaf 11941), (3, leaf 11433), (7, leaf 11434), (15, leaf 11435), (31, leaf 11942)],
  branch [(0, leaf 11424), (1, leaf 11926), (2, leaf 11426), (3, leaf 11483), (7, leaf 11484), (15, leaf 11485), (31, leaf 11486), (63, leaf 11487), (127, leaf 11453), (255, leaf 11454)],
  branch [(0, leaf 11943), (1, leaf 11431), (2, leaf 11944), (3, leaf 11433), (7, leaf 11434), (15, leaf 11945)],
  branch [(0, leaf 10693), (1, leaf 11946), (2, leaf 11442), (3, leaf 11448), (7, leaf 11449), (15, leaf 11450), (31, leaf 11927)],
  branch [(0, leaf 11947), (1, leaf 11431), (2, leaf 11948), (3, leaf 11930), (7, leaf 11949)],
  branch [(0, leaf 11934), (1, leaf 11922), (2, leaf 11923), (3, leaf 11950), (7, leaf 11917), (15, leaf 11951), (31, leaf 11952), (63, leaf 11953), (127, leaf 11920), (255, leaf 11522)],
  branch [(0, leaf 11474), (1, leaf 11926), (2, leaf 11426), (3, leaf 11954), (7, leaf 11955), (15, leaf 11956), (31, leaf 11957), (63, leaf 11958), (127, leaf 11959), (255, leaf 11960)],
  branch [(0, leaf 11940), (1, leaf 11431), (2, leaf 11941), (3, leaf 11961), (7, leaf 11962), (15, leaf 11963), (31, leaf 11964)],
  branch [(0, leaf 11424), (1, leaf 11926), (2, leaf 11426), (3, leaf 11483), (7, leaf 11484), (15, leaf 11485), (31, leaf 11486), (63, leaf 11487), (127, leaf 11453), (255, leaf 11454)],
  branch [(0, leaf 11943), (1, leaf 11431), (2, leaf 11944), (3, leaf 11930), (7, leaf 11931), (15, leaf 11932), (31, leaf 11965)],
  branch [(0, leaf 10693), (1, leaf 11946), (2, leaf 11442), (3, leaf 11448), (7, leaf 11449), (15, leaf 11450), (31, leaf 11927)],
  branch [(0, leaf 11947), (1, leaf 11431), (2, leaf 11948), (3, leaf 11961), (7, leaf 11962), (15, leaf 11966)],
  branch [(0, leaf 11424), (1, leaf 11926), (2, leaf 11426), (3, leaf 11950), (7, leaf 11428), (15, leaf 11938), (31, leaf 11967), (63, leaf 11968), (127, leaf 11969), (255, leaf 11970)],
  branch [(0, leaf 10693), (1, leaf 11971), (2, leaf 11442), (3, leaf 11972), (7, leaf 11973), (9, leaf 11974), (15, leaf 11975), (31, leaf 11976), (63, leaf 11977), (127, leaf 11959), (255, leaf 11960)],
  branch [(0, leaf 10693), (1, leaf 11946), (2, leaf 11442), (3, leaf 11448), (7, leaf 11449), (15, leaf 11450), (31, leaf 11451), (63, leaf 11452), (127, leaf 11453), (255, leaf 11454)],
  branch [(0, leaf 11947), (1, leaf 11431), (2, leaf 11948), (3, leaf 11930), (7, leaf 11978), (15, leaf 11979)],
  branch [(0, leaf 10640), (1, leaf 11980), (2, leaf 11981), (3, leaf 11961), (7, leaf 11962), (15, leaf 11966)],
  branch [(0, leaf 11498), (1, leaf 11982), (2, leaf 11499), (3, leaf 11983), (7, leaf 11984), (15, leaf 11985), (31, leaf 11986)],
  branch [(0, leaf 11501), (1, leaf 11425), (2, leaf 11916), (3, leaf 11987), (7, leaf 11988), (15, leaf 11989), (31, leaf 11942)],
  branch [(0, leaf 11502), (1, leaf 11922), (2, leaf 11923), (3, leaf 11464), (7, leaf 11465), (15, leaf 11924), (31, leaf 11925)],
  branch [(0, leaf 11503), (1, leaf 11926), (2, leaf 11426), (3, leaf 11483), (7, leaf 11484), (15, leaf 11485), (31, leaf 11927)],
  branch [(0, leaf 11990), (1, leaf 11431), (2, leaf 11991), (3, leaf 11433), (7, leaf 11992)],
  branch [(0, leaf 11915), (1, leaf 11425), (2, leaf 11916), (3, leaf 11993), (7, leaf 11994), (15, leaf 11995), (31, leaf 11964)],
  branch [(0, leaf 11921), (1, leaf 11922), (2, leaf 11923), (3, leaf 11464), (7, leaf 11465), (15, leaf 11924), (31, leaf 11925)],
  branch [(0, leaf 11467), (1, leaf 11926), (2, leaf 11426), (3, leaf 11483), (7, leaf 11484), (15, leaf 11485), (31, leaf 11927)],
  branch [(0, leaf 11928), (1, leaf 11431), (2, leaf 11929), (3, leaf 11961), (7, leaf 11962), (15, leaf 11996)],
  branch [(0, leaf 11934), (1, leaf 11922), (2, leaf 11923), (3, leaf 11471), (7, leaf 11472), (15, leaf 11935), (31, leaf 11936), (63, leaf 11937), (127, leaf 11438), (255, leaf 11439)],
  branch [(0, leaf 11474), (1, leaf 11926), (2, leaf 11426), (3, leaf 11954), (7, leaf 11955), (15, leaf 11956), (31, leaf 11957), (63, leaf 11958), (127, leaf 11959), (255, leaf 11960)],
  branch [(0, leaf 11940), (1, leaf 11431), (2, leaf 11941), (3, leaf 11433), (7, leaf 11434), (15, leaf 11435), (31, leaf 11942)],
  branch [(0, leaf 11424), (1, leaf 11926), (2, leaf 11426), (3, leaf 11483), (7, leaf 11484), (15, leaf 11485), (31, leaf 11486), (63, leaf 11487), (127, leaf 11453), (255, leaf 11454)],
  branch [(0, leaf 11943), (1, leaf 11431), (2, leaf 11944), (3, leaf 11433), (7, leaf 11434), (15, leaf 11945)],
  branch [(0, leaf 10693), (1, leaf 11946), (2, leaf 11442), (3, leaf 11448), (7, leaf 11449), (15, leaf 11450), (31, leaf 11927)],
  branch [(0, leaf 11947), (1, leaf 11431), (2, leaf 11948), (3, leaf 11961), (7, leaf 11962), (15, leaf 11966)],
  branch [(0, leaf 11506), (1, leaf 11462), (3, leaf 11997), (7, leaf 11998), (15, leaf 11999), (31, leaf 11986), (128, leaf 11507)],
  branch [(0, leaf 11508), (1, leaf 11982), (3, leaf 11983), (7, leaf 11984), (15, leaf 11985), (31, leaf 11986), (128, leaf 11511)],
  branch [(0, leaf 12000), (1, leaf 11425), (3, leaf 11987), (7, leaf 11988), (15, leaf 11989), (31, leaf 11942), (128, leaf 12001)],
  branch [(0, leaf 12002), (1, leaf 11922), (3, leaf 11464), (7, leaf 11465), (15, leaf 11924), (31, leaf 11925), (128, leaf 12003)],
  branch [(0, leaf 11516), (1, leaf 11926), (3, leaf 11483), (7, leaf 11484), (15, leaf 11485), (31, leaf 11927), (128, leaf 11517)],
  branch [(0, leaf 12004), (2, leaf 12005), (3, leaf 11433), (7, leaf 11992), (128, leaf 12006)],
  branch [(0, leaf 12007), (128, branch [(0, leaf 14465), (1, leaf 14466), (3, leaf 14640), (7, leaf 14641)]), (129, branch [(0, leaf 14468), (1, leaf 14642), (3, leaf 14643), (7, leaf 14644)]), (130, leaf 11454), (132, leaf 12008), (136, branch [(0, leaf 14645), (1, leaf 14646), (3, leaf 14647)]), (137, branch [(0, leaf 14468), (1, leaf 14642), (3, leaf 14647)]), (144, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)]), (145, leaf 11522), (152, branch [(0, leaf 14645), (1, leaf 14472), (3, leaf 14473)]), (160, branch [(0, leaf 14474), (1, leaf 14475), (3, leaf 14640), (7, leaf 14648)]), (161, branch [(0, leaf 14468), (1, leaf 14642), (3, leaf 14643), (7, leaf 14644)]), (168, branch [(0, leaf 14645), (1, leaf 14646), (3, leaf 14647)]), (169, branch [(0, leaf 14468), (1, leaf 14642), (3, leaf 14647)]), (176, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)]), (184, branch [(0, leaf 14645), (1, leaf 14472), (3, leaf 14473)]), (192, branch [(0, leaf 14476), (1, leaf 14477), (3, leaf 14649)]), (193, branch [(0, leaf 14468), (1, leaf 14642), (3, leaf 14649)]), (200, leaf 12009), (208, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)]), (224, branch [(0, leaf 14474), (1, leaf 14475), (3, leaf 14649)]), (225, branch [(0, leaf 14468), (1, leaf 14642), (3, leaf 14649)]), (240, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)])],
  branch [(0, leaf 12010), (1, leaf 10726), (2, leaf 10751), (3, leaf 12011), (7, leaf 12012), (15, leaf 12013), (31, leaf 12014)],
  branch [(0, leaf 12015), (1, leaf 10649), (2, leaf 10751), (3, leaf 10733), (7, leaf 10734), (15, leaf 10735), (31, leaf 10736), (63, leaf 10737), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10738), (1, leaf 10739), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 12016), (1, leaf 10649), (2, leaf 12017), (3, leaf 10740), (7, leaf 10741), (15, leaf 10742), (31, leaf 10743), (63, leaf 10744), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 12018), (1, leaf 10669), (2, leaf 12017), (3, leaf 12019), (7, leaf 12020), (15, leaf 12021), (31, leaf 12014)],
  branch [(0, leaf 10658), (1, leaf 10659), (2, leaf 10632), (3, leaf 10686), (7, leaf 10687), (15, leaf 10688), (31, leaf 10689), (63, leaf 10690), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 12022), (1, leaf 10661), (2, leaf 12023), (3, leaf 10707), (7, leaf 10708), (15, leaf 10709), (31, leaf 10710), (63, leaf 10711), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 12018), (1, leaf 10669), (2, leaf 12017), (3, leaf 10671), (7, leaf 10672), (15, leaf 10673), (31, leaf 10674), (63, leaf 10675), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10630), (1, leaf 10631), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10693), (1, leaf 10694), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 12024), (1, leaf 10669), (2, leaf 12025), (3, leaf 12026), (34, leaf 12027), (35, leaf 12028), (98, leaf 12029), (99, leaf 12030), (226, leaf 12031), (227, leaf 12032), (231, leaf 10683), (239, leaf 10684), (255, leaf 10685)],
  branch [(0, leaf 10630), (1, leaf 10631), (2, leaf 10632), (3, leaf 10686), (7, leaf 10687), (15, leaf 10688), (31, leaf 10689), (63, leaf 10690), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10640), (1, leaf 10641), (2, leaf 10642), (3, leaf 10707), (7, leaf 10708), (15, leaf 10709), (31, leaf 10710), (63, leaf 10711), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10693), (1, leaf 10712), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10749), (1, leaf 10750), (2, leaf 10751), (3, leaf 10752), (7, leaf 10753), (15, leaf 10754), (31, leaf 10755), (63, leaf 10756), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 12033), (1, leaf 10726), (2, leaf 12017), (3, leaf 10757), (7, leaf 10758), (15, leaf 10759), (31, leaf 10760), (63, leaf 10761), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 12016), (1, leaf 10649), (2, leaf 12017), (3, leaf 10733), (7, leaf 10734), (15, leaf 10735), (31, leaf 10736), (63, leaf 10737), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 12018), (1, leaf 10669), (2, leaf 12017), (3, leaf 10671), (7, leaf 10672), (15, leaf 10673), (31, leaf 10674), (63, leaf 10675), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10762), (1, leaf 10763), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 12034), (1, leaf 10649), (2, leaf 12035), (3, leaf 10740), (7, leaf 10741), (15, leaf 10742), (31, leaf 10743), (63, leaf 10744), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10658), (1, leaf 10659), (2, leaf 10632), (3, leaf 10686), (7, leaf 10687), (15, leaf 10688), (31, leaf 10689), (63, leaf 10690), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 12036), (2, leaf 12037), (3, leaf 10707), (4, leaf 12038), (7, leaf 10708), (15, leaf 10709), (31, leaf 10710), (63, leaf 10711), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 12024), (1, leaf 10669), (2, leaf 12039), (3, leaf 10671), (7, leaf 10672), (15, leaf 10673), (31, leaf 10674), (63, leaf 10675), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10630), (1, leaf 10631), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10764), (1, leaf 10765), (3, leaf 10766), (7, leaf 10767), (15, leaf 10768), (31, leaf 10769), (63, leaf 10770), (127, leaf 10676), (128, leaf 10771), (255, leaf 10677)],
  branch [(0, leaf 12040), (2, leaf 12041), (3, leaf 10757), (7, leaf 10758), (15, leaf 10759), (31, leaf 10760), (63, leaf 10761), (127, leaf 10691), (128, leaf 12042), (255, leaf 10692)],
  branch [(0, leaf 12043), (2, leaf 12044), (3, leaf 10733), (7, leaf 10734), (15, leaf 10735), (31, leaf 10736), (63, leaf 10737), (127, leaf 10676), (128, leaf 12045), (255, leaf 10677)],
  branch [(0, leaf 10776), (1, leaf 10633), (5, leaf 12046), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (128, leaf 10778), (255, leaf 10677)],
  branch [(0, leaf 12047), (128, branch [(0, leaf 14294), (1, leaf 14295), (3, leaf 14296), (7, leaf 14297), (15, leaf 14298), (31, leaf 14299), (63, leaf 14300), (127, leaf 14301), (255, leaf 14302), (511, leaf 14303)]), (129, branch [(0, leaf 14304), (1, leaf 14305), (3, leaf 14306), (7, leaf 14307)]), (130, leaf 10677), (132, leaf 12048), (136, leaf 12049), (144, branch [(0, leaf 14308), (1, leaf 14650)]), (145, leaf 10657), (160, branch [(0, leaf 14310), (1, leaf 14311), (3, leaf 14312)]), (161, branch [(0, leaf 14304), (1, leaf 14305), (3, leaf 14312)]), (176, branch [(0, leaf 14308), (1, leaf 14651)]), (192, branch [(0, leaf 14314), (1, leaf 14315), (3, leaf 14316)]), (193, branch [(0, leaf 14304), (1, leaf 14305), (3, leaf 14316)]), (208, branch [(0, leaf 14308), (1, leaf 14652)]), (224, branch [(0, leaf 14310), (1, leaf 14311), (3, leaf 14312)]), (225, branch [(0, leaf 14304), (1, leaf 14305), (3, leaf 14312)]), (240, branch [(0, leaf 14308), (1, leaf 14651)])],
  branch [(0, leaf 12050), (1, leaf 11441), (2, leaf 12051), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 12052), (63, leaf 12053), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12055), (1, leaf 12056), (2, leaf 12057), (3, leaf 12058), (5, leaf 12059), (6, leaf 12060), (7, leaf 12061), (11, leaf 12062), (13, leaf 12063), (14, leaf 12064), (15, leaf 11490), (23, leaf 12065), (31, leaf 12066), (55, leaf 12067), (63, leaf 12068), (119, leaf 12069), (127, leaf 12070), (247, leaf 12071), (255, leaf 11521)],
  branch [(0, leaf 12072), (1, leaf 11488), (2, leaf 12073), (3, leaf 11468), (7, leaf 11475), (15, leaf 11476), (31, leaf 12074), (63, leaf 12075), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12076), (1, leaf 12077), (2, leaf 12078), (3, leaf 12079), (5, leaf 12080), (6, leaf 12081), (7, leaf 12082), (11, leaf 12083), (13, leaf 12084), (14, leaf 12064), (15, leaf 11490), (23, leaf 12085), (31, leaf 12066), (55, leaf 12086), (63, leaf 12068), (119, leaf 12087), (127, leaf 12070), (247, leaf 12088), (255, leaf 11521)],
  branch [(0, leaf 12089), (1, leaf 11441), (2, leaf 12073), (3, leaf 11468), (7, leaf 11475), (15, leaf 11476), (31, leaf 12074), (63, leaf 12075), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12090), (1, leaf 12091), (2, leaf 12092), (3, leaf 12093), (5, leaf 12094), (6, leaf 12095), (7, leaf 12096), (11, leaf 12062), (13, leaf 12063), (14, leaf 12097), (15, leaf 12098), (23, leaf 12099), (31, leaf 12100), (55, leaf 12101), (63, leaf 12102), (119, leaf 12069), (127, leaf 12070), (247, leaf 12071), (255, leaf 11521)],
  branch [(0, leaf 12103), (1, leaf 11488), (2, leaf 11981), (3, leaf 11443), (7, leaf 11444), (15, leaf 11445), (31, leaf 12104), (63, leaf 12105), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12076), (1, leaf 12077), (2, leaf 12078), (3, leaf 12079), (5, leaf 12080), (6, leaf 12060), (7, leaf 12106), (11, leaf 12083), (13, leaf 12084), (14, leaf 12064), (15, leaf 11490), (23, leaf 12085), (31, leaf 12066), (55, leaf 12086), (63, leaf 12068), (119, leaf 12087), (127, leaf 12070), (247, leaf 12088), (255, leaf 11521)],
  branch [(0, leaf 12090), (1, leaf 12107), (2, leaf 12092), (3, leaf 12108), (6, leaf 12095), (7, leaf 12109), (14, leaf 12097), (15, leaf 12098), (17, leaf 12110), (19, leaf 12111), (23, leaf 12112), (31, leaf 12100), (63, leaf 12102), (81, leaf 12113), (83, leaf 12114), (87, leaf 12115), (127, leaf 12070), (209, branch [(0, leaf 14653), (1, leaf 14654)]), (211, branch [(0, leaf 14655), (1, leaf 14656)]), (213, branch [(0, leaf 14653), (1, leaf 14657)]), (215, branch [(0, leaf 14658), (1, leaf 14659)]), (241, branch [(0, leaf 14653), (1, leaf 14654)]), (243, branch [(0, leaf 14655), (1, leaf 14656)]), (245, branch [(0, leaf 14653), (1, leaf 14657)]), (247, branch [(0, leaf 14658), (1, leaf 14659)]), (249, leaf 12116), (251, leaf 12117), (255, leaf 11521)],
  branch [(0, leaf 12103), (1, leaf 11494), (2, leaf 11981), (17, leaf 11495), (81, leaf 11496), (209, branch [(0, leaf 14462), (1, leaf 14660)]), (211, leaf 11443), (213, leaf 11497), (215, leaf 11444), (217, branch [(0, leaf 14462), (1, leaf 14464)]), (223, leaf 12104), (241, branch [(0, leaf 14462), (1, leaf 14660)]), (249, branch [(0, leaf 14462), (1, leaf 14464)]), (255, leaf 11519)],
  branch [(0, leaf 12103), (1, leaf 12118), (2, leaf 12119), (3, leaf 12120), (6, leaf 12121), (7, leaf 12122), (14, leaf 12123), (15, leaf 12124), (17, leaf 12125), (19, leaf 12126), (23, leaf 12127), (31, leaf 12128), (81, leaf 12129), (83, leaf 12130), (87, leaf 12131), (95, leaf 12132), (209, branch [(0, leaf 14661), (1, leaf 14662), (17, leaf 14663), (81, leaf 14664), (209, leaf 14665), (465, branch [(0, leaf 7493), (1, leaf 7494)]), (467, leaf 14666), (469, leaf 14667), (473, leaf 14668), (497, branch [(0, leaf 7493), (1, leaf 7494)])]), (211, branch [(0, leaf 14669), (1, leaf 14670)]), (213, branch [(0, leaf 14661), (1, leaf 14671)]), (215, branch [(0, leaf 14672), (1, leaf 14673)]), (217, branch [(0, leaf 14661), (1, leaf 14464)]), (219, branch [(0, leaf 14669), (1, leaf 14670)]), (221, branch [(0, leaf 14661), (1, leaf 14671)]), (223, branch [(0, leaf 14674), (1, leaf 14675)]), (241, branch [(0, leaf 14661), (1, leaf 14662), (17, leaf 14663), (81, leaf 14664), (209, leaf 14665), (465, branch [(0, leaf 7493), (1, leaf 7494)]), (467, leaf 14666), (469, leaf 14667), (473, leaf 14668), (497, branch [(0, leaf 7493), (1, leaf 7494)])]), (243, branch [(0, leaf 14669), (1, leaf 14670)]), (245, branch [(0, leaf 14661), (1, leaf 14671)]), (247, branch [(0, leaf 14672), (1, leaf 14673)]), (249, branch [(0, leaf 14661), (1, leaf 14464)]), (251, branch [(0, leaf 14669), (1, leaf 14670)]), (253, branch [(0, leaf 14661), (1, leaf 14671)]), (255, branch [(0, leaf 14674), (1, leaf 14676), (3, leaf 14677)])],
  branch [(0, leaf 11498), (1, leaf 11488), (2, leaf 12133), (3, leaf 12134), (7, leaf 12135), (15, leaf 12136), (31, leaf 12137), (63, leaf 12138), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12139), (1, leaf 11441), (2, leaf 12051), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 12052), (63, leaf 12053), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12140), (1, leaf 12056), (2, leaf 12141), (3, leaf 12058), (5, leaf 12059), (6, leaf 12081), (7, leaf 12061), (11, leaf 12062), (13, leaf 12063), (14, leaf 12064), (15, leaf 11490), (23, leaf 12065), (31, leaf 12066), (55, leaf 12067), (63, leaf 12068), (119, leaf 12069), (127, leaf 12070), (247, leaf 12071), (255, leaf 11521)],
  branch [(0, leaf 12142), (1, leaf 11488), (2, leaf 12073), (3, leaf 11468), (7, leaf 11475), (15, leaf 11476), (31, leaf 12074), (63, leaf 12075), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12050), (1, leaf 11441), (2, leaf 12051), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 12052), (63, leaf 12053), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12055), (1, leaf 12143), (2, leaf 12057), (3, leaf 12144), (6, leaf 12060), (7, leaf 12145), (14, leaf 12064), (15, leaf 11490), (17, leaf 12146), (19, leaf 12147), (23, leaf 12148), (31, leaf 12066), (63, leaf 12068), (81, leaf 12149), (83, leaf 12150), (87, leaf 12151), (127, leaf 12070), (209, branch [(0, leaf 14678), (1, leaf 14679)]), (211, branch [(0, leaf 14680), (1, leaf 14681)]), (213, branch [(0, leaf 14678), (1, leaf 14682)]), (215, branch [(0, leaf 14683), (1, leaf 14684)]), (241, branch [(0, leaf 14678), (1, leaf 14679)]), (243, branch [(0, leaf 14680), (1, leaf 14681)]), (245, branch [(0, leaf 14678), (1, leaf 14682)]), (247, branch [(0, leaf 14683), (1, leaf 14684)]), (249, leaf 12152), (251, leaf 12153), (255, leaf 11521)],
  branch [(0, leaf 12072), (1, leaf 12154), (2, leaf 12073), (17, leaf 12155), (81, leaf 11496), (209, branch [(0, leaf 14685), (1, leaf 14654)]), (211, leaf 11468), (213, leaf 12156), (215, leaf 11475), (217, leaf 12116), (223, leaf 12074), (241, branch [(0, leaf 14685), (1, leaf 14654)]), (255, leaf 11519)],
  branch [(0, leaf 12076), (1, leaf 12077), (2, leaf 12078), (3, leaf 12079), (5, leaf 12080), (6, leaf 12157), (7, leaf 12085), (11, leaf 12083), (13, leaf 12084), (15, leaf 11490), (31, leaf 12066), (38, leaf 12158), (39, leaf 12086), (63, leaf 12068), (102, leaf 12159), (103, leaf 12087), (127, leaf 12070), (230, leaf 12160), (231, leaf 12088), (255, leaf 11521)],
  branch [(0, leaf 12089), (1, leaf 11441), (2, leaf 12073), (3, leaf 11468), (7, leaf 11475), (15, leaf 11476), (31, leaf 12074), (63, leaf 12075), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12161), (1, leaf 12162), (2, leaf 12051), (3, leaf 11479), (7, leaf 11480), (15, leaf 11481), (31, leaf 12163), (63, leaf 12164), (127, leaf 12054), (255, leaf 11519)],
  branch [(0, leaf 12090), (1, leaf 12107), (2, leaf 12092), (3, leaf 12108), (6, leaf 12095), (7, leaf 12109), (14, leaf 12097), (15, leaf 12098), (17, leaf 12110), (19, leaf 12111), (23, leaf 12112), (31, leaf 12100), (63, leaf 12102), (81, leaf 12113), (83, leaf 12114), (87, leaf 12115), (127, leaf 12070), (209, branch [(0, leaf 14653), (1, leaf 14654)]), (211, branch [(0, leaf 14655), (1, leaf 14656)]), (213, branch [(0, leaf 14653), (1, leaf 14686)]), (215, branch [(0, leaf 14658), (1, leaf 14659)]), (241, branch [(0, leaf 14653), (1, leaf 14654)]), (243, branch [(0, leaf 14655), (1, leaf 14656)]), (245, branch [(0, leaf 14653), (1, leaf 14686)]), (247, branch [(0, leaf 14658), (1, leaf 14659)]), (249, leaf 12116), (251, leaf 12117), (255, leaf 11521)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 2048) (leaf 0))

private theorem checked2048_2052 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2052) :
    checkRoot i = true :=
  checkBlock_sound (start := 2048) (count := 4) (by decide +kernel) i hl hh
private theorem checked2052_2056 (i : Nat) (hl : 2052 ≤ i) (hh : i < 2056) :
    checkRoot i = true :=
  checkBlock_sound (start := 2052) (count := 4) (by decide +kernel) i hl hh
private theorem checked2048_2056 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2056) :
    checkRoot i = true :=
  replay_split checked2048_2052 checked2052_2056 i hl hh
private theorem checked2056_2060 (i : Nat) (hl : 2056 ≤ i) (hh : i < 2060) :
    checkRoot i = true :=
  checkBlock_sound (start := 2056) (count := 4) (by decide +kernel) i hl hh
private theorem checked2060_2064 (i : Nat) (hl : 2060 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  checkBlock_sound (start := 2060) (count := 4) (by decide +kernel) i hl hh
private theorem checked2056_2064 (i : Nat) (hl : 2056 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  replay_split checked2056_2060 checked2060_2064 i hl hh
private theorem checked2048_2064 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  replay_split checked2048_2056 checked2056_2064 i hl hh
private theorem checked2064_2068 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2068) :
    checkRoot i = true :=
  checkBlock_sound (start := 2064) (count := 4) (by decide +kernel) i hl hh
private theorem checked2068_2072 (i : Nat) (hl : 2068 ≤ i) (hh : i < 2072) :
    checkRoot i = true :=
  checkBlock_sound (start := 2068) (count := 4) (by decide +kernel) i hl hh
private theorem checked2064_2072 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2072) :
    checkRoot i = true :=
  replay_split checked2064_2068 checked2068_2072 i hl hh
private theorem checked2072_2076 (i : Nat) (hl : 2072 ≤ i) (hh : i < 2076) :
    checkRoot i = true :=
  checkBlock_sound (start := 2072) (count := 4) (by decide +kernel) i hl hh
private theorem checked2076_2080 (i : Nat) (hl : 2076 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  checkBlock_sound (start := 2076) (count := 4) (by decide +kernel) i hl hh
private theorem checked2072_2080 (i : Nat) (hl : 2072 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2072_2076 checked2076_2080 i hl hh
private theorem checked2064_2080 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2064_2072 checked2072_2080 i hl hh
private theorem checked2048_2080 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2048_2064 checked2064_2080 i hl hh
private theorem checked2080_2084 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2084) :
    checkRoot i = true :=
  checkBlock_sound (start := 2080) (count := 4) (by decide +kernel) i hl hh
private theorem checked2084_2088 (i : Nat) (hl : 2084 ≤ i) (hh : i < 2088) :
    checkRoot i = true :=
  checkBlock_sound (start := 2084) (count := 4) (by decide +kernel) i hl hh
private theorem checked2080_2088 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2088) :
    checkRoot i = true :=
  replay_split checked2080_2084 checked2084_2088 i hl hh
private theorem checked2088_2092 (i : Nat) (hl : 2088 ≤ i) (hh : i < 2092) :
    checkRoot i = true :=
  checkBlock_sound (start := 2088) (count := 4) (by decide +kernel) i hl hh
private theorem checked2092_2096 (i : Nat) (hl : 2092 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  checkBlock_sound (start := 2092) (count := 4) (by decide +kernel) i hl hh
private theorem checked2088_2096 (i : Nat) (hl : 2088 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  replay_split checked2088_2092 checked2092_2096 i hl hh
private theorem checked2080_2096 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  replay_split checked2080_2088 checked2088_2096 i hl hh
private theorem checked2096_2100 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2100) :
    checkRoot i = true :=
  checkBlock_sound (start := 2096) (count := 4) (by decide +kernel) i hl hh
private theorem checked2100_2104 (i : Nat) (hl : 2100 ≤ i) (hh : i < 2104) :
    checkRoot i = true :=
  checkBlock_sound (start := 2100) (count := 4) (by decide +kernel) i hl hh
private theorem checked2096_2104 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2104) :
    checkRoot i = true :=
  replay_split checked2096_2100 checked2100_2104 i hl hh
private theorem checked2104_2108 (i : Nat) (hl : 2104 ≤ i) (hh : i < 2108) :
    checkRoot i = true :=
  checkBlock_sound (start := 2104) (count := 4) (by decide +kernel) i hl hh
private theorem checked2108_2112 (i : Nat) (hl : 2108 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  checkBlock_sound (start := 2108) (count := 4) (by decide +kernel) i hl hh
private theorem checked2104_2112 (i : Nat) (hl : 2104 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2104_2108 checked2108_2112 i hl hh
private theorem checked2096_2112 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2096_2104 checked2104_2112 i hl hh
private theorem checked2080_2112 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2080_2096 checked2096_2112 i hl hh
private theorem checked2048_2112 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2048_2080 checked2080_2112 i hl hh
private theorem checked2112_2116 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2116) :
    checkRoot i = true :=
  checkBlock_sound (start := 2112) (count := 4) (by decide +kernel) i hl hh
private theorem checked2116_2120 (i : Nat) (hl : 2116 ≤ i) (hh : i < 2120) :
    checkRoot i = true :=
  checkBlock_sound (start := 2116) (count := 4) (by decide +kernel) i hl hh
private theorem checked2112_2120 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2120) :
    checkRoot i = true :=
  replay_split checked2112_2116 checked2116_2120 i hl hh
private theorem checked2120_2124 (i : Nat) (hl : 2120 ≤ i) (hh : i < 2124) :
    checkRoot i = true :=
  checkBlock_sound (start := 2120) (count := 4) (by decide +kernel) i hl hh
private theorem checked2124_2128 (i : Nat) (hl : 2124 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  checkBlock_sound (start := 2124) (count := 4) (by decide +kernel) i hl hh
private theorem checked2120_2128 (i : Nat) (hl : 2120 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  replay_split checked2120_2124 checked2124_2128 i hl hh
private theorem checked2112_2128 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  replay_split checked2112_2120 checked2120_2128 i hl hh
private theorem checked2128_2132 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2132) :
    checkRoot i = true :=
  checkBlock_sound (start := 2128) (count := 4) (by decide +kernel) i hl hh
private theorem checked2132_2136 (i : Nat) (hl : 2132 ≤ i) (hh : i < 2136) :
    checkRoot i = true :=
  checkBlock_sound (start := 2132) (count := 4) (by decide +kernel) i hl hh
private theorem checked2128_2136 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2136) :
    checkRoot i = true :=
  replay_split checked2128_2132 checked2132_2136 i hl hh
private theorem checked2136_2140 (i : Nat) (hl : 2136 ≤ i) (hh : i < 2140) :
    checkRoot i = true :=
  checkBlock_sound (start := 2136) (count := 4) (by decide +kernel) i hl hh
private theorem checked2140_2144 (i : Nat) (hl : 2140 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  checkBlock_sound (start := 2140) (count := 4) (by decide +kernel) i hl hh
private theorem checked2136_2144 (i : Nat) (hl : 2136 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2136_2140 checked2140_2144 i hl hh
private theorem checked2128_2144 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2128_2136 checked2136_2144 i hl hh
private theorem checked2112_2144 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2112_2128 checked2128_2144 i hl hh
private theorem checked2144_2148 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2148) :
    checkRoot i = true :=
  checkBlock_sound (start := 2144) (count := 4) (by decide +kernel) i hl hh
private theorem checked2148_2152 (i : Nat) (hl : 2148 ≤ i) (hh : i < 2152) :
    checkRoot i = true :=
  checkBlock_sound (start := 2148) (count := 4) (by decide +kernel) i hl hh
private theorem checked2144_2152 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2152) :
    checkRoot i = true :=
  replay_split checked2144_2148 checked2148_2152 i hl hh
private theorem checked2152_2156 (i : Nat) (hl : 2152 ≤ i) (hh : i < 2156) :
    checkRoot i = true :=
  checkBlock_sound (start := 2152) (count := 4) (by decide +kernel) i hl hh
private theorem checked2156_2160 (i : Nat) (hl : 2156 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  checkBlock_sound (start := 2156) (count := 4) (by decide +kernel) i hl hh
private theorem checked2152_2160 (i : Nat) (hl : 2152 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  replay_split checked2152_2156 checked2156_2160 i hl hh
private theorem checked2144_2160 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  replay_split checked2144_2152 checked2152_2160 i hl hh
private theorem checked2160_2164 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2164) :
    checkRoot i = true :=
  checkBlock_sound (start := 2160) (count := 4) (by decide +kernel) i hl hh
private theorem checked2164_2168 (i : Nat) (hl : 2164 ≤ i) (hh : i < 2168) :
    checkRoot i = true :=
  checkBlock_sound (start := 2164) (count := 4) (by decide +kernel) i hl hh
private theorem checked2160_2168 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2168) :
    checkRoot i = true :=
  replay_split checked2160_2164 checked2164_2168 i hl hh
private theorem checked2168_2172 (i : Nat) (hl : 2168 ≤ i) (hh : i < 2172) :
    checkRoot i = true :=
  checkBlock_sound (start := 2168) (count := 4) (by decide +kernel) i hl hh
private theorem checked2172_2176 (i : Nat) (hl : 2172 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  checkBlock_sound (start := 2172) (count := 4) (by decide +kernel) i hl hh
private theorem checked2168_2176 (i : Nat) (hl : 2168 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2168_2172 checked2172_2176 i hl hh
private theorem checked2160_2176 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2160_2168 checked2168_2176 i hl hh
private theorem checked2144_2176 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2144_2160 checked2160_2176 i hl hh
private theorem checked2112_2176 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2112_2144 checked2144_2176 i hl hh
private theorem checked2048_2176 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2048_2112 checked2112_2176 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2048 ≤ i)
    (hh : i < 2176) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2048_2176 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2048
