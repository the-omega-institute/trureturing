/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots3584
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 3584. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3584

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 17647), (1, leaf 17648), (2, leaf 17630), (3, leaf 17649), (7, leaf 17650), (15, leaf 17651)],
  branch [(0, leaf 17652), (1, leaf 17641), (2, leaf 17642), (3, leaf 17624)],
  branch [(0, leaf 17621), (1, leaf 17622), (2, leaf 17623), (3, leaf 17624)],
  branch [(0, leaf 17653), (1, leaf 17654), (2, leaf 17642), (3, leaf 17655), (7, leaf 17656), (15, leaf 17657)],
  branch [(0, leaf 17658), (1, leaf 17659), (2, leaf 17660), (3, leaf 17661), (7, leaf 17662), (15, leaf 17635)],
  branch [(0, leaf 17663), (1, leaf 17622), (2, leaf 17646), (3, leaf 17664), (7, leaf 17639)],
  branch [(0, leaf 17665), (1, leaf 17622), (2, leaf 17666), (3, leaf 17624)],
  branch [(0, leaf 17667), (1, leaf 17668), (3, leaf 17624), (128, leaf 17669)],
  branch [(0, leaf 17670), (1, leaf 17629), (3, leaf 17624), (128, leaf 17671)],
  branch [(0, leaf 17672), (1, leaf 17641), (3, leaf 17624), (128, leaf 17673)],
  branch [(0, leaf 17674), (2, leaf 17646), (3, leaf 17624), (128, leaf 17675)],
  branch [(0, leaf 17676), (1, leaf 17677), (2, leaf 17678), (3, leaf 17679)],
  branch [(0, leaf 17463), (1, leaf 17680), (2, leaf 17681), (3, leaf 17682)],
  branch [(0, leaf 17191), (1, leaf 17683), (2, leaf 17684), (3, leaf 17679)],
  branch [(0, leaf 17685), (1, leaf 17686), (2, leaf 17687), (3, leaf 17688), (7, leaf 17689), (15, leaf 17690)],
  branch [(0, leaf 17691), (1, leaf 17692), (2, leaf 17693), (3, leaf 17682)],
  branch [(0, leaf 17445), (1, leaf 17694), (2, leaf 17695), (3, leaf 17679)],
  branch [(0, leaf 17696), (1, leaf 17697), (3, leaf 17682), (4, leaf 17698)],
  branch [(0, leaf 17699), (1, leaf 17700), (2, leaf 17684), (3, leaf 17701), (7, leaf 17702), (15, leaf 17703)],
  branch [(0, leaf 17704), (1, leaf 17686), (3, leaf 17688), (7, leaf 17689), (15, leaf 17690), (64, leaf 17705)],
  branch [(0, leaf 17706), (1, leaf 17692), (2, leaf 17693), (3, leaf 17682)],
  branch [(0, leaf 17707), (1, leaf 17708), (3, leaf 17709), (4, leaf 17710), (7, leaf 17711), (15, leaf 17712)],
  branch [(0, leaf 17713), (1, leaf 17697), (3, leaf 17682), (4, leaf 17714)],
  branch [(0, leaf 17715), (1, leaf 17716), (3, leaf 17717), (7, leaf 17718), (15, leaf 17719), (64, leaf 17705)],
  branch [(0, leaf 17720), (1, leaf 17721), (2, leaf 17693), (3, leaf 17722), (7, leaf 17723), (15, leaf 17703)],
  branch [(0, leaf 17724), (1, leaf 17694), (2, leaf 17695), (3, leaf 17679)],
  branch [(0, leaf 17676), (1, leaf 17677), (2, leaf 17678), (3, leaf 17679)],
  branch [(0, leaf 17725), (1, leaf 17692), (2, leaf 17693), (3, leaf 17726), (7, leaf 17727), (15, leaf 17728)],
  branch [(0, leaf 17729), (1, leaf 17694), (2, leaf 17695), (3, leaf 17730), (7, leaf 17731), (15, leaf 17732)],
  branch [(0, leaf 17733), (1, leaf 17697), (3, leaf 17734), (7, leaf 17735), (15, leaf 17690), (64, leaf 17736)],
  branch [(0, leaf 17433), (1, leaf 17697), (2, leaf 17737), (3, leaf 17682)],
  branch [(0, leaf 17738), (1, leaf 17677), (3, leaf 17679), (4, leaf 17739)],
  branch [(0, leaf 17740), (1, leaf 17741), (3, leaf 17682), (128, leaf 17742)],
  branch [(0, leaf 17743), (1, leaf 17680), (3, leaf 17682), (128, leaf 17744)],
  branch [(0, leaf 17745), (1, leaf 17683), (3, leaf 17679), (128, leaf 17746)],
  branch [(0, leaf 17747), (1, leaf 17686), (3, leaf 17688), (7, leaf 17689), (15, leaf 17690), (64, leaf 17705), (128, leaf 17748)],
  branch [(0, leaf 17749), (1, leaf 17692), (3, leaf 17682), (128, leaf 17750)],
  branch [(0, leaf 17751), (1, leaf 17694), (3, leaf 17679), (128, leaf 17752)],
  branch [(0, leaf 17753), (2, leaf 17754), (3, leaf 17682), (128, leaf 17755)],
  branch [(0, leaf 17756), (128, branch [(0, leaf 16480), (1, leaf 16481), (3, leaf 16482)]), (129, leaf 17757), (130, leaf 17758), (132, leaf 17759), (136, leaf 17760), (144, branch [(0, leaf 16483), (1, leaf 16481), (3, leaf 16482)]), (160, branch [(0, leaf 16484), (1, leaf 16481), (3, leaf 16482)]), (176, branch [(0, leaf 16483), (1, leaf 16481), (3, leaf 16482)]), (192, branch [(0, leaf 16485), (1, leaf 16481), (3, leaf 16482)]), (208, branch [(0, leaf 16483), (1, leaf 16481), (3, leaf 16482)]), (224, branch [(0, leaf 16484), (1, leaf 16481), (3, leaf 16482)]), (240, branch [(0, leaf 16483), (1, leaf 16481), (3, leaf 16482)])],
  branch [(0, leaf 17077), (1, leaf 17761), (2, leaf 17079), (3, leaf 17762)],
  branch [(0, leaf 17763), (1, leaf 17764), (3, leaf 17762), (4, leaf 17765)],
  branch [(0, leaf 17766), (1, leaf 17767), (2, leaf 17060), (3, leaf 17762)],
  branch [(0, leaf 17768), (1, leaf 17769), (2, leaf 17770), (3, leaf 17771), (7, leaf 17772), (15, leaf 16840)],
  branch [(0, leaf 17773), (1, leaf 17774), (2, leaf 17770), (3, leaf 17775)],
  branch [(0, leaf 17445), (1, leaf 17776), (2, leaf 17043), (3, leaf 17762)],
  branch [(0, leaf 17777), (1, leaf 17761), (3, leaf 17762), (4, leaf 17778)],
  branch [(0, leaf 17779), (2, leaf 17780), (3, leaf 17762), (4, leaf 17781)],
  branch [(0, leaf 17077), (1, leaf 17761), (2, leaf 17079), (3, leaf 17762)],
  branch [(0, leaf 17782), (1, leaf 17783), (2, leaf 17784), (3, leaf 17785), (7, leaf 17786), (15, leaf 16840)],
  branch [(0, leaf 17096), (1, leaf 17406), (3, leaf 17762), (128, leaf 17097)],
  branch [(0, leaf 17787), (2, leaf 17788), (3, leaf 17762), (128, leaf 17789)],
  branch [(0, leaf 17790), (1, leaf 17767), (3, leaf 17762), (128, leaf 17791)],
  branch [(0, leaf 17792), (1, leaf 17769), (2, leaf 17793), (3, leaf 17771), (7, leaf 17772), (15, leaf 16840), (128, leaf 17794)],
  branch [(0, leaf 17795), (2, leaf 17796), (3, leaf 17775), (128, leaf 17797)],
  branch [(0, leaf 17798), (1, leaf 17776), (3, leaf 17762), (128, leaf 17799)],
  branch [(0, leaf 17104), (2, leaf 17784), (3, leaf 17762), (128, leaf 17106)],
  branch [(0, leaf 17800), (128, branch [(0, leaf 16376), (1, leaf 16486), (3, leaf 16487)]), (129, leaf 17801), (130, leaf 17109), (132, leaf 17802), (136, leaf 17803), (144, branch [(0, leaf 16379), (1, leaf 16488)]), (160, branch [(0, leaf 16381), (1, leaf 16489)]), (176, branch [(0, leaf 16379), (1, leaf 16488)]), (192, branch [(0, leaf 16383), (1, leaf 16486), (3, leaf 16487)]), (208, branch [(0, leaf 16379), (1, leaf 16488)]), (224, branch [(0, leaf 16381), (1, leaf 16489)]), (240, branch [(0, leaf 16379), (1, leaf 16488)])],
  branch [(0, leaf 17804), (1, leaf 17805), (2, leaf 17806), (3, leaf 17807), (7, leaf 17808), (15, leaf 17809)],
  branch [(0, leaf 17810), (1, leaf 17811), (2, leaf 17812), (3, leaf 17813), (7, leaf 17814), (15, leaf 17815)],
  branch [(0, leaf 17816), (1, leaf 17817), (2, leaf 17818), (3, leaf 17819), (7, leaf 17820), (15, leaf 17815)],
  branch [(0, leaf 17821), (1, leaf 17822), (2, leaf 17823), (3, leaf 17824), (6, leaf 17825), (7, leaf 17826), (14, leaf 17827), (15, leaf 17828), (17, leaf 17829), (19, leaf 17830), (23, leaf 16981), (31, leaf 17831), (61, leaf 17832), (63, leaf 17833), (83, leaf 17834), (87, leaf 17835), (127, leaf 17836), (211, leaf 17837), (215, leaf 17838), (255, leaf 17839)],
  branch [(0, leaf 17840), (1, leaf 17841), (2, leaf 17812), (3, leaf 17842), (7, leaf 17843), (15, leaf 17844)],
  branch [(0, leaf 17845), (1, leaf 17846), (2, leaf 17806), (3, leaf 17847), (7, leaf 17848), (15, leaf 17809)],
  branch [(0, leaf 17849), (1, leaf 17805), (2, leaf 17812), (3, leaf 17807), (7, leaf 17808), (15, leaf 17815)],
  branch [(0, leaf 17850), (1, leaf 17817), (2, leaf 17818), (3, leaf 17819), (7, leaf 17820), (15, leaf 17815)],
  branch [(0, leaf 17851), (1, leaf 17805), (2, leaf 17852), (3, leaf 17807), (7, leaf 17808), (15, leaf 17815)],
  branch [(0, leaf 17853), (1, leaf 17854), (2, leaf 17855), (3, leaf 17856), (19, leaf 17857), (33, leaf 17858), (35, leaf 17859), (38, leaf 17860), (39, leaf 17861), (47, leaf 17828), (63, leaf 17833), (83, leaf 17862), (97, leaf 17863), (99, leaf 17864), (102, leaf 17865), (103, leaf 17866), (127, leaf 17836), (211, leaf 17867), (225, branch [(0, leaf 16490), (1, leaf 16491)]), (227, branch [(0, leaf 16492), (1, leaf 16493)]), (229, branch [(0, leaf 16490), (1, leaf 16494)]), (230, leaf 17868), (231, branch [(0, leaf 16495), (1, leaf 16496), (2, leaf 16497)]), (241, branch [(0, leaf 16490), (1, leaf 16498)]), (243, branch [(0, leaf 16492), (1, leaf 16493)]), (245, branch [(0, leaf 16490), (1, leaf 16494)]), (247, branch [(0, leaf 16495), (1, leaf 16496), (2, leaf 16497)]), (249, leaf 17869), (251, leaf 17870), (255, leaf 17839)],
  branch [(0, leaf 17871), (1, leaf 17805), (2, leaf 17818), (3, leaf 17807), (7, leaf 17808), (15, leaf 17815)],
  branch [(0, leaf 17872), (1, leaf 17805), (2, leaf 17852), (3, leaf 17807), (7, leaf 17808), (15, leaf 17844)],
  branch [(0, leaf 17804), (1, leaf 17805), (2, leaf 17806), (3, leaf 17807), (7, leaf 17808), (15, leaf 17809)],
  branch [(0, leaf 17873), (1, leaf 17668), (3, leaf 17874), (7, leaf 17875), (15, leaf 17815), (128, leaf 17876)],
  branch [(0, leaf 17865), (1, leaf 17817), (3, leaf 17819), (7, leaf 17820), (15, leaf 17815), (128, leaf 17877)],
  branch [(0, leaf 17311), (1, leaf 17878), (2, leaf 17312), (3, leaf 17879), (5, leaf 17880), (6, leaf 17314), (7, leaf 17315), (11, leaf 17316), (13, leaf 17293), (14, leaf 17317), (15, leaf 17294), (23, leaf 17318), (31, leaf 17296), (55, leaf 17319), (63, leaf 17298), (119, leaf 17320), (127, leaf 17284), (247, leaf 17321), (255, leaf 17285)],
  branch [(0, leaf 17353), (1, leaf 17881), (2, leaf 17882), (3, leaf 17883), (5, leaf 17884), (6, leaf 17885), (7, leaf 17886), (11, leaf 17887), (13, leaf 17888), (14, leaf 17889), (15, leaf 17890), (23, leaf 17891), (31, leaf 17892), (55, leaf 17893), (63, leaf 17894), (119, leaf 17895), (127, leaf 17896), (247, leaf 17897), (255, leaf 17898)],
  branch [(0, leaf 17339), (1, leaf 17340), (2, leaf 16723), (3, leaf 17341), (7, leaf 17342), (15, leaf 17302)],
  branch [(0, leaf 17344), (1, leaf 17899), (2, leaf 17346), (3, leaf 17900), (5, leaf 17901), (6, leaf 17349), (7, leaf 17902), (11, leaf 17316), (13, leaf 17350), (14, leaf 17317), (15, leaf 17280), (23, leaf 17351), (31, leaf 17282), (55, leaf 16717), (63, leaf 17283), (119, leaf 17320), (127, leaf 17284), (247, leaf 17321), (255, leaf 17285)],
  branch [(0, leaf 17311), (1, leaf 17303), (2, leaf 16723), (3, leaf 17304), (7, leaf 17305), (15, leaf 17302)],
  branch [(0, leaf 17353), (1, leaf 17354), (2, leaf 16723), (3, leaf 17355), (7, leaf 17356), (15, leaf 17302)],
  branch [(0, leaf 17405), (1, leaf 17406), (3, leaf 17407), (7, leaf 17408), (15, leaf 17302), (128, leaf 16728)],
  branch [(0, leaf 17369), (2, leaf 17903), (3, leaf 17341), (7, leaf 17342), (15, leaf 17302), (128, leaf 17411)],
  branch [(0, leaf 17904), (1, leaf 17905), (2, leaf 17906), (3, leaf 17907), (7, leaf 17908), (15, leaf 17690)],
  branch [(0, leaf 17909), (1, leaf 17905), (2, leaf 17910), (3, leaf 17907), (7, leaf 17911)],
  branch [(0, leaf 17463), (1, leaf 17912), (2, leaf 17913), (3, leaf 17914)],
  branch [(0, leaf 17904), (1, leaf 17915), (2, leaf 17916), (3, leaf 17917), (7, leaf 17918), (15, leaf 17690)],
  branch [(0, leaf 17909), (1, leaf 17919), (2, leaf 17920), (3, leaf 17921), (7, leaf 17911)],
  branch [(0, leaf 16871), (1, leaf 17905), (2, leaf 17922), (3, leaf 17914)],
  branch [(0, leaf 17923), (1, leaf 17924), (2, leaf 17925), (3, leaf 17926), (7, leaf 17927), (15, leaf 17928)],
  branch [(0, leaf 17929), (1, leaf 17915), (3, leaf 17917), (7, leaf 17918), (15, leaf 17690), (64, leaf 17930)],
  branch [(0, leaf 17931), (1, leaf 17919), (2, leaf 17920), (3, leaf 17921), (7, leaf 17911)],
  branch [(0, leaf 17932), (1, leaf 17933), (2, leaf 17934), (3, leaf 17935), (7, leaf 17936), (15, leaf 17712)],
  branch [(0, leaf 17937), (1, leaf 17905), (2, leaf 17938), (3, leaf 17914)],
  branch [(0, leaf 17939), (1, leaf 17905), (3, leaf 17907), (7, leaf 17908), (15, leaf 17690), (64, leaf 17940)],
  branch [(0, leaf 17941), (1, leaf 17905), (3, leaf 17907), (7, leaf 17911), (8, leaf 17942)],
  branch [(0, leaf 17740), (1, leaf 17741), (3, leaf 17914), (128, leaf 17742)],
  branch [(0, leaf 17943), (1, leaf 17912), (3, leaf 17914), (128, leaf 17944)],
  branch [(0, leaf 17945), (2, leaf 17946), (3, leaf 17914), (128, leaf 17947)],
  branch [(0, leaf 16832), (1, leaf 17948), (2, leaf 16833), (3, leaf 17762)],
  branch [(0, leaf 17773), (1, leaf 16770), (2, leaf 17770), (3, leaf 16772), (7, leaf 16773), (15, leaf 16814)],
  branch [(0, leaf 16870), (1, leaf 17949), (2, leaf 16751), (3, leaf 17762)],
  branch [(0, leaf 17625), (1, leaf 17950), (2, leaf 17770), (3, leaf 17762)],
  branch [(0, leaf 17951), (1, leaf 17948), (2, leaf 16833), (3, leaf 17762)],
  branch [(0, leaf 17768), (1, leaf 16837), (2, leaf 17770), (3, leaf 16838), (7, leaf 16839), (15, leaf 16840)],
  branch [(0, leaf 17773), (1, leaf 17952), (2, leaf 17770), (3, leaf 17953), (7, leaf 17954)],
  branch [(0, leaf 16870), (1, leaf 17955), (2, leaf 16765), (3, leaf 17762)],
  branch [(0, leaf 16871), (1, leaf 17949), (2, leaf 16872), (3, leaf 17762)],
  branch [(0, leaf 16832), (1, leaf 17948), (2, leaf 16833), (3, leaf 17762)],
  branch [(0, leaf 17956), (2, leaf 17957), (3, leaf 16838), (7, leaf 16839), (15, leaf 16840), (64, leaf 17958)],
  branch [(0, leaf 17959), (1, leaf 17949), (2, leaf 17960), (3, leaf 17762)],
  branch [(0, leaf 17961), (1, leaf 16844), (2, leaf 16833), (3, leaf 16845), (7, leaf 16846), (15, leaf 17962)],
  branch [(0, leaf 16853), (1, leaf 17949), (2, leaf 16854), (3, leaf 17762)],
  branch [(0, leaf 17963), (1, leaf 16811), (2, leaf 17964), (3, leaf 16812), (7, leaf 16813), (15, leaf 16840)],
  branch [(0, leaf 17965), (2, leaf 17960), (3, leaf 17966), (7, leaf 17954), (8, leaf 17967)],
  branch [(0, leaf 17968), (1, leaf 17949), (3, leaf 17762), (8, leaf 17969)],
  branch [(0, leaf 17970), (1, leaf 17406), (3, leaf 17762), (128, leaf 17971)],
  branch [(0, leaf 17972), (2, leaf 17973), (3, leaf 17762), (128, leaf 17974)],
  branch [(0, leaf 17975), (1, leaf 17948), (3, leaf 17762), (128, leaf 17976)],
  branch [(0, leaf 17977), (1, leaf 17955), (3, leaf 17762), (128, leaf 17978)],
  branch [(0, leaf 17979), (2, leaf 17964), (3, leaf 17762), (128, leaf 17980)],
  branch [(0, leaf 17981), (1, leaf 17982), (3, leaf 17983), (16, leaf 17984)],
  branch [(0, leaf 17766), (1, leaf 17985), (2, leaf 17986), (3, leaf 17983)],
  branch [(0, leaf 17987), (1, leaf 17988), (2, leaf 17989), (3, leaf 17990), (7, leaf 17991), (15, leaf 17992)],
  branch [(0, leaf 17993), (1, leaf 17994), (3, leaf 17983), (4, leaf 17995)],
  branch [(0, leaf 17996), (1, leaf 17997), (3, leaf 17983), (128, leaf 17998)],
  branch [(0, leaf 17999), (1, leaf 17985), (3, leaf 17983), (64, leaf 18000), (128, leaf 18001)],
  branch [(0, leaf 18002), (2, leaf 18003), (3, leaf 17983), (64, leaf 18004), (128, leaf 18005)],
  branch [(0, leaf 17556), (1, leaf 18006), (2, leaf 17557), (3, leaf 17558), (6, leaf 18007), (7, leaf 16981), (15, leaf 18008), (27, leaf 17562), (31, leaf 18009), (61, leaf 17560), (63, leaf 17565), (70, leaf 17612), (71, leaf 16985), (127, leaf 18010), (198, leaf 18011), (199, leaf 17567), (255, leaf 18012)],
  branch [(0, leaf 17205), (1, leaf 18013), (2, leaf 16991), (3, leaf 18014), (7, leaf 18015), (15, leaf 17548)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 3584) (leaf 0))

private theorem checked3584_3588 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3588) :
    checkRoot i = true :=
  checkBlock_sound (start := 3584) (count := 4) (by decide +kernel) i hl hh
private theorem checked3588_3592 (i : Nat) (hl : 3588 ≤ i) (hh : i < 3592) :
    checkRoot i = true :=
  checkBlock_sound (start := 3588) (count := 4) (by decide +kernel) i hl hh
private theorem checked3584_3592 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3592) :
    checkRoot i = true :=
  replay_split checked3584_3588 checked3588_3592 i hl hh
private theorem checked3592_3596 (i : Nat) (hl : 3592 ≤ i) (hh : i < 3596) :
    checkRoot i = true :=
  checkBlock_sound (start := 3592) (count := 4) (by decide +kernel) i hl hh
private theorem checked3596_3600 (i : Nat) (hl : 3596 ≤ i) (hh : i < 3600) :
    checkRoot i = true :=
  checkBlock_sound (start := 3596) (count := 4) (by decide +kernel) i hl hh
private theorem checked3592_3600 (i : Nat) (hl : 3592 ≤ i) (hh : i < 3600) :
    checkRoot i = true :=
  replay_split checked3592_3596 checked3596_3600 i hl hh
private theorem checked3584_3600 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3600) :
    checkRoot i = true :=
  replay_split checked3584_3592 checked3592_3600 i hl hh
private theorem checked3600_3604 (i : Nat) (hl : 3600 ≤ i) (hh : i < 3604) :
    checkRoot i = true :=
  checkBlock_sound (start := 3600) (count := 4) (by decide +kernel) i hl hh
private theorem checked3604_3608 (i : Nat) (hl : 3604 ≤ i) (hh : i < 3608) :
    checkRoot i = true :=
  checkBlock_sound (start := 3604) (count := 4) (by decide +kernel) i hl hh
private theorem checked3600_3608 (i : Nat) (hl : 3600 ≤ i) (hh : i < 3608) :
    checkRoot i = true :=
  replay_split checked3600_3604 checked3604_3608 i hl hh
private theorem checked3608_3612 (i : Nat) (hl : 3608 ≤ i) (hh : i < 3612) :
    checkRoot i = true :=
  checkBlock_sound (start := 3608) (count := 4) (by decide +kernel) i hl hh
private theorem checked3612_3616 (i : Nat) (hl : 3612 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  checkBlock_sound (start := 3612) (count := 4) (by decide +kernel) i hl hh
private theorem checked3608_3616 (i : Nat) (hl : 3608 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  replay_split checked3608_3612 checked3612_3616 i hl hh
private theorem checked3600_3616 (i : Nat) (hl : 3600 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  replay_split checked3600_3608 checked3608_3616 i hl hh
private theorem checked3584_3616 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  replay_split checked3584_3600 checked3600_3616 i hl hh
private theorem checked3616_3620 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3620) :
    checkRoot i = true :=
  checkBlock_sound (start := 3616) (count := 4) (by decide +kernel) i hl hh
private theorem checked3620_3624 (i : Nat) (hl : 3620 ≤ i) (hh : i < 3624) :
    checkRoot i = true :=
  checkBlock_sound (start := 3620) (count := 4) (by decide +kernel) i hl hh
private theorem checked3616_3624 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3624) :
    checkRoot i = true :=
  replay_split checked3616_3620 checked3620_3624 i hl hh
private theorem checked3624_3628 (i : Nat) (hl : 3624 ≤ i) (hh : i < 3628) :
    checkRoot i = true :=
  checkBlock_sound (start := 3624) (count := 4) (by decide +kernel) i hl hh
private theorem checked3628_3632 (i : Nat) (hl : 3628 ≤ i) (hh : i < 3632) :
    checkRoot i = true :=
  checkBlock_sound (start := 3628) (count := 4) (by decide +kernel) i hl hh
private theorem checked3624_3632 (i : Nat) (hl : 3624 ≤ i) (hh : i < 3632) :
    checkRoot i = true :=
  replay_split checked3624_3628 checked3628_3632 i hl hh
private theorem checked3616_3632 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3632) :
    checkRoot i = true :=
  replay_split checked3616_3624 checked3624_3632 i hl hh
private theorem checked3632_3636 (i : Nat) (hl : 3632 ≤ i) (hh : i < 3636) :
    checkRoot i = true :=
  checkBlock_sound (start := 3632) (count := 4) (by decide +kernel) i hl hh
private theorem checked3636_3640 (i : Nat) (hl : 3636 ≤ i) (hh : i < 3640) :
    checkRoot i = true :=
  checkBlock_sound (start := 3636) (count := 4) (by decide +kernel) i hl hh
private theorem checked3632_3640 (i : Nat) (hl : 3632 ≤ i) (hh : i < 3640) :
    checkRoot i = true :=
  replay_split checked3632_3636 checked3636_3640 i hl hh
private theorem checked3640_3644 (i : Nat) (hl : 3640 ≤ i) (hh : i < 3644) :
    checkRoot i = true :=
  checkBlock_sound (start := 3640) (count := 4) (by decide +kernel) i hl hh
private theorem checked3644_3648 (i : Nat) (hl : 3644 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  checkBlock_sound (start := 3644) (count := 4) (by decide +kernel) i hl hh
private theorem checked3640_3648 (i : Nat) (hl : 3640 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3640_3644 checked3644_3648 i hl hh
private theorem checked3632_3648 (i : Nat) (hl : 3632 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3632_3640 checked3640_3648 i hl hh
private theorem checked3616_3648 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3616_3632 checked3632_3648 i hl hh
private theorem checked3584_3648 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3584_3616 checked3616_3648 i hl hh
private theorem checked3648_3652 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3652) :
    checkRoot i = true :=
  checkBlock_sound (start := 3648) (count := 4) (by decide +kernel) i hl hh
private theorem checked3652_3656 (i : Nat) (hl : 3652 ≤ i) (hh : i < 3656) :
    checkRoot i = true :=
  checkBlock_sound (start := 3652) (count := 4) (by decide +kernel) i hl hh
private theorem checked3648_3656 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3656) :
    checkRoot i = true :=
  replay_split checked3648_3652 checked3652_3656 i hl hh
private theorem checked3656_3660 (i : Nat) (hl : 3656 ≤ i) (hh : i < 3660) :
    checkRoot i = true :=
  checkBlock_sound (start := 3656) (count := 4) (by decide +kernel) i hl hh
private theorem checked3660_3664 (i : Nat) (hl : 3660 ≤ i) (hh : i < 3664) :
    checkRoot i = true :=
  checkBlock_sound (start := 3660) (count := 4) (by decide +kernel) i hl hh
private theorem checked3656_3664 (i : Nat) (hl : 3656 ≤ i) (hh : i < 3664) :
    checkRoot i = true :=
  replay_split checked3656_3660 checked3660_3664 i hl hh
private theorem checked3648_3664 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3664) :
    checkRoot i = true :=
  replay_split checked3648_3656 checked3656_3664 i hl hh
private theorem checked3664_3668 (i : Nat) (hl : 3664 ≤ i) (hh : i < 3668) :
    checkRoot i = true :=
  checkBlock_sound (start := 3664) (count := 4) (by decide +kernel) i hl hh
private theorem checked3668_3672 (i : Nat) (hl : 3668 ≤ i) (hh : i < 3672) :
    checkRoot i = true :=
  checkBlock_sound (start := 3668) (count := 4) (by decide +kernel) i hl hh
private theorem checked3664_3672 (i : Nat) (hl : 3664 ≤ i) (hh : i < 3672) :
    checkRoot i = true :=
  replay_split checked3664_3668 checked3668_3672 i hl hh
private theorem checked3672_3676 (i : Nat) (hl : 3672 ≤ i) (hh : i < 3676) :
    checkRoot i = true :=
  checkBlock_sound (start := 3672) (count := 4) (by decide +kernel) i hl hh
private theorem checked3676_3680 (i : Nat) (hl : 3676 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  checkBlock_sound (start := 3676) (count := 4) (by decide +kernel) i hl hh
private theorem checked3672_3680 (i : Nat) (hl : 3672 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  replay_split checked3672_3676 checked3676_3680 i hl hh
private theorem checked3664_3680 (i : Nat) (hl : 3664 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  replay_split checked3664_3672 checked3672_3680 i hl hh
private theorem checked3648_3680 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  replay_split checked3648_3664 checked3664_3680 i hl hh
private theorem checked3680_3684 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3684) :
    checkRoot i = true :=
  checkBlock_sound (start := 3680) (count := 4) (by decide +kernel) i hl hh
private theorem checked3684_3688 (i : Nat) (hl : 3684 ≤ i) (hh : i < 3688) :
    checkRoot i = true :=
  checkBlock_sound (start := 3684) (count := 4) (by decide +kernel) i hl hh
private theorem checked3680_3688 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3688) :
    checkRoot i = true :=
  replay_split checked3680_3684 checked3684_3688 i hl hh
private theorem checked3688_3692 (i : Nat) (hl : 3688 ≤ i) (hh : i < 3692) :
    checkRoot i = true :=
  checkBlock_sound (start := 3688) (count := 4) (by decide +kernel) i hl hh
private theorem checked3692_3696 (i : Nat) (hl : 3692 ≤ i) (hh : i < 3696) :
    checkRoot i = true :=
  checkBlock_sound (start := 3692) (count := 4) (by decide +kernel) i hl hh
private theorem checked3688_3696 (i : Nat) (hl : 3688 ≤ i) (hh : i < 3696) :
    checkRoot i = true :=
  replay_split checked3688_3692 checked3692_3696 i hl hh
private theorem checked3680_3696 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3696) :
    checkRoot i = true :=
  replay_split checked3680_3688 checked3688_3696 i hl hh
private theorem checked3696_3700 (i : Nat) (hl : 3696 ≤ i) (hh : i < 3700) :
    checkRoot i = true :=
  checkBlock_sound (start := 3696) (count := 4) (by decide +kernel) i hl hh
private theorem checked3700_3704 (i : Nat) (hl : 3700 ≤ i) (hh : i < 3704) :
    checkRoot i = true :=
  checkBlock_sound (start := 3700) (count := 4) (by decide +kernel) i hl hh
private theorem checked3696_3704 (i : Nat) (hl : 3696 ≤ i) (hh : i < 3704) :
    checkRoot i = true :=
  replay_split checked3696_3700 checked3700_3704 i hl hh
private theorem checked3704_3708 (i : Nat) (hl : 3704 ≤ i) (hh : i < 3708) :
    checkRoot i = true :=
  checkBlock_sound (start := 3704) (count := 4) (by decide +kernel) i hl hh
private theorem checked3708_3712 (i : Nat) (hl : 3708 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  checkBlock_sound (start := 3708) (count := 4) (by decide +kernel) i hl hh
private theorem checked3704_3712 (i : Nat) (hl : 3704 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3704_3708 checked3708_3712 i hl hh
private theorem checked3696_3712 (i : Nat) (hl : 3696 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3696_3704 checked3704_3712 i hl hh
private theorem checked3680_3712 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3680_3696 checked3696_3712 i hl hh
private theorem checked3648_3712 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3648_3680 checked3680_3712 i hl hh
private theorem checked3584_3712 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3584_3648 checked3648_3712 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3584 ≤ i)
    (hh : i < 3712) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3584_3712 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3584
