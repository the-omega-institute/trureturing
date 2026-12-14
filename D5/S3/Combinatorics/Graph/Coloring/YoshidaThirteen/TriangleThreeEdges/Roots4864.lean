/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots4864
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 4864. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4864

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 20864), (1, leaf 20865), (2, leaf 20857), (3, leaf 20866)],
  branch [(0, leaf 20867), (1, leaf 20868), (2, leaf 20857), (3, leaf 20858)],
  branch [(0, leaf 20869), (4, leaf 20870), (5, leaf 20871), (7, leaf 20872), (128, leaf 20873)],
  branch [(0, leaf 20874), (1, leaf 20856), (3, leaf 20858), (128, leaf 20875)],
  branch [(0, leaf 20876), (1, leaf 20763), (3, leaf 20764), (64, leaf 20877), (128, leaf 20878)],
  branch [(0, leaf 20879), (1, leaf 20880), (3, leaf 20881)],
  branch [(0, leaf 20882), (1, leaf 20883), (2, leaf 20884), (3, leaf 20885), (7, leaf 20886), (15, leaf 20887), (31, leaf 20888)],
  branch [(0, leaf 20889), (1, leaf 20890), (2, leaf 20891), (3, leaf 20892)],
  branch [(0, leaf 20893), (1, leaf 20894), (3, leaf 20892), (16, leaf 20895), (32, leaf 20896)],
  branch [(0, leaf 20897), (1, leaf 20898), (3, leaf 20892)],
  branch [(0, leaf 20899), (1, leaf 20900), (3, leaf 20892)],
  branch [(0, leaf 20901), (1, leaf 20894), (3, leaf 20892)],
  branch [(0, leaf 20902), (128, branch [(0, leaf 16781), (1, leaf 16782)]), (129, leaf 20903), (130, leaf 20904), (132, leaf 20905), (136, leaf 20906), (144, branch [(0, leaf 16783), (1, leaf 16784)]), (160, branch [(0, leaf 16785), (1, leaf 16786)]), (176, branch [(0, leaf 16783), (1, leaf 16784)]), (192, branch [(0, leaf 16787), (1, leaf 16788)]), (208, branch [(0, leaf 16783), (1, leaf 16784)]), (224, branch [(0, leaf 16785), (1, leaf 16786)]), (240, branch [(0, leaf 16783), (1, leaf 16784)])],
  branch [(0, leaf 20907), (1, leaf 20908), (2, leaf 20884), (3, leaf 20909)],
  branch [(0, leaf 20910), (1, leaf 20911), (3, leaf 20909)],
  branch [(0, leaf 20910), (1, leaf 20911), (3, leaf 20912)],
  branch [(0, leaf 20913), (1, leaf 20914), (2, leaf 20915), (3, leaf 20916), (6, leaf 20917), (7, leaf 20918), (14, leaf 20919), (15, leaf 20920), (31, leaf 20921), (63, leaf 20922), (127, leaf 20923), (255, leaf 20924)],
  branch [(0, leaf 20925), (1, leaf 20926), (2, leaf 20927), (3, leaf 20928), (7, leaf 20929), (15, leaf 20930), (31, leaf 20931), (63, leaf 20932), (127, leaf 20933), (255, leaf 20934)],
  branch [(0, leaf 20935), (1, leaf 20936), (2, leaf 20937), (3, leaf 20938), (7, leaf 20939), (15, leaf 20940), (31, leaf 20941), (63, leaf 20942), (127, leaf 20923), (255, leaf 20924)],
  branch [(0, leaf 20943), (1, leaf 20944), (2, leaf 20937), (3, leaf 20945), (7, leaf 20946), (15, leaf 20947), (31, leaf 20948), (63, leaf 20949), (127, leaf 20933), (255, leaf 20934)],
  branch [(0, leaf 20913), (1, leaf 20926), (2, leaf 20950), (3, leaf 20928), (7, leaf 20929), (15, leaf 20930), (31, leaf 20931), (63, leaf 20932), (127, leaf 20933), (255, leaf 20934)],
  branch [(0, leaf 20951), (1, leaf 20936), (2, leaf 20952), (3, leaf 20938), (7, leaf 20953), (15, leaf 20940), (31, leaf 20954), (63, leaf 20955), (127, leaf 20923), (255, leaf 20924)],
  branch [(0, leaf 20956), (1, leaf 20957), (2, leaf 20958), (3, leaf 20959), (7, leaf 20960), (15, leaf 20961), (31, leaf 20962), (63, leaf 20963), (127, leaf 20933), (255, leaf 20934)],
  branch [(0, leaf 20964), (1, leaf 20944), (2, leaf 20937), (3, leaf 20945), (7, leaf 20946), (15, leaf 20947), (31, leaf 20948), (63, leaf 20949), (127, leaf 20933), (255, leaf 20934)],
  branch [(0, leaf 20913), (1, leaf 20926), (2, leaf 20950), (3, leaf 20928), (7, leaf 20929), (15, leaf 20930), (31, leaf 20931), (63, leaf 20932), (127, leaf 20933), (255, leaf 20934)],
  branch [(0, leaf 20965), (1, leaf 20966), (2, leaf 20967), (3, leaf 20968), (7, leaf 20969), (15, leaf 20970), (31, leaf 20971), (63, leaf 20972), (127, leaf 20933), (255, leaf 20934)],
  branch [(0, leaf 20973), (1, leaf 20957), (2, leaf 20958), (3, leaf 20959), (7, leaf 20960), (15, leaf 20961), (31, leaf 20962), (63, leaf 20963), (127, leaf 20933), (255, leaf 20934)],
  branch [(0, leaf 20974), (1, leaf 20975), (3, leaf 20976), (7, leaf 20977), (15, leaf 20978), (31, leaf 20979), (63, leaf 20980), (127, leaf 20933), (128, leaf 20981), (255, leaf 20934)],
  branch [(0, leaf 20982), (1, leaf 20983), (2, leaf 20984), (3, leaf 20985), (5, leaf 20986), (6, leaf 20987), (7, leaf 20988), (11, leaf 20989), (13, leaf 20990), (14, leaf 20991), (15, leaf 20992), (23, leaf 20993), (31, leaf 20994), (63, leaf 20995), (127, leaf 20996), (255, branch [(0, leaf 16789), (1, leaf 16790), (3, leaf 16791), (7, leaf 16792), (15, leaf 16793)])],
  branch [(0, leaf 20997), (1, leaf 20998), (2, leaf 20999), (3, leaf 21000), (7, leaf 21001), (15, leaf 21002), (31, leaf 21003), (63, leaf 21004), (127, leaf 21005), (255, leaf 21006)],
  branch [(0, leaf 21007), (1, leaf 20998), (2, leaf 21008), (3, leaf 21000), (7, leaf 21001), (15, leaf 21009)],
  branch [(0, leaf 21010), (1, leaf 21011), (2, leaf 20999), (3, leaf 21012), (7, leaf 21013), (15, leaf 21014), (31, leaf 21015), (63, leaf 21016)],
  branch [(0, leaf 21017), (1, leaf 21018), (2, leaf 21019), (3, leaf 21020), (7, leaf 21021), (15, leaf 21022), (31, leaf 21023), (63, leaf 21024), (127, leaf 21025), (255, leaf 21026)],
  branch [(0, leaf 21027), (1, leaf 21028), (2, leaf 21008), (3, leaf 21029), (7, leaf 21030), (15, leaf 21031), (31, leaf 21032), (63, leaf 21033)],
  branch [(0, leaf 21034), (1, leaf 21018), (2, leaf 21008), (3, leaf 21029), (7, leaf 21030), (15, leaf 21009)],
  branch [(0, leaf 20982), (1, leaf 21035), (2, leaf 21036), (3, leaf 21037), (7, leaf 21038), (15, leaf 21039), (31, leaf 21040), (63, leaf 21041)],
  branch [(0, leaf 20997), (1, leaf 20998), (2, leaf 20999), (3, leaf 21000), (7, leaf 21001), (15, leaf 21042), (31, leaf 21043), (63, leaf 21044), (127, leaf 21045), (255, leaf 21046)],
  branch [(0, leaf 21034), (1, leaf 21018), (2, leaf 21008), (3, leaf 21029), (7, leaf 21030), (15, leaf 21047), (31, leaf 21048), (63, leaf 21049)],
  branch [(0, leaf 21007), (1, leaf 20998), (2, leaf 21008), (3, leaf 21000), (7, leaf 21001), (15, leaf 21050), (31, leaf 21051), (63, leaf 21033)],
  branch [(0, leaf 21007), (1, leaf 20998), (2, leaf 21008), (3, leaf 21000), (7, leaf 21001), (15, leaf 21009)],
  branch [(0, leaf 21052), (1, leaf 21028), (2, leaf 21053), (3, leaf 21020), (7, leaf 21054), (15, leaf 21055), (31, leaf 21056), (63, leaf 21057)],
  branch [(0, leaf 21058), (1, leaf 21018), (2, leaf 21019), (3, leaf 21059), (7, leaf 21021), (15, leaf 21022), (31, leaf 21060)],
  branch [(0, leaf 21010), (1, leaf 21011), (2, leaf 20999), (3, leaf 21012), (7, leaf 21013), (15, leaf 21061), (31, leaf 21062), (63, leaf 21041)],
  branch [(0, leaf 21017), (1, leaf 21018), (2, leaf 21019), (3, leaf 21020), (7, leaf 21021), (15, leaf 21022), (31, leaf 21023), (63, leaf 21024), (127, leaf 21025), (255, leaf 21026)],
  branch [(0, leaf 21027), (1, leaf 21028), (2, leaf 21008), (3, leaf 21029), (7, leaf 21030), (15, leaf 21047), (31, leaf 21048), (63, leaf 21049)],
  branch [(0, leaf 21034), (1, leaf 21018), (2, leaf 21008), (3, leaf 21029), (7, leaf 21030), (15, leaf 21063)],
  branch [(0, leaf 21064), (1, leaf 21065), (3, leaf 21059), (7, leaf 21066), (15, leaf 21067), (31, leaf 21060), (128, leaf 21068)],
  branch [(0, leaf 21069), (1, leaf 21028), (3, leaf 21020), (7, leaf 21054), (15, leaf 21055), (31, leaf 21056), (63, leaf 21057), (128, leaf 21070)],
  branch [(0, leaf 21071), (1, leaf 21018), (3, leaf 21021), (11, leaf 21072), (15, leaf 21022), (31, leaf 21060), (128, leaf 21073)],
  branch [(0, leaf 21074), (128, branch [(0, leaf 16794), (1, leaf 16795), (3, leaf 16796), (7, leaf 16797), (15, leaf 16798)]), (129, branch [(0, leaf 16799), (1, leaf 16800), (3, leaf 16801), (7, leaf 16802), (15, leaf 16803)]), (130, branch [(0, leaf 16804), (1, leaf 16805), (3, leaf 16806), (7, leaf 16807), (15, leaf 16808)]), (131, branch [(0, leaf 16809), (1, leaf 16800), (3, leaf 16810), (7, leaf 16811), (15, leaf 16808)]), (132, branch [(0, leaf 16812), (1, leaf 16813), (3, leaf 16814), (7, leaf 16815), (15, leaf 16816)]), (133, branch [(0, leaf 16799), (1, leaf 16817), (3, leaf 16801), (7, leaf 16802), (15, leaf 16816)]), (134, branch [(0, leaf 16818), (1, leaf 16805), (3, leaf 16806), (7, leaf 16807), (15, leaf 16808)]), (135, branch [(0, leaf 16819), (1, leaf 16817), (3, leaf 16810), (7, leaf 16820), (15, leaf 16808)]), (136, leaf 21026), (144, leaf 21075), (160, leaf 21076), (192, leaf 21077)],
  branch [(0, leaf 21078), (1, leaf 21079), (2, leaf 21080), (3, leaf 21081), (7, leaf 21082), (15, leaf 21083), (31, leaf 21084), (63, leaf 21085), (127, leaf 21086), (255, leaf 21087)],
  branch [(0, leaf 21088), (1, leaf 21089), (2, leaf 21090), (3, leaf 21091), (7, leaf 21092), (15, leaf 21093), (31, leaf 21094), (63, leaf 21095), (127, leaf 21096), (255, leaf 21097)],
  branch [(0, leaf 21098), (1, leaf 21099), (2, leaf 21100), (3, leaf 21101), (7, leaf 21102), (15, leaf 21103), (31, leaf 21104), (63, leaf 21105)],
  branch [(0, leaf 21106), (1, leaf 21107), (2, leaf 21108), (3, leaf 21109), (7, leaf 21082), (15, leaf 21110), (31, leaf 21111), (63, leaf 21112), (127, leaf 21086), (255, leaf 21087)],
  branch [(0, leaf 21113), (1, leaf 21114), (2, leaf 21080), (3, leaf 21115), (7, leaf 21116), (15, leaf 21117), (31, leaf 21118), (63, leaf 21119)],
  branch [(0, leaf 21120), (1, leaf 21089), (2, leaf 21090), (3, leaf 21091), (7, leaf 21092), (15, leaf 21093), (31, leaf 21094), (63, leaf 21095), (127, leaf 21096), (255, leaf 21097)],
  branch [(0, leaf 21121), (1, leaf 21107), (2, leaf 21122), (3, leaf 21123), (7, leaf 21124), (15, leaf 21125), (31, leaf 21126), (63, leaf 21127), (127, leaf 21128), (255, leaf 21129)],
  branch [(0, leaf 21078), (1, leaf 21130), (2, leaf 21080), (3, leaf 21131), (7, leaf 21132), (15, leaf 21133), (31, leaf 21134), (63, leaf 21135), (127, leaf 21136), (255, leaf 21137)],
  branch [(0, leaf 21138), (1, leaf 21139), (2, leaf 21122), (3, leaf 21140), (7, leaf 21141), (15, leaf 21142), (31, leaf 21143), (63, leaf 21144), (127, leaf 21136), (255, leaf 21137)],
  branch [(0, leaf 21145), (1, leaf 21139), (2, leaf 21122), (3, leaf 21140), (7, leaf 21141), (15, leaf 21142), (31, leaf 21143), (63, leaf 21105)],
  branch [(0, leaf 21146), (1, leaf 21147), (2, leaf 21148), (3, leaf 21149), (7, leaf 21150), (15, leaf 21151), (31, leaf 21152)],
  branch [(0, leaf 21078), (1, leaf 21079), (2, leaf 21080), (3, leaf 21081), (7, leaf 21082), (15, leaf 21153), (31, leaf 21154), (63, leaf 21155)],
  branch [(0, leaf 21088), (1, leaf 21089), (2, leaf 21090), (3, leaf 21091), (7, leaf 21092), (15, leaf 21093), (31, leaf 21094), (63, leaf 21095), (127, leaf 21096), (255, leaf 21097)],
  branch [(0, leaf 21145), (1, leaf 21139), (2, leaf 21122), (3, leaf 21140), (7, leaf 21141), (15, leaf 21142), (31, leaf 21143), (63, leaf 21144), (127, leaf 21136), (255, leaf 21137)],
  branch [(0, leaf 21146), (1, leaf 21099), (2, leaf 21156), (3, leaf 21101), (7, leaf 21102), (15, leaf 21103), (31, leaf 21104), (63, leaf 21157), (127, leaf 21136), (255, leaf 21137)],
  branch [(0, leaf 21098), (1, leaf 21099), (2, leaf 21100), (3, leaf 21101), (7, leaf 21102), (15, leaf 21103), (31, leaf 21104), (63, leaf 21105)],
  branch [(0, leaf 21052), (1, leaf 21158), (2, leaf 21159), (3, leaf 21160), (7, leaf 21161), (15, leaf 21162), (31, leaf 21163), (63, leaf 21119)],
  branch [(0, leaf 21164), (1, leaf 21165), (2, leaf 21108), (3, leaf 21166), (7, leaf 21167), (15, leaf 21168), (31, leaf 21169), (63, leaf 21170), (127, leaf 21136), (255, leaf 21137)],
  branch [(0, leaf 21171), (1, leaf 21114), (2, leaf 21080), (3, leaf 21115), (7, leaf 21116), (15, leaf 21117), (31, leaf 21152)],
  branch [(0, leaf 21172), (1, leaf 21139), (2, leaf 21122), (3, leaf 21140), (7, leaf 21141), (15, leaf 21142), (31, leaf 21143), (63, leaf 21105)],
  branch [(0, leaf 21113), (1, leaf 21114), (2, leaf 21080), (3, leaf 21115), (7, leaf 21116), (15, leaf 21117), (31, leaf 21118), (63, leaf 21119)],
  branch [(0, leaf 21078), (1, leaf 21130), (2, leaf 21080), (3, leaf 21131), (7, leaf 21132), (15, leaf 21133), (31, leaf 21134), (63, leaf 21135), (127, leaf 21136), (255, leaf 21137)],
  branch [(0, leaf 21145), (1, leaf 21139), (2, leaf 21122), (3, leaf 21140), (7, leaf 21141), (15, leaf 21142), (31, leaf 21143), (63, leaf 21105)],
  branch [(0, leaf 21146), (1, leaf 21147), (2, leaf 21148), (3, leaf 21149), (7, leaf 21150), (15, leaf 21151), (31, leaf 21152)],
  branch [(0, leaf 21173), (1, leaf 21174), (3, leaf 21175), (7, leaf 21176), (15, leaf 21177), (31, leaf 21152), (128, leaf 21178)],
  branch [(0, leaf 21179), (1, leaf 21114), (3, leaf 21115), (7, leaf 21116), (15, leaf 21117), (31, leaf 21152), (128, leaf 21180)],
  branch [(0, leaf 21181), (1, leaf 21182), (2, leaf 21183), (3, leaf 21184), (7, leaf 21185), (15, leaf 21186), (31, leaf 21187), (63, leaf 21188)],
  branch [(0, leaf 21189), (1, leaf 21190), (2, leaf 21191), (3, leaf 21192), (7, leaf 21193), (15, leaf 21194), (31, leaf 21195), (63, leaf 21196)],
  branch [(0, leaf 21197), (1, leaf 21198), (2, leaf 21199), (3, leaf 21200), (7, leaf 21201), (15, leaf 21202), (31, leaf 21203), (63, leaf 21204), (127, leaf 21205), (255, leaf 21206)],
  branch [(0, leaf 21207), (1, leaf 21182), (2, leaf 21208), (3, leaf 21209), (7, leaf 21210), (15, leaf 21211), (31, leaf 21212), (63, leaf 21213)],
  branch [(0, leaf 21214), (1, leaf 21198), (2, leaf 21199), (3, leaf 21200), (7, leaf 21201), (15, leaf 21202), (31, leaf 21215)],
  branch [(0, leaf 21189), (1, leaf 21216), (2, leaf 21217), (3, leaf 21218), (7, leaf 21219), (15, leaf 21220), (31, leaf 21215)],
  branch [(0, leaf 21221), (1, leaf 21182), (2, leaf 21208), (3, leaf 21222)],
  branch [(0, leaf 21052), (1, leaf 21223), (2, leaf 21224), (3, leaf 21225), (7, leaf 21226), (15, leaf 21227), (31, leaf 21228), (63, leaf 21196)],
  branch [(0, leaf 21189), (1, leaf 21190), (2, leaf 21191), (3, leaf 21192), (7, leaf 21193), (15, leaf 21194), (31, leaf 21215)],
  branch [(0, leaf 21058), (1, leaf 21198), (2, leaf 21199), (3, leaf 21200), (7, leaf 21201), (15, leaf 21202), (31, leaf 21215)],
  branch [(0, leaf 21229), (1, leaf 21190), (3, leaf 21192), (7, leaf 21193), (15, leaf 21194), (31, leaf 21195), (63, leaf 21196), (64, leaf 21230)],
  branch [(0, leaf 21214), (1, leaf 21198), (2, leaf 21199), (3, leaf 21200), (7, leaf 21201), (15, leaf 21202), (31, leaf 21215)],
  branch [(0, leaf 21231), (1, leaf 21216), (3, leaf 21218), (7, leaf 21219), (15, leaf 21220), (31, leaf 21215), (64, leaf 21232)],
  branch [(0, leaf 21233), (1, leaf 21234), (3, leaf 21235), (7, leaf 21236), (15, leaf 21237), (31, leaf 21215), (128, leaf 21238)],
  branch [(0, leaf 21239), (1, leaf 21190), (3, leaf 21192), (7, leaf 21193), (15, leaf 21194), (31, leaf 21215), (64, leaf 21240), (66, leaf 21191), (128, leaf 21241)],
  branch [(0, leaf 21242), (1, leaf 21243), (2, leaf 21244), (3, leaf 21245), (7, leaf 21246), (15, leaf 21247), (31, leaf 21248), (63, leaf 21249), (127, leaf 21250), (255, leaf 21251)],
  branch [(0, leaf 21252), (1, leaf 21253), (2, leaf 21254), (3, leaf 21255), (7, leaf 21256), (15, leaf 21257), (31, leaf 21258), (63, leaf 21259), (127, leaf 21250), (255, leaf 21251)],
  branch [(0, leaf 21260), (1, leaf 21261), (2, leaf 21244), (3, leaf 21262), (7, leaf 21263), (15, leaf 21264), (31, leaf 21265), (63, leaf 21266), (127, leaf 21250), (255, leaf 21251)],
  branch [(0, leaf 21164), (1, leaf 21267), (2, leaf 21268), (3, leaf 21269), (7, leaf 21270), (15, leaf 21271), (31, leaf 21272), (63, leaf 21273), (127, leaf 21250), (255, leaf 21251)],
  branch [(0, leaf 21173), (1, leaf 21274), (3, leaf 21275), (7, leaf 21276), (15, leaf 21277), (31, leaf 21278), (63, leaf 21279), (127, leaf 21250), (128, leaf 21178), (255, leaf 21251)],
  branch [(0, leaf 21280), (1, leaf 21281), (3, leaf 21282), (4, leaf 21283), (7, leaf 21284), (15, leaf 21285), (31, leaf 21286), (63, leaf 21287)],
  branch [(0, leaf 21288), (1, leaf 21289), (2, leaf 21290), (3, leaf 21291), (7, leaf 21292), (15, leaf 21293), (31, leaf 21294)],
  branch [(0, leaf 21295), (1, leaf 21296), (2, leaf 21297), (3, leaf 21298)],
  branch [(0, leaf 21299), (1, leaf 21300), (3, leaf 21298), (128, leaf 21301)],
  branch [(0, leaf 21302), (1, leaf 21303), (3, leaf 21304), (64, leaf 21305), (66, leaf 21306), (128, leaf 21307)],
  branch [(0, leaf 21308), (1, leaf 21309), (2, leaf 21310), (3, leaf 21311), (7, leaf 21312), (15, leaf 21313), (31, leaf 21314), (63, leaf 21315), (127, leaf 21316), (255, leaf 21317)],
  branch [(0, leaf 21318), (1, leaf 21319), (2, leaf 21320), (3, leaf 21321), (7, leaf 21322), (15, leaf 21323), (31, leaf 21324), (63, leaf 21325), (127, leaf 21316), (255, leaf 21317)],
  branch [(0, leaf 21326), (1, leaf 21327), (2, leaf 21328), (3, leaf 21329), (7, leaf 21330), (15, leaf 21331), (31, leaf 21332), (63, leaf 21333), (127, leaf 21316), (255, leaf 21317)],
  branch [(0, leaf 21334), (1, leaf 21335), (2, leaf 21328), (3, leaf 21336), (7, leaf 21337), (15, leaf 21338), (31, leaf 21339), (63, leaf 21340), (127, leaf 21341), (255, leaf 21342)],
  branch [(0, leaf 21343), (1, leaf 21327), (2, leaf 21344), (3, leaf 21321), (7, leaf 21312), (15, leaf 21331), (31, leaf 21345), (63, leaf 21346), (127, leaf 21316), (255, leaf 21317)],
  branch [(0, leaf 21347), (1, leaf 21348), (2, leaf 21310), (3, leaf 21349), (7, leaf 21350), (15, leaf 21351), (31, leaf 21352), (63, leaf 21353), (127, leaf 21354), (255, leaf 21355)],
  branch [(0, leaf 21356), (1, leaf 21357), (2, leaf 21320), (3, leaf 21358), (7, leaf 21359), (15, leaf 21360), (31, leaf 21361)],
  branch [(0, leaf 21308), (1, leaf 21362), (2, leaf 21310), (3, leaf 21363), (7, leaf 21364), (15, leaf 21365), (31, leaf 21366)],
  branch [(0, leaf 21326), (1, leaf 21335), (2, leaf 21328), (3, leaf 21336), (7, leaf 21337), (15, leaf 21338), (31, leaf 21367)],
  branch [(0, leaf 21368), (1, leaf 21369), (2, leaf 21370), (3, leaf 21371), (7, leaf 21372), (15, leaf 21373), (31, leaf 21361)],
  branch [(0, leaf 21374), (1, leaf 21375), (2, leaf 21344), (3, leaf 21376), (7, leaf 21377), (15, leaf 21378), (31, leaf 21366)],
  branch [(0, leaf 21379), (1, leaf 21348), (2, leaf 21310), (3, leaf 21349), (7, leaf 21350), (15, leaf 21351), (31, leaf 21380)],
  branch [(0, leaf 21326), (1, leaf 21335), (2, leaf 21328), (3, leaf 21336), (7, leaf 21337), (15, leaf 21338), (31, leaf 21367)],
  branch [(0, leaf 21381), (1, leaf 21382), (3, leaf 21383), (7, leaf 21384), (15, leaf 21385), (31, leaf 21361), (128, leaf 21386)],
  branch [(0, leaf 21387), (1, leaf 21375), (3, leaf 21376), (7, leaf 21377), (15, leaf 21378), (31, leaf 21366), (128, leaf 21388)],
  branch [(0, leaf 21389), (128, branch [(0, leaf 16821), (1, leaf 16822), (3, leaf 16823)]), (129, leaf 21355), (130, branch [(0, leaf 16824), (1, leaf 16822), (3, leaf 16825)]), (132, leaf 21390), (136, leaf 21391), (144, branch [(0, leaf 16826), (1, leaf 16822), (3, leaf 16827)]), (146, leaf 21317), (160, leaf 21392), (192, leaf 21393)],
  branch [(0, leaf 21394), (1, leaf 21395), (2, leaf 21396), (3, leaf 21397), (7, leaf 21398), (15, leaf 21399), (31, leaf 21400)],
  branch [(0, leaf 21401), (1, leaf 21402), (2, leaf 21403), (3, leaf 21404), (7, leaf 21405), (15, leaf 21406), (31, leaf 21407)],
  branch [(0, leaf 21017), (1, leaf 21408), (2, leaf 21409), (3, leaf 21410), (7, leaf 21411), (15, leaf 21412), (31, leaf 21413)],
  branch [(0, leaf 21414), (1, leaf 21415), (2, leaf 21416), (3, leaf 21417), (7, leaf 21418), (15, leaf 21419)],
  branch [(0, leaf 21420), (1, leaf 21421), (2, leaf 21422), (3, leaf 21423), (7, leaf 21424), (15, leaf 21399), (31, leaf 21407)],
  branch [(0, leaf 21425), (1, leaf 21426), (2, leaf 21427), (3, leaf 21428), (7, leaf 21429), (15, leaf 21430), (31, leaf 21431)],
  branch [(0, leaf 21432), (1, leaf 21408), (2, leaf 21409), (3, leaf 21433), (7, leaf 21411), (15, leaf 21434), (31, leaf 21431)],
  branch [(0, leaf 21435), (1, leaf 21436), (2, leaf 21416), (3, leaf 21417), (7, leaf 21418), (15, leaf 21437), (31, leaf 21438)],
  branch [(0, leaf 21439), (1, leaf 21421), (2, leaf 21440), (3, leaf 21423), (7, leaf 21424), (15, leaf 21441), (31, leaf 21442)],
  branch [(0, leaf 21443), (1, leaf 21444), (2, leaf 21396), (3, leaf 21404), (7, leaf 21445), (15, leaf 21412), (31, leaf 21400)],
  branch [(0, leaf 21446), (1, leaf 21402), (2, leaf 21447), (3, leaf 21448), (7, leaf 21449), (15, leaf 21450)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 4864) (leaf 0))

private theorem checked4864_4868 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4868) :
    checkRoot i = true :=
  checkBlock_sound (start := 4864) (count := 4) (by decide +kernel) i hl hh
private theorem checked4868_4872 (i : Nat) (hl : 4868 ≤ i) (hh : i < 4872) :
    checkRoot i = true :=
  checkBlock_sound (start := 4868) (count := 4) (by decide +kernel) i hl hh
private theorem checked4864_4872 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4872) :
    checkRoot i = true :=
  replay_split checked4864_4868 checked4868_4872 i hl hh
private theorem checked4872_4876 (i : Nat) (hl : 4872 ≤ i) (hh : i < 4876) :
    checkRoot i = true :=
  checkBlock_sound (start := 4872) (count := 4) (by decide +kernel) i hl hh
private theorem checked4876_4880 (i : Nat) (hl : 4876 ≤ i) (hh : i < 4880) :
    checkRoot i = true :=
  checkBlock_sound (start := 4876) (count := 4) (by decide +kernel) i hl hh
private theorem checked4872_4880 (i : Nat) (hl : 4872 ≤ i) (hh : i < 4880) :
    checkRoot i = true :=
  replay_split checked4872_4876 checked4876_4880 i hl hh
private theorem checked4864_4880 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4880) :
    checkRoot i = true :=
  replay_split checked4864_4872 checked4872_4880 i hl hh
private theorem checked4880_4884 (i : Nat) (hl : 4880 ≤ i) (hh : i < 4884) :
    checkRoot i = true :=
  checkBlock_sound (start := 4880) (count := 4) (by decide +kernel) i hl hh
private theorem checked4884_4888 (i : Nat) (hl : 4884 ≤ i) (hh : i < 4888) :
    checkRoot i = true :=
  checkBlock_sound (start := 4884) (count := 4) (by decide +kernel) i hl hh
private theorem checked4880_4888 (i : Nat) (hl : 4880 ≤ i) (hh : i < 4888) :
    checkRoot i = true :=
  replay_split checked4880_4884 checked4884_4888 i hl hh
private theorem checked4888_4892 (i : Nat) (hl : 4888 ≤ i) (hh : i < 4892) :
    checkRoot i = true :=
  checkBlock_sound (start := 4888) (count := 4) (by decide +kernel) i hl hh
private theorem checked4892_4896 (i : Nat) (hl : 4892 ≤ i) (hh : i < 4896) :
    checkRoot i = true :=
  checkBlock_sound (start := 4892) (count := 4) (by decide +kernel) i hl hh
private theorem checked4888_4896 (i : Nat) (hl : 4888 ≤ i) (hh : i < 4896) :
    checkRoot i = true :=
  replay_split checked4888_4892 checked4892_4896 i hl hh
private theorem checked4880_4896 (i : Nat) (hl : 4880 ≤ i) (hh : i < 4896) :
    checkRoot i = true :=
  replay_split checked4880_4888 checked4888_4896 i hl hh
private theorem checked4864_4896 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4896) :
    checkRoot i = true :=
  replay_split checked4864_4880 checked4880_4896 i hl hh
private theorem checked4896_4900 (i : Nat) (hl : 4896 ≤ i) (hh : i < 4900) :
    checkRoot i = true :=
  checkBlock_sound (start := 4896) (count := 4) (by decide +kernel) i hl hh
private theorem checked4900_4904 (i : Nat) (hl : 4900 ≤ i) (hh : i < 4904) :
    checkRoot i = true :=
  checkBlock_sound (start := 4900) (count := 4) (by decide +kernel) i hl hh
private theorem checked4896_4904 (i : Nat) (hl : 4896 ≤ i) (hh : i < 4904) :
    checkRoot i = true :=
  replay_split checked4896_4900 checked4900_4904 i hl hh
private theorem checked4904_4908 (i : Nat) (hl : 4904 ≤ i) (hh : i < 4908) :
    checkRoot i = true :=
  checkBlock_sound (start := 4904) (count := 4) (by decide +kernel) i hl hh
private theorem checked4908_4912 (i : Nat) (hl : 4908 ≤ i) (hh : i < 4912) :
    checkRoot i = true :=
  checkBlock_sound (start := 4908) (count := 4) (by decide +kernel) i hl hh
private theorem checked4904_4912 (i : Nat) (hl : 4904 ≤ i) (hh : i < 4912) :
    checkRoot i = true :=
  replay_split checked4904_4908 checked4908_4912 i hl hh
private theorem checked4896_4912 (i : Nat) (hl : 4896 ≤ i) (hh : i < 4912) :
    checkRoot i = true :=
  replay_split checked4896_4904 checked4904_4912 i hl hh
private theorem checked4912_4916 (i : Nat) (hl : 4912 ≤ i) (hh : i < 4916) :
    checkRoot i = true :=
  checkBlock_sound (start := 4912) (count := 4) (by decide +kernel) i hl hh
private theorem checked4916_4920 (i : Nat) (hl : 4916 ≤ i) (hh : i < 4920) :
    checkRoot i = true :=
  checkBlock_sound (start := 4916) (count := 4) (by decide +kernel) i hl hh
private theorem checked4912_4920 (i : Nat) (hl : 4912 ≤ i) (hh : i < 4920) :
    checkRoot i = true :=
  replay_split checked4912_4916 checked4916_4920 i hl hh
private theorem checked4920_4924 (i : Nat) (hl : 4920 ≤ i) (hh : i < 4924) :
    checkRoot i = true :=
  checkBlock_sound (start := 4920) (count := 4) (by decide +kernel) i hl hh
private theorem checked4924_4928 (i : Nat) (hl : 4924 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  checkBlock_sound (start := 4924) (count := 4) (by decide +kernel) i hl hh
private theorem checked4920_4928 (i : Nat) (hl : 4920 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  replay_split checked4920_4924 checked4924_4928 i hl hh
private theorem checked4912_4928 (i : Nat) (hl : 4912 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  replay_split checked4912_4920 checked4920_4928 i hl hh
private theorem checked4896_4928 (i : Nat) (hl : 4896 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  replay_split checked4896_4912 checked4912_4928 i hl hh
private theorem checked4864_4928 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4928) :
    checkRoot i = true :=
  replay_split checked4864_4896 checked4896_4928 i hl hh
private theorem checked4928_4932 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4932) :
    checkRoot i = true :=
  checkBlock_sound (start := 4928) (count := 4) (by decide +kernel) i hl hh
private theorem checked4932_4936 (i : Nat) (hl : 4932 ≤ i) (hh : i < 4936) :
    checkRoot i = true :=
  checkBlock_sound (start := 4932) (count := 4) (by decide +kernel) i hl hh
private theorem checked4928_4936 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4936) :
    checkRoot i = true :=
  replay_split checked4928_4932 checked4932_4936 i hl hh
private theorem checked4936_4940 (i : Nat) (hl : 4936 ≤ i) (hh : i < 4940) :
    checkRoot i = true :=
  checkBlock_sound (start := 4936) (count := 4) (by decide +kernel) i hl hh
private theorem checked4940_4944 (i : Nat) (hl : 4940 ≤ i) (hh : i < 4944) :
    checkRoot i = true :=
  checkBlock_sound (start := 4940) (count := 4) (by decide +kernel) i hl hh
private theorem checked4936_4944 (i : Nat) (hl : 4936 ≤ i) (hh : i < 4944) :
    checkRoot i = true :=
  replay_split checked4936_4940 checked4940_4944 i hl hh
private theorem checked4928_4944 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4944) :
    checkRoot i = true :=
  replay_split checked4928_4936 checked4936_4944 i hl hh
private theorem checked4944_4948 (i : Nat) (hl : 4944 ≤ i) (hh : i < 4948) :
    checkRoot i = true :=
  checkBlock_sound (start := 4944) (count := 4) (by decide +kernel) i hl hh
private theorem checked4948_4952 (i : Nat) (hl : 4948 ≤ i) (hh : i < 4952) :
    checkRoot i = true :=
  checkBlock_sound (start := 4948) (count := 4) (by decide +kernel) i hl hh
private theorem checked4944_4952 (i : Nat) (hl : 4944 ≤ i) (hh : i < 4952) :
    checkRoot i = true :=
  replay_split checked4944_4948 checked4948_4952 i hl hh
private theorem checked4952_4956 (i : Nat) (hl : 4952 ≤ i) (hh : i < 4956) :
    checkRoot i = true :=
  checkBlock_sound (start := 4952) (count := 4) (by decide +kernel) i hl hh
private theorem checked4956_4960 (i : Nat) (hl : 4956 ≤ i) (hh : i < 4960) :
    checkRoot i = true :=
  checkBlock_sound (start := 4956) (count := 4) (by decide +kernel) i hl hh
private theorem checked4952_4960 (i : Nat) (hl : 4952 ≤ i) (hh : i < 4960) :
    checkRoot i = true :=
  replay_split checked4952_4956 checked4956_4960 i hl hh
private theorem checked4944_4960 (i : Nat) (hl : 4944 ≤ i) (hh : i < 4960) :
    checkRoot i = true :=
  replay_split checked4944_4952 checked4952_4960 i hl hh
private theorem checked4928_4960 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4960) :
    checkRoot i = true :=
  replay_split checked4928_4944 checked4944_4960 i hl hh
private theorem checked4960_4964 (i : Nat) (hl : 4960 ≤ i) (hh : i < 4964) :
    checkRoot i = true :=
  checkBlock_sound (start := 4960) (count := 4) (by decide +kernel) i hl hh
private theorem checked4964_4968 (i : Nat) (hl : 4964 ≤ i) (hh : i < 4968) :
    checkRoot i = true :=
  checkBlock_sound (start := 4964) (count := 4) (by decide +kernel) i hl hh
private theorem checked4960_4968 (i : Nat) (hl : 4960 ≤ i) (hh : i < 4968) :
    checkRoot i = true :=
  replay_split checked4960_4964 checked4964_4968 i hl hh
private theorem checked4968_4972 (i : Nat) (hl : 4968 ≤ i) (hh : i < 4972) :
    checkRoot i = true :=
  checkBlock_sound (start := 4968) (count := 4) (by decide +kernel) i hl hh
private theorem checked4972_4976 (i : Nat) (hl : 4972 ≤ i) (hh : i < 4976) :
    checkRoot i = true :=
  checkBlock_sound (start := 4972) (count := 4) (by decide +kernel) i hl hh
private theorem checked4968_4976 (i : Nat) (hl : 4968 ≤ i) (hh : i < 4976) :
    checkRoot i = true :=
  replay_split checked4968_4972 checked4972_4976 i hl hh
private theorem checked4960_4976 (i : Nat) (hl : 4960 ≤ i) (hh : i < 4976) :
    checkRoot i = true :=
  replay_split checked4960_4968 checked4968_4976 i hl hh
private theorem checked4976_4980 (i : Nat) (hl : 4976 ≤ i) (hh : i < 4980) :
    checkRoot i = true :=
  checkBlock_sound (start := 4976) (count := 4) (by decide +kernel) i hl hh
private theorem checked4980_4984 (i : Nat) (hl : 4980 ≤ i) (hh : i < 4984) :
    checkRoot i = true :=
  checkBlock_sound (start := 4980) (count := 4) (by decide +kernel) i hl hh
private theorem checked4976_4984 (i : Nat) (hl : 4976 ≤ i) (hh : i < 4984) :
    checkRoot i = true :=
  replay_split checked4976_4980 checked4980_4984 i hl hh
private theorem checked4984_4988 (i : Nat) (hl : 4984 ≤ i) (hh : i < 4988) :
    checkRoot i = true :=
  checkBlock_sound (start := 4984) (count := 4) (by decide +kernel) i hl hh
private theorem checked4988_4992 (i : Nat) (hl : 4988 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  checkBlock_sound (start := 4988) (count := 4) (by decide +kernel) i hl hh
private theorem checked4984_4992 (i : Nat) (hl : 4984 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4984_4988 checked4988_4992 i hl hh
private theorem checked4976_4992 (i : Nat) (hl : 4976 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4976_4984 checked4984_4992 i hl hh
private theorem checked4960_4992 (i : Nat) (hl : 4960 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4960_4976 checked4976_4992 i hl hh
private theorem checked4928_4992 (i : Nat) (hl : 4928 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4928_4960 checked4960_4992 i hl hh
private theorem checked4864_4992 (i : Nat) (hl : 4864 ≤ i) (hh : i < 4992) :
    checkRoot i = true :=
  replay_split checked4864_4928 checked4928_4992 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4864 ≤ i)
    (hh : i < 4992) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4864_4992 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4864
