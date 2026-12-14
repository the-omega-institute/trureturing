/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots2816
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 2816. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2816

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 14773), (1, leaf 14694), (2, leaf 14695), (3, leaf 14774), (7, leaf 14775), (15, leaf 14776), (31, leaf 14755)],
  branch [(0, leaf 14777), (1, leaf 14684), (2, leaf 14685), (3, leaf 14701), (7, leaf 14702), (15, leaf 14703), (31, leaf 14704)],
  branch [(0, leaf 14778), (1, leaf 14706), (2, leaf 14707), (3, leaf 14708), (7, leaf 14709), (15, leaf 14710), (31, leaf 14711)],
  branch [(0, leaf 14779), (1, leaf 14713), (2, leaf 14780), (3, leaf 14721), (7, leaf 14722), (15, leaf 14766)],
  branch [(0, leaf 14693), (1, leaf 14694), (2, leaf 14695), (3, leaf 14781), (7, leaf 14782), (15, leaf 14783), (31, leaf 14784)],
  branch [(0, leaf 14700), (1, leaf 14684), (2, leaf 14685), (3, leaf 14701), (7, leaf 14702), (15, leaf 14703), (31, leaf 14704)],
  branch [(0, leaf 14705), (1, leaf 14706), (2, leaf 14707), (3, leaf 14708), (7, leaf 14709), (15, leaf 14710), (31, leaf 14711)],
  branch [(0, leaf 14712), (1, leaf 14713), (2, leaf 14714), (3, leaf 14785)],
  branch [(0, leaf 14683), (1, leaf 14684), (2, leaf 14685), (3, leaf 14728), (7, leaf 14729), (15, leaf 14730), (31, leaf 14731)],
  branch [(0, leaf 14732), (1, leaf 14706), (2, leaf 14707), (3, leaf 14786), (7, leaf 14787), (15, leaf 14788), (31, leaf 14755)],
  branch [(0, leaf 14719), (1, leaf 14713), (2, leaf 14720), (3, leaf 14721), (7, leaf 14722), (15, leaf 14723), (31, leaf 14724)],
  branch [(0, leaf 14736), (1, leaf 14706), (2, leaf 14707), (3, leaf 14708), (7, leaf 14709), (15, leaf 14710), (31, leaf 14704)],
  branch [(0, leaf 14725), (1, leaf 14713), (2, leaf 14726), (3, leaf 14737), (7, leaf 14738), (15, leaf 14739)],
  branch [(0, leaf 14740), (1, leaf 14741), (2, leaf 14742), (3, leaf 14743), (7, leaf 14744), (15, leaf 14745), (31, leaf 14711)],
  branch [(0, leaf 14746), (1, leaf 14713), (2, leaf 14747), (3, leaf 14721), (7, leaf 14722), (15, leaf 14766)],
  branch [(0, leaf 14789), (1, leaf 14790), (3, leaf 14791), (7, leaf 14792), (15, leaf 14793), (31, leaf 14711), (128, leaf 14794)],
  branch [(0, leaf 14795), (1, leaf 14768), (3, leaf 14770), (7, leaf 14771), (15, leaf 14772), (31, leaf 14711), (128, leaf 14796)],
  branch [(0, leaf 14797), (1, leaf 14694), (3, leaf 14774), (7, leaf 14775), (15, leaf 14776), (31, leaf 14755), (128, leaf 14798)],
  branch [(0, leaf 14799), (1, leaf 14684), (3, leaf 14701), (7, leaf 14702), (15, leaf 14703), (31, leaf 14704), (128, leaf 14800)],
  branch [(0, leaf 14801), (1, leaf 14706), (3, leaf 14708), (7, leaf 14709), (15, leaf 14710), (31, leaf 14711), (128, leaf 14802)],
  branch [(0, leaf 14803), (2, leaf 14804), (3, leaf 14721), (7, leaf 14722), (15, leaf 14766), (128, leaf 14805)],
  branch [(0, leaf 14806), (128, branch [(0, leaf 15799), (1, leaf 15800), (3, leaf 15801)]), (129, branch [(0, leaf 15802), (1, leaf 15803), (3, leaf 15804)]), (130, leaf 14760), (132, leaf 14807), (136, leaf 14808), (144, branch [(0, leaf 15805), (1, leaf 15806)]), (145, leaf 14692), (160, branch [(0, leaf 15807), (1, leaf 15808), (3, leaf 15809)]), (161, branch [(0, leaf 15802), (1, leaf 15803), (3, leaf 15804)]), (176, branch [(0, leaf 15805), (1, leaf 15810)]), (192, branch [(0, leaf 15811), (1, leaf 15812), (3, leaf 15813)]), (193, branch [(0, leaf 15802), (1, leaf 15803), (3, leaf 15804)]), (208, branch [(0, leaf 15805), (1, leaf 15814)]), (224, branch [(0, leaf 15807), (1, leaf 15808), (3, leaf 15809)]), (225, branch [(0, leaf 15802), (1, leaf 15803), (3, leaf 15804)]), (240, branch [(0, leaf 15805), (1, leaf 15810)])],
  branch [(0, leaf 14809), (1, leaf 14810), (2, leaf 14811), (3, leaf 14812), (7, leaf 14813), (15, leaf 14814), (31, leaf 14815), (63, leaf 14816), (127, leaf 14817), (255, leaf 14818)],
  branch [(0, leaf 14809), (1, leaf 14819), (2, leaf 14820), (3, leaf 14821), (7, leaf 14822), (15, leaf 14823), (31, leaf 14824), (63, leaf 14825), (127, leaf 14817), (255, leaf 14818)],
  branch [(0, leaf 14826), (1, leaf 14827), (2, leaf 14828), (3, leaf 14829), (7, leaf 14830), (15, leaf 14831), (31, leaf 14832)],
  branch [(0, leaf 14833), (1, leaf 14827), (2, leaf 14828), (3, leaf 14834), (7, leaf 11191), (15, leaf 14835), (31, leaf 14836)],
  branch [(0, leaf 14773), (1, leaf 14810), (2, leaf 14837), (3, leaf 14838), (7, leaf 11161), (15, leaf 14839), (31, leaf 14840)],
  branch [(0, leaf 14841), (1, leaf 14842), (2, leaf 14843), (3, leaf 14844), (7, leaf 14845), (15, leaf 14846), (31, leaf 14832)],
  branch [(0, leaf 14841), (1, leaf 14842), (2, leaf 14843), (3, leaf 14847), (7, leaf 14848), (15, leaf 14849), (31, leaf 14850)],
  branch [(0, leaf 14851), (1, leaf 14810), (2, leaf 14852), (3, leaf 14838), (7, leaf 11161), (15, leaf 14839), (31, leaf 14840)],
  branch [(0, leaf 14853), (1, leaf 14854), (2, leaf 14855), (3, leaf 14856), (7, leaf 14857), (15, leaf 14858), (31, leaf 14859), (63, leaf 14860), (127, leaf 14861), (255, leaf 14862)],
  branch [(0, leaf 14863), (1, leaf 14864), (2, leaf 14865), (3, leaf 14866), (7, leaf 14867), (15, leaf 14868), (31, leaf 14832)],
  branch [(0, leaf 14773), (1, leaf 14819), (2, leaf 14869), (3, leaf 14870), (7, leaf 14871), (15, leaf 14872), (31, leaf 14836)],
  branch [(0, leaf 14873), (1, leaf 14827), (2, leaf 14828), (3, leaf 14829), (7, leaf 14830), (15, leaf 14831), (31, leaf 14832)],
  branch [(0, leaf 14833), (1, leaf 14827), (2, leaf 14828), (3, leaf 14834), (7, leaf 11191), (15, leaf 14835), (31, leaf 14836)],
  branch [(0, leaf 14874), (1, leaf 14810), (2, leaf 14875), (3, leaf 14838), (6, leaf 14876), (7, leaf 11161), (15, leaf 14839), (31, leaf 14840)],
  branch [(0, leaf 14841), (1, leaf 14842), (2, leaf 14843), (3, leaf 14844), (7, leaf 14845), (15, leaf 14846), (31, leaf 14832)],
  branch [(0, leaf 14877), (1, leaf 14878), (3, leaf 14879), (7, leaf 14880), (15, leaf 14881), (31, leaf 14832), (128, leaf 14882)],
  branch [(0, leaf 14883), (1, leaf 14819), (3, leaf 14870), (7, leaf 14871), (15, leaf 14872), (31, leaf 14836)],
  branch [(0, leaf 14884), (1, leaf 14827), (3, leaf 14829), (7, leaf 14830), (15, leaf 14831), (31, leaf 14832), (128, leaf 14885)],
  branch [(0, leaf 14886), (128, branch [(0, leaf 15815), (1, leaf 15816), (3, leaf 15817)]), (129, branch [(0, leaf 15818), (1, leaf 15819), (3, leaf 15820)]), (130, leaf 14862), (132, leaf 14887), (136, leaf 14888), (144, branch [(0, leaf 15821), (1, leaf 15822)]), (145, leaf 14818), (160, branch [(0, leaf 15823), (1, leaf 15824), (3, leaf 15825)]), (161, branch [(0, leaf 15818), (1, leaf 15819), (3, leaf 15820)]), (176, branch [(0, leaf 15821), (1, leaf 15826)]), (192, branch [(0, leaf 15827), (1, leaf 15828), (3, leaf 15829)]), (193, branch [(0, leaf 15818), (1, leaf 15819), (3, leaf 15820)]), (208, branch [(0, leaf 15821), (1, leaf 15830)]), (224, branch [(0, leaf 15823), (1, leaf 15824), (3, leaf 15825)]), (225, branch [(0, leaf 15818), (1, leaf 15819), (3, leaf 15820)]), (240, branch [(0, leaf 15821), (1, leaf 15826)])],
  branch [(0, leaf 14889), (1, leaf 14890), (2, leaf 14891), (3, leaf 14892), (7, leaf 14893), (15, leaf 14894), (31, leaf 14895)],
  branch [(0, leaf 14896), (1, leaf 14897), (2, leaf 14898), (3, leaf 14899), (7, leaf 14900), (15, leaf 14901)],
  branch [(0, leaf 14902), (1, leaf 14903), (2, leaf 14904), (3, leaf 14905)],
  branch [(0, leaf 14906), (1, leaf 14890), (2, leaf 14898), (3, leaf 14899), (7, leaf 14900), (15, leaf 14907), (31, leaf 14908)],
  branch [(0, leaf 14909), (1, leaf 14910), (2, leaf 14904), (3, leaf 14911), (7, leaf 14912), (15, leaf 14913), (31, leaf 14895)],
  branch [(0, leaf 14914), (1, leaf 14915), (2, leaf 14916), (3, leaf 14917), (7, leaf 14918), (15, leaf 14919), (31, leaf 14920)],
  branch [(0, leaf 14921), (1, leaf 14897), (2, leaf 14922), (3, leaf 14923), (7, leaf 14924), (15, leaf 14925)],
  branch [(0, leaf 14926), (1, leaf 14903), (2, leaf 14904), (3, leaf 14911), (7, leaf 14912), (15, leaf 14901)],
  branch [(0, leaf 14921), (1, leaf 14927), (2, leaf 14922), (17, leaf 14928), (81, leaf 14929), (209, branch [(0, leaf 15831), (1, leaf 15832)]), (211, branch [(0, leaf 15831), (1, leaf 15833)]), (213, leaf 14930), (215, leaf 14924), (217, leaf 14931), (219, leaf 14932), (223, leaf 14925), (241, branch [(0, leaf 15831), (1, leaf 15832)]), (243, branch [(0, leaf 15831), (1, leaf 15833)])],
  branch [(0, leaf 14926), (1, leaf 14933), (2, leaf 14904), (17, leaf 14934), (19, leaf 14911), (23, leaf 14912), (31, leaf 14901)],
  branch [(0, leaf 14921), (1, leaf 14890), (2, leaf 14922), (3, leaf 14935), (7, leaf 14924), (15, leaf 14936), (31, leaf 14937)],
  branch [(0, leaf 14926), (1, leaf 14910), (2, leaf 14904), (3, leaf 14911), (7, leaf 14912), (15, leaf 14913), (31, leaf 14908)],
  branch [(0, leaf 14938), (1, leaf 14915), (2, leaf 14939), (3, leaf 14917), (7, leaf 14918), (15, leaf 14919), (31, leaf 14940), (63, leaf 14941), (127, leaf 14942), (255, leaf 14943)],
  branch [(0, leaf 14944), (1, leaf 14945), (2, leaf 14946), (3, leaf 14917), (7, leaf 14918), (15, leaf 14919), (31, leaf 14920)],
  branch [(0, leaf 14947), (1, leaf 14948), (2, leaf 14904), (17, leaf 14949), (81, leaf 14950), (209, branch [(0, leaf 15834), (1, leaf 15835)]), (211, branch [(0, leaf 15834), (1, leaf 15836)]), (213, leaf 14951), (215, leaf 14952), (217, leaf 14953), (219, leaf 14954), (223, leaf 14955), (241, branch [(0, leaf 15834), (1, leaf 15835)]), (243, branch [(0, leaf 15834), (1, leaf 15836)]), (255, leaf 14956)],
  branch [(0, leaf 14957), (1, leaf 14897), (2, leaf 14958), (3, leaf 14905)],
  branch [(0, leaf 14773), (1, leaf 14890), (2, leaf 14891), (3, leaf 14892), (7, leaf 14893), (15, leaf 14894), (31, leaf 14895)],
  branch [(0, leaf 14777), (1, leaf 14897), (2, leaf 14898), (3, leaf 14899), (7, leaf 14900), (15, leaf 14901)],
  branch [(0, leaf 14959), (1, leaf 14903), (2, leaf 14904), (3, leaf 14905)],
  branch [(0, leaf 14889), (1, leaf 14890), (2, leaf 14891), (3, leaf 14892), (7, leaf 14893), (15, leaf 14894), (31, leaf 14895)],
  branch [(0, leaf 14896), (1, leaf 14960), (2, leaf 14898), (17, leaf 14961), (19, leaf 14899), (23, leaf 14900), (31, leaf 14901)],
  branch [(0, leaf 14902), (1, leaf 14933), (2, leaf 14904), (17, leaf 14934), (19, leaf 14905)],
  branch [(0, leaf 14906), (1, leaf 14890), (2, leaf 14898), (3, leaf 14899), (7, leaf 14900), (15, leaf 14907), (31, leaf 14908)],
  branch [(0, leaf 14909), (1, leaf 14910), (2, leaf 14904), (3, leaf 14911), (7, leaf 14912), (15, leaf 14913), (31, leaf 14895)],
  branch [(0, leaf 14914), (1, leaf 14915), (2, leaf 14916), (3, leaf 14917), (7, leaf 14918), (15, leaf 14919), (31, leaf 14920)],
  branch [(0, leaf 14921), (1, leaf 14927), (2, leaf 14922), (17, leaf 14928), (81, leaf 14929), (209, branch [(0, leaf 15831), (1, leaf 15832)]), (211, branch [(0, leaf 15831), (1, leaf 15833)]), (213, leaf 14930), (215, leaf 14924), (217, leaf 14931), (219, leaf 14932), (223, leaf 14925), (241, branch [(0, leaf 15831), (1, leaf 15832)]), (243, branch [(0, leaf 15831), (1, leaf 15833)])],
  branch [(0, leaf 14926), (1, leaf 14933), (2, leaf 14904), (17, leaf 14934), (19, leaf 14911), (23, leaf 14912), (31, leaf 14901)],
  branch [(0, leaf 14962), (1, leaf 14897), (3, leaf 14905), (128, leaf 14963)],
  branch [(0, leaf 14964), (1, leaf 14965), (17, leaf 14966), (19, leaf 14905), (128, leaf 14967)],
  branch [(0, leaf 14968), (1, leaf 14890), (3, leaf 14892), (7, leaf 14893), (15, leaf 14894), (31, leaf 14895), (128, leaf 14969)],
  branch [(0, leaf 14970), (1, leaf 14960), (17, leaf 14961), (19, leaf 14899), (23, leaf 14900), (31, leaf 14901), (128, leaf 14971)],
  branch [(0, leaf 14972), (1, leaf 14933), (17, leaf 14934), (19, leaf 14905), (128, leaf 14973)],
  branch [(0, leaf 14974), (128, branch [(0, leaf 15837), (1, leaf 15838), (3, leaf 15839)]), (129, branch [(0, leaf 15840), (1, leaf 15841), (3, leaf 15842)]), (130, leaf 14943), (132, leaf 14975), (136, leaf 14976), (144, branch [(0, leaf 15843), (1, leaf 15844), (3, leaf 15845)]), (145, leaf 14977), (160, branch [(0, leaf 15846), (1, leaf 15847), (3, leaf 15839)]), (161, branch [(0, leaf 15840), (1, leaf 15841), (3, leaf 15842)]), (176, branch [(0, leaf 15843), (1, leaf 15844), (3, leaf 15848)]), (192, branch [(0, leaf 15849), (1, leaf 15850), (3, leaf 15839)]), (193, branch [(0, leaf 15840), (1, leaf 15841), (3, leaf 15842)]), (208, branch [(0, leaf 15843), (1, leaf 15844), (3, leaf 15851)]), (224, branch [(0, leaf 15846), (1, leaf 15847), (3, leaf 15839)]), (225, branch [(0, leaf 15840), (1, leaf 15841), (3, leaf 15842)]), (240, branch [(0, leaf 15843), (1, leaf 15844), (3, leaf 15848)])],
  branch [(0, leaf 14978), (1, leaf 14979), (2, leaf 14980), (3, leaf 14981), (7, leaf 14982), (15, leaf 14983), (31, leaf 14984), (63, leaf 14985), (127, leaf 14986), (255, leaf 14987)],
  branch [(0, leaf 14988), (1, leaf 14989), (2, leaf 14990), (3, leaf 14991), (7, leaf 14992), (15, leaf 14993), (31, leaf 14994)],
  branch [(0, leaf 14995), (1, leaf 14996), (2, leaf 14997), (3, leaf 14998), (7, leaf 14999), (15, leaf 15000), (31, leaf 15001)],
  branch [(0, leaf 15002), (1, leaf 14989), (2, leaf 14990), (3, leaf 15003), (7, leaf 15004), (15, leaf 15005), (31, leaf 15006)],
  branch [(0, leaf 14773), (1, leaf 14996), (2, leaf 15007), (3, leaf 15008), (7, leaf 15009), (15, leaf 15010), (31, leaf 15011)],
  branch [(0, leaf 15012), (1, leaf 15013), (2, leaf 15014), (3, leaf 15015), (7, leaf 15016), (15, leaf 15017), (31, leaf 14994)],
  branch [(0, leaf 15018), (1, leaf 14996), (2, leaf 15019), (3, leaf 15020)],
  branch [(0, leaf 14863), (1, leaf 15021), (2, leaf 14865), (3, leaf 15022), (7, leaf 15023), (15, leaf 15024), (31, leaf 14994)],
  branch [(0, leaf 14773), (1, leaf 14979), (2, leaf 14980), (3, leaf 15025), (7, leaf 12230), (15, leaf 12231), (31, leaf 15006)],
  branch [(0, leaf 14777), (1, leaf 14989), (2, leaf 14990), (3, leaf 14991), (7, leaf 14992), (15, leaf 14993), (31, leaf 14994)],
  branch [(0, leaf 15026), (1, leaf 14996), (2, leaf 15027), (3, leaf 15020)],
  branch [(0, leaf 14978), (1, leaf 14979), (2, leaf 14980), (3, leaf 15028), (7, leaf 15029), (15, leaf 15030), (31, leaf 15031)],
  branch [(0, leaf 14988), (1, leaf 14989), (2, leaf 14990), (3, leaf 14991), (7, leaf 14992), (15, leaf 14993), (31, leaf 14994)],
  branch [(0, leaf 14995), (1, leaf 14996), (2, leaf 14997), (3, leaf 15032)],
  branch [(0, leaf 15033), (1, leaf 15034), (3, leaf 15035), (7, leaf 15036), (15, leaf 15037), (31, leaf 14994), (128, leaf 15038)],
  branch [(0, leaf 15039), (1, leaf 15021), (3, leaf 15022), (7, leaf 15023), (15, leaf 15024), (31, leaf 14994), (128, leaf 15040)],
  branch [(0, leaf 14883), (1, leaf 14979), (3, leaf 15025), (7, leaf 12230), (15, leaf 12231), (31, leaf 15006)],
  branch [(0, leaf 15041), (1, leaf 14989), (3, leaf 14991), (7, leaf 14992), (15, leaf 14993), (31, leaf 14994), (128, leaf 15042)],
  branch [(0, leaf 15043), (2, leaf 15044), (3, leaf 15020), (128, leaf 15045)],
  branch [(0, leaf 15046), (128, branch [(0, leaf 15852), (1, leaf 15853), (3, leaf 15854)]), (129, branch [(0, leaf 15855), (1, leaf 15856), (3, leaf 15857)]), (130, leaf 15047), (132, leaf 15048), (136, leaf 15049), (144, branch [(0, leaf 15858), (1, leaf 15859)]), (145, leaf 14987), (160, branch [(0, leaf 15860), (1, leaf 15861), (3, leaf 15862)]), (161, branch [(0, leaf 15855), (1, leaf 15856), (3, leaf 15857)]), (176, branch [(0, leaf 15858), (1, leaf 15863)]), (192, branch [(0, leaf 15864), (1, leaf 15865), (3, leaf 15866)]), (193, branch [(0, leaf 15855), (1, leaf 15856), (3, leaf 15857)]), (208, branch [(0, leaf 15858), (1, leaf 15867)]), (224, branch [(0, leaf 15860), (1, leaf 15861), (3, leaf 15862)]), (225, branch [(0, leaf 15855), (1, leaf 15856), (3, leaf 15857)]), (240, branch [(0, leaf 15858), (1, leaf 15863)])],
  branch [(0, leaf 14700), (1, leaf 14790), (2, leaf 14685), (3, leaf 15050), (7, leaf 15051), (15, leaf 15052)],
  branch [(0, leaf 14705), (1, leaf 14790), (2, leaf 14707), (3, leaf 15053)],
  branch [(0, leaf 14683), (1, leaf 14694), (2, leaf 14685), (3, leaf 15050), (7, leaf 15051), (15, leaf 15054), (31, leaf 15055)],
  branch [(0, leaf 14732), (1, leaf 14694), (2, leaf 14707), (3, leaf 12288), (7, leaf 12289), (15, leaf 15056), (31, leaf 15057)],
  branch [(0, leaf 14719), (1, leaf 14713), (2, leaf 14720), (3, leaf 15058), (7, leaf 15059), (15, leaf 15060), (31, leaf 15061)],
  branch [(0, leaf 14736), (1, leaf 14790), (2, leaf 14707), (3, leaf 15062), (7, leaf 15063), (15, leaf 15064)],
  branch [(0, leaf 14740), (1, leaf 15065), (2, leaf 14742), (3, leaf 15053)],
  branch [(0, leaf 14767), (1, leaf 14790), (2, leaf 15066), (3, leaf 15067)],
  branch [(0, leaf 14773), (1, leaf 14694), (2, leaf 14695), (3, leaf 15068), (7, leaf 15069), (15, leaf 15070), (31, leaf 15071)],
  branch [(0, leaf 14777), (1, leaf 14790), (2, leaf 14685), (3, leaf 15050), (7, leaf 15051), (15, leaf 15052)],
  branch [(0, leaf 14778), (1, leaf 14790), (2, leaf 14707), (3, leaf 15053)],
  branch [(0, leaf 14700), (1, leaf 14688), (2, leaf 14685), (17, leaf 15072), (19, leaf 15050), (23, leaf 15051), (31, leaf 15052)],
  branch [(0, leaf 14705), (1, leaf 15073), (2, leaf 14707), (17, leaf 15074), (19, leaf 15053)],
  branch [(0, leaf 14789), (1, leaf 14790), (3, leaf 15067), (128, leaf 14794)],
  branch [(0, leaf 15075), (1, leaf 15076), (17, leaf 15077), (19, leaf 15067), (128, leaf 15078)],
  branch [(0, leaf 14797), (1, leaf 14694), (3, leaf 15068), (7, leaf 15069), (15, leaf 15070), (31, leaf 15071), (128, leaf 14798)],
  branch [(0, leaf 14799), (1, leaf 14688), (17, leaf 15072), (19, leaf 15050), (23, leaf 15051), (31, leaf 15052), (128, leaf 14800)],
  branch [(0, leaf 14801), (1, leaf 15073), (17, leaf 15074), (19, leaf 15053), (128, leaf 14802)],
  branch [(0, leaf 15079), (128, branch [(0, leaf 15799), (1, leaf 15800), (3, leaf 15868)]), (129, branch [(0, leaf 15802), (1, leaf 15869), (3, leaf 15870)]), (130, leaf 15080), (132, leaf 15081), (136, leaf 15082), (144, branch [(0, leaf 15805), (1, leaf 15806)]), (145, leaf 15083), (160, branch [(0, leaf 15807), (1, leaf 15808), (3, leaf 15868)]), (161, branch [(0, leaf 15802), (1, leaf 15869), (3, leaf 15870)]), (176, branch [(0, leaf 15805), (1, leaf 15810)]), (192, branch [(0, leaf 15811), (1, leaf 15812), (3, leaf 15868)]), (193, branch [(0, leaf 15802), (1, leaf 15869), (3, leaf 15870)]), (208, branch [(0, leaf 15805), (1, leaf 15814)]), (224, branch [(0, leaf 15807), (1, leaf 15808), (3, leaf 15868)]), (225, branch [(0, leaf 15802), (1, leaf 15869), (3, leaf 15870)]), (240, branch [(0, leaf 15805), (1, leaf 15810)])],
  branch [(0, leaf 14767), (1, leaf 14768), (2, leaf 14769), (3, leaf 15084)],
  branch [(0, leaf 15085), (1, leaf 14790), (2, leaf 15086), (3, leaf 14701), (7, leaf 14702), (15, leaf 14703), (31, leaf 14704)],
  branch [(0, leaf 14779), (1, leaf 14790), (2, leaf 14780), (3, leaf 15084)],
  branch [(0, leaf 15087), (1, leaf 14768), (2, leaf 14769), (3, leaf 15088), (7, leaf 15089), (15, leaf 15090), (31, leaf 15091)],
  branch [(0, leaf 15092), (1, leaf 14768), (2, leaf 14769), (3, leaf 14701), (7, leaf 14702), (15, leaf 14703), (31, leaf 14704)],
  branch [(0, leaf 15093), (1, leaf 15094), (2, leaf 14769), (3, leaf 15095), (7, leaf 15096)],
  branch [(0, leaf 14712), (1, leaf 14768), (2, leaf 14714), (3, leaf 15084)],
  branch [(0, leaf 15097), (2, leaf 15098), (3, leaf 14728), (4, leaf 15099), (5, leaf 15100), (7, leaf 14729), (15, leaf 14730), (31, leaf 14731), (32, leaf 15101)],
  branch [(0, leaf 15102), (2, leaf 15103), (3, leaf 15095), (7, leaf 15104), (15, leaf 15105), (31, leaf 15106), (64, leaf 15107)],
  branch [(0, leaf 15108), (2, leaf 15109), (3, leaf 14708), (7, leaf 14709), (15, leaf 14710), (31, leaf 14704), (64, leaf 15110)],
  branch [(0, leaf 15111), (2, leaf 15112), (3, leaf 14737), (4, leaf 15113), (5, leaf 15114), (7, leaf 14738), (15, leaf 14739), (32, leaf 15115)],
  branch [(0, leaf 15116), (1, leaf 15117), (3, leaf 15118), (7, leaf 15096), (128, leaf 15119)],
  branch [(0, leaf 15120), (2, leaf 12470), (3, leaf 15121), (7, leaf 15096), (64, leaf 15122)],
  branch [(0, leaf 14789), (1, leaf 14790), (3, leaf 15084), (128, leaf 14794)],
  branch [(0, leaf 14795), (1, leaf 14768), (3, leaf 15084), (128, leaf 14796)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 2816) (leaf 0))

private theorem checked2816_2820 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2820) :
    checkRoot i = true :=
  checkBlock_sound (start := 2816) (count := 4) (by decide +kernel) i hl hh
private theorem checked2820_2824 (i : Nat) (hl : 2820 ≤ i) (hh : i < 2824) :
    checkRoot i = true :=
  checkBlock_sound (start := 2820) (count := 4) (by decide +kernel) i hl hh
private theorem checked2816_2824 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2824) :
    checkRoot i = true :=
  replay_split checked2816_2820 checked2820_2824 i hl hh
private theorem checked2824_2828 (i : Nat) (hl : 2824 ≤ i) (hh : i < 2828) :
    checkRoot i = true :=
  checkBlock_sound (start := 2824) (count := 4) (by decide +kernel) i hl hh
private theorem checked2828_2832 (i : Nat) (hl : 2828 ≤ i) (hh : i < 2832) :
    checkRoot i = true :=
  checkBlock_sound (start := 2828) (count := 4) (by decide +kernel) i hl hh
private theorem checked2824_2832 (i : Nat) (hl : 2824 ≤ i) (hh : i < 2832) :
    checkRoot i = true :=
  replay_split checked2824_2828 checked2828_2832 i hl hh
private theorem checked2816_2832 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2832) :
    checkRoot i = true :=
  replay_split checked2816_2824 checked2824_2832 i hl hh
private theorem checked2832_2836 (i : Nat) (hl : 2832 ≤ i) (hh : i < 2836) :
    checkRoot i = true :=
  checkBlock_sound (start := 2832) (count := 4) (by decide +kernel) i hl hh
private theorem checked2836_2840 (i : Nat) (hl : 2836 ≤ i) (hh : i < 2840) :
    checkRoot i = true :=
  checkBlock_sound (start := 2836) (count := 4) (by decide +kernel) i hl hh
private theorem checked2832_2840 (i : Nat) (hl : 2832 ≤ i) (hh : i < 2840) :
    checkRoot i = true :=
  replay_split checked2832_2836 checked2836_2840 i hl hh
private theorem checked2840_2844 (i : Nat) (hl : 2840 ≤ i) (hh : i < 2844) :
    checkRoot i = true :=
  checkBlock_sound (start := 2840) (count := 4) (by decide +kernel) i hl hh
private theorem checked2844_2848 (i : Nat) (hl : 2844 ≤ i) (hh : i < 2848) :
    checkRoot i = true :=
  checkBlock_sound (start := 2844) (count := 4) (by decide +kernel) i hl hh
private theorem checked2840_2848 (i : Nat) (hl : 2840 ≤ i) (hh : i < 2848) :
    checkRoot i = true :=
  replay_split checked2840_2844 checked2844_2848 i hl hh
private theorem checked2832_2848 (i : Nat) (hl : 2832 ≤ i) (hh : i < 2848) :
    checkRoot i = true :=
  replay_split checked2832_2840 checked2840_2848 i hl hh
private theorem checked2816_2848 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2848) :
    checkRoot i = true :=
  replay_split checked2816_2832 checked2832_2848 i hl hh
private theorem checked2848_2852 (i : Nat) (hl : 2848 ≤ i) (hh : i < 2852) :
    checkRoot i = true :=
  checkBlock_sound (start := 2848) (count := 4) (by decide +kernel) i hl hh
private theorem checked2852_2856 (i : Nat) (hl : 2852 ≤ i) (hh : i < 2856) :
    checkRoot i = true :=
  checkBlock_sound (start := 2852) (count := 4) (by decide +kernel) i hl hh
private theorem checked2848_2856 (i : Nat) (hl : 2848 ≤ i) (hh : i < 2856) :
    checkRoot i = true :=
  replay_split checked2848_2852 checked2852_2856 i hl hh
private theorem checked2856_2860 (i : Nat) (hl : 2856 ≤ i) (hh : i < 2860) :
    checkRoot i = true :=
  checkBlock_sound (start := 2856) (count := 4) (by decide +kernel) i hl hh
private theorem checked2860_2864 (i : Nat) (hl : 2860 ≤ i) (hh : i < 2864) :
    checkRoot i = true :=
  checkBlock_sound (start := 2860) (count := 4) (by decide +kernel) i hl hh
private theorem checked2856_2864 (i : Nat) (hl : 2856 ≤ i) (hh : i < 2864) :
    checkRoot i = true :=
  replay_split checked2856_2860 checked2860_2864 i hl hh
private theorem checked2848_2864 (i : Nat) (hl : 2848 ≤ i) (hh : i < 2864) :
    checkRoot i = true :=
  replay_split checked2848_2856 checked2856_2864 i hl hh
private theorem checked2864_2868 (i : Nat) (hl : 2864 ≤ i) (hh : i < 2868) :
    checkRoot i = true :=
  checkBlock_sound (start := 2864) (count := 4) (by decide +kernel) i hl hh
private theorem checked2868_2872 (i : Nat) (hl : 2868 ≤ i) (hh : i < 2872) :
    checkRoot i = true :=
  checkBlock_sound (start := 2868) (count := 4) (by decide +kernel) i hl hh
private theorem checked2864_2872 (i : Nat) (hl : 2864 ≤ i) (hh : i < 2872) :
    checkRoot i = true :=
  replay_split checked2864_2868 checked2868_2872 i hl hh
private theorem checked2872_2876 (i : Nat) (hl : 2872 ≤ i) (hh : i < 2876) :
    checkRoot i = true :=
  checkBlock_sound (start := 2872) (count := 4) (by decide +kernel) i hl hh
private theorem checked2876_2880 (i : Nat) (hl : 2876 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  checkBlock_sound (start := 2876) (count := 4) (by decide +kernel) i hl hh
private theorem checked2872_2880 (i : Nat) (hl : 2872 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  replay_split checked2872_2876 checked2876_2880 i hl hh
private theorem checked2864_2880 (i : Nat) (hl : 2864 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  replay_split checked2864_2872 checked2872_2880 i hl hh
private theorem checked2848_2880 (i : Nat) (hl : 2848 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  replay_split checked2848_2864 checked2864_2880 i hl hh
private theorem checked2816_2880 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2880) :
    checkRoot i = true :=
  replay_split checked2816_2848 checked2848_2880 i hl hh
private theorem checked2880_2884 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2884) :
    checkRoot i = true :=
  checkBlock_sound (start := 2880) (count := 4) (by decide +kernel) i hl hh
private theorem checked2884_2888 (i : Nat) (hl : 2884 ≤ i) (hh : i < 2888) :
    checkRoot i = true :=
  checkBlock_sound (start := 2884) (count := 4) (by decide +kernel) i hl hh
private theorem checked2880_2888 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2888) :
    checkRoot i = true :=
  replay_split checked2880_2884 checked2884_2888 i hl hh
private theorem checked2888_2892 (i : Nat) (hl : 2888 ≤ i) (hh : i < 2892) :
    checkRoot i = true :=
  checkBlock_sound (start := 2888) (count := 4) (by decide +kernel) i hl hh
private theorem checked2892_2896 (i : Nat) (hl : 2892 ≤ i) (hh : i < 2896) :
    checkRoot i = true :=
  checkBlock_sound (start := 2892) (count := 4) (by decide +kernel) i hl hh
private theorem checked2888_2896 (i : Nat) (hl : 2888 ≤ i) (hh : i < 2896) :
    checkRoot i = true :=
  replay_split checked2888_2892 checked2892_2896 i hl hh
private theorem checked2880_2896 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2896) :
    checkRoot i = true :=
  replay_split checked2880_2888 checked2888_2896 i hl hh
private theorem checked2896_2900 (i : Nat) (hl : 2896 ≤ i) (hh : i < 2900) :
    checkRoot i = true :=
  checkBlock_sound (start := 2896) (count := 4) (by decide +kernel) i hl hh
private theorem checked2900_2904 (i : Nat) (hl : 2900 ≤ i) (hh : i < 2904) :
    checkRoot i = true :=
  checkBlock_sound (start := 2900) (count := 4) (by decide +kernel) i hl hh
private theorem checked2896_2904 (i : Nat) (hl : 2896 ≤ i) (hh : i < 2904) :
    checkRoot i = true :=
  replay_split checked2896_2900 checked2900_2904 i hl hh
private theorem checked2904_2908 (i : Nat) (hl : 2904 ≤ i) (hh : i < 2908) :
    checkRoot i = true :=
  checkBlock_sound (start := 2904) (count := 4) (by decide +kernel) i hl hh
private theorem checked2908_2912 (i : Nat) (hl : 2908 ≤ i) (hh : i < 2912) :
    checkRoot i = true :=
  checkBlock_sound (start := 2908) (count := 4) (by decide +kernel) i hl hh
private theorem checked2904_2912 (i : Nat) (hl : 2904 ≤ i) (hh : i < 2912) :
    checkRoot i = true :=
  replay_split checked2904_2908 checked2908_2912 i hl hh
private theorem checked2896_2912 (i : Nat) (hl : 2896 ≤ i) (hh : i < 2912) :
    checkRoot i = true :=
  replay_split checked2896_2904 checked2904_2912 i hl hh
private theorem checked2880_2912 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2912) :
    checkRoot i = true :=
  replay_split checked2880_2896 checked2896_2912 i hl hh
private theorem checked2912_2916 (i : Nat) (hl : 2912 ≤ i) (hh : i < 2916) :
    checkRoot i = true :=
  checkBlock_sound (start := 2912) (count := 4) (by decide +kernel) i hl hh
private theorem checked2916_2920 (i : Nat) (hl : 2916 ≤ i) (hh : i < 2920) :
    checkRoot i = true :=
  checkBlock_sound (start := 2916) (count := 4) (by decide +kernel) i hl hh
private theorem checked2912_2920 (i : Nat) (hl : 2912 ≤ i) (hh : i < 2920) :
    checkRoot i = true :=
  replay_split checked2912_2916 checked2916_2920 i hl hh
private theorem checked2920_2924 (i : Nat) (hl : 2920 ≤ i) (hh : i < 2924) :
    checkRoot i = true :=
  checkBlock_sound (start := 2920) (count := 4) (by decide +kernel) i hl hh
private theorem checked2924_2928 (i : Nat) (hl : 2924 ≤ i) (hh : i < 2928) :
    checkRoot i = true :=
  checkBlock_sound (start := 2924) (count := 4) (by decide +kernel) i hl hh
private theorem checked2920_2928 (i : Nat) (hl : 2920 ≤ i) (hh : i < 2928) :
    checkRoot i = true :=
  replay_split checked2920_2924 checked2924_2928 i hl hh
private theorem checked2912_2928 (i : Nat) (hl : 2912 ≤ i) (hh : i < 2928) :
    checkRoot i = true :=
  replay_split checked2912_2920 checked2920_2928 i hl hh
private theorem checked2928_2932 (i : Nat) (hl : 2928 ≤ i) (hh : i < 2932) :
    checkRoot i = true :=
  checkBlock_sound (start := 2928) (count := 4) (by decide +kernel) i hl hh
private theorem checked2932_2936 (i : Nat) (hl : 2932 ≤ i) (hh : i < 2936) :
    checkRoot i = true :=
  checkBlock_sound (start := 2932) (count := 4) (by decide +kernel) i hl hh
private theorem checked2928_2936 (i : Nat) (hl : 2928 ≤ i) (hh : i < 2936) :
    checkRoot i = true :=
  replay_split checked2928_2932 checked2932_2936 i hl hh
private theorem checked2936_2940 (i : Nat) (hl : 2936 ≤ i) (hh : i < 2940) :
    checkRoot i = true :=
  checkBlock_sound (start := 2936) (count := 4) (by decide +kernel) i hl hh
private theorem checked2940_2944 (i : Nat) (hl : 2940 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  checkBlock_sound (start := 2940) (count := 4) (by decide +kernel) i hl hh
private theorem checked2936_2944 (i : Nat) (hl : 2936 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2936_2940 checked2940_2944 i hl hh
private theorem checked2928_2944 (i : Nat) (hl : 2928 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2928_2936 checked2936_2944 i hl hh
private theorem checked2912_2944 (i : Nat) (hl : 2912 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2912_2928 checked2928_2944 i hl hh
private theorem checked2880_2944 (i : Nat) (hl : 2880 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2880_2912 checked2912_2944 i hl hh
private theorem checked2816_2944 (i : Nat) (hl : 2816 ≤ i) (hh : i < 2944) :
    checkRoot i = true :=
  replay_split checked2816_2880 checked2880_2944 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2816 ≤ i)
    (hh : i < 2944) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2816_2944 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2816
