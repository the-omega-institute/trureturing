/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots5760
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 5760. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5760

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 23767), (1, leaf 23743), (2, leaf 23757), (3, leaf 23745), (7, leaf 23741)],
  branch [(0, leaf 23768), (1, leaf 23769), (2, leaf 23759), (3, leaf 23770)],
  branch [(0, leaf 23771), (1, leaf 23772), (2, leaf 23773), (3, leaf 23770)],
  branch [(0, leaf 23774), (1, leaf 23756), (2, leaf 23757), (3, leaf 23775)],
  branch [(0, leaf 23776), (1, leaf 23769), (2, leaf 23759), (3, leaf 23777)],
  branch [(0, leaf 23726), (1, leaf 23727), (2, leaf 23728), (3, leaf 23775)],
  branch [(0, leaf 23778), (1, leaf 23743), (2, leaf 23759), (3, leaf 23738)],
  branch [(0, leaf 23762), (1, leaf 23779), (2, leaf 23751), (3, leaf 23780), (7, leaf 23746), (15, leaf 23781)],
  branch [(0, leaf 23774), (1, leaf 23756), (2, leaf 23757), (3, leaf 23782), (7, leaf 23783)],
  branch [(0, leaf 23776), (1, leaf 23779), (2, leaf 23759), (3, leaf 23784), (7, leaf 23785), (15, leaf 23786)],
  branch [(0, leaf 23787), (1, leaf 23788), (2, leaf 23789), (3, leaf 23734)],
  branch [(0, leaf 23790), (1, leaf 23791), (2, leaf 23744), (3, leaf 23770)],
  branch [(0, leaf 23792), (1, leaf 23750), (2, leaf 23751), (3, leaf 23775)],
  branch [(0, leaf 23793), (1, leaf 23756), (2, leaf 23757), (3, leaf 23734)],
  branch [(0, leaf 23794), (1, leaf 23769), (2, leaf 23759), (3, leaf 23770)],
  branch [(0, leaf 23795), (1, leaf 23727), (2, leaf 23796), (3, leaf 23734)],
  branch [(0, leaf 23749), (1, leaf 23750), (2, leaf 23751), (3, leaf 23752), (7, leaf 23783)],
  branch [(0, leaf 23762), (1, leaf 23763), (2, leaf 23751), (3, leaf 23764), (7, leaf 23797)],
  branch [(0, leaf 23798), (1, leaf 23799), (3, leaf 23734), (128, leaf 23800)],
  branch [(0, leaf 23801), (1, leaf 23750), (3, leaf 23775), (128, leaf 23802)],
  branch [(0, leaf 23803), (128, leaf 23804)],
  branch [(0, leaf 23805), (1, leaf 23806), (2, leaf 23691), (3, leaf 23807), (7, leaf 23808), (15, leaf 23809), (31, leaf 23810)],
  branch [(0, leaf 23811), (1, leaf 23812), (2, leaf 23691), (3, leaf 23813), (7, leaf 23814), (15, leaf 23815), (31, leaf 23816)],
  branch [(0, leaf 23817), (1, leaf 23818), (2, leaf 23819), (3, leaf 23820), (7, leaf 23821), (15, leaf 23822)],
  branch [(0, leaf 23823), (1, leaf 23806), (2, leaf 23698), (3, leaf 23824), (7, leaf 23675), (15, leaf 23825), (31, leaf 23810)],
  branch [(0, leaf 23826), (1, leaf 23827), (2, leaf 23673), (3, leaf 23828), (7, leaf 23829), (15, leaf 23689)],
  branch [(0, leaf 23830), (1, leaf 23831), (2, leaf 23832), (3, leaf 23705)],
  branch [(0, leaf 23833), (1, leaf 23834), (2, leaf 23691), (3, leaf 23835)],
  branch [(0, leaf 23836), (1, leaf 23837), (2, leaf 23838), (3, leaf 23705)],
  branch [(0, leaf 23839), (1, leaf 23840), (2, leaf 23673), (3, leaf 23841), (7, leaf 23842), (15, leaf 23843)],
  branch [(0, leaf 23844), (1, leaf 23845), (2, leaf 23832), (3, leaf 23824), (7, leaf 23846)],
  branch [(0, leaf 23805), (1, leaf 23847), (2, leaf 23691), (3, leaf 23712)],
  branch [(0, leaf 23848), (1, leaf 23849), (2, leaf 23850), (3, leaf 23712)],
  branch [(0, leaf 23851), (1, leaf 23837), (2, leaf 23852), (3, leaf 23705)],
  branch [(0, leaf 23817), (1, leaf 23849), (2, leaf 23819), (3, leaf 23712)],
  branch [(0, leaf 23853), (1, leaf 23854), (2, leaf 23855), (3, leaf 23705)],
  branch [(0, leaf 23856), (1, leaf 23857), (2, leaf 23698), (3, leaf 23712)],
  branch [(0, leaf 23858), (1, leaf 23827), (2, leaf 23673), (3, leaf 23714)],
  branch [(0, leaf 23859), (1, leaf 23831), (2, leaf 23832), (3, leaf 23705)],
  branch [(0, leaf 23860), (1, leaf 23847), (2, leaf 23691), (3, leaf 23712)],
  branch [(0, leaf 23861), (1, leaf 23837), (2, leaf 23862), (3, leaf 23705)],
  branch [(0, leaf 23823), (1, leaf 23863), (2, leaf 23698), (3, leaf 23864), (7, leaf 23865), (15, leaf 23866)],
  branch [(0, leaf 23826), (1, leaf 23827), (2, leaf 23673), (3, leaf 23828), (7, leaf 23867)],
  branch [(0, leaf 23830), (1, leaf 23831), (2, leaf 23832), (3, leaf 23705)],
  branch [(0, leaf 23836), (1, leaf 23837), (2, leaf 23838), (3, leaf 23705)],
  branch [(0, leaf 23868), (1, leaf 23716), (3, leaf 23705), (128, leaf 23869)],
  branch [(0, leaf 23870), (1, leaf 23854), (3, leaf 23705), (128, leaf 23871)],
  branch [(0, leaf 23872), (1, leaf 23873), (2, leaf 23874), (3, leaf 23875), (7, leaf 23876), (15, leaf 23877)],
  branch [(0, leaf 23878), (1, leaf 23873), (2, leaf 23879), (3, leaf 23880)],
  branch [(0, leaf 23771), (1, leaf 23881), (2, leaf 23882), (3, leaf 23880)],
  branch [(0, leaf 23883), (1, leaf 23881), (2, leaf 23884), (3, leaf 23885), (7, leaf 23886), (15, leaf 23887)],
  branch [(0, leaf 23888), (1, leaf 23889), (2, leaf 23890), (3, leaf 23891)],
  branch [(0, leaf 23892), (1, leaf 23893), (2, leaf 23894), (3, leaf 23891)],
  branch [(0, leaf 23895), (1, leaf 23873), (2, leaf 23874), (3, leaf 23880)],
  branch [(0, leaf 23896), (1, leaf 23893), (2, leaf 23897), (3, leaf 23875), (7, leaf 23876), (15, leaf 23877)],
  branch [(0, leaf 23898), (1, leaf 23893), (2, leaf 23879), (3, leaf 23891)],
  branch [(0, leaf 23899), (1, leaf 23900), (2, leaf 23901), (3, leaf 23891)],
  branch [(0, leaf 23883), (1, leaf 23881), (2, leaf 23884), (3, leaf 23891)],
  branch [(0, leaf 23902), (1, leaf 23881), (2, leaf 23903), (3, leaf 23891)],
  branch [(0, leaf 23904), (1, leaf 23881), (2, leaf 23905), (3, leaf 23885), (7, leaf 23886), (15, leaf 23887)],
  branch [(0, leaf 23906), (1, leaf 23881), (2, leaf 23907), (3, leaf 23891)],
  branch [(0, leaf 23908), (1, leaf 23893), (3, leaf 23891), (128, leaf 23909)],
  branch [(0, leaf 23910), (2, leaf 23911), (3, leaf 23891), (128, leaf 23912)],
  branch [(0, leaf 23913), (1, leaf 23914), (2, leaf 23915), (3, leaf 23916)],
  branch [(0, leaf 23805), (1, leaf 23917), (2, leaf 23918), (3, leaf 23919)],
  branch [(0, leaf 23913), (1, leaf 23920), (2, leaf 23915), (3, leaf 23921), (7, leaf 23922), (15, leaf 23923)],
  branch [(0, leaf 23811), (1, leaf 23924), (2, leaf 23918), (3, leaf 23925), (7, leaf 23926), (15, leaf 23927)],
  branch [(0, leaf 23861), (1, leaf 23928), (2, leaf 23929), (3, leaf 23916)],
  branch [(0, leaf 23930), (1, leaf 23928), (2, leaf 23931), (3, leaf 23916)],
  branch [(0, leaf 23848), (1, leaf 23928), (2, leaf 23932), (3, leaf 23933), (7, leaf 23934)],
  branch [(0, leaf 23935), (1, leaf 23936), (2, leaf 23915), (3, leaf 23916)],
  branch [(0, leaf 23856), (1, leaf 23937), (2, leaf 23938), (3, leaf 23919)],
  branch [(0, leaf 23939), (1, leaf 23940), (2, leaf 23915), (3, leaf 23941), (7, leaf 23942), (15, leaf 23927)],
  branch [(0, leaf 23913), (1, leaf 23914), (2, leaf 23915), (3, leaf 23916)],
  branch [(0, leaf 23860), (1, leaf 23917), (2, leaf 23918), (3, leaf 23916)],
  branch [(0, leaf 23861), (1, leaf 23928), (2, leaf 23929), (3, leaf 23916)],
  branch [(0, leaf 23823), (1, leaf 23937), (2, leaf 23938), (3, leaf 23943), (7, leaf 23934)],
  branch [(0, leaf 23868), (1, leaf 23944), (3, leaf 23916), (128, leaf 23869)],
  branch [(0, leaf 23792), (1, leaf 23945), (2, leaf 23946), (3, leaf 23947), (7, leaf 23948), (15, leaf 23949)],
  branch [(0, leaf 23950), (1, leaf 23951), (2, leaf 23737), (3, leaf 23952)],
  branch [(0, leaf 23953), (1, leaf 23954), (2, leaf 23955), (3, leaf 23956)],
  branch [(0, leaf 23957), (1, leaf 23958), (2, leaf 23959), (3, leaf 23952)],
  branch [(0, leaf 23792), (1, leaf 23960), (2, leaf 23946), (3, leaf 23961)],
  branch [(0, leaf 23962), (1, leaf 23963), (2, leaf 23964), (3, leaf 23956)],
  branch [(0, leaf 23965), (1, leaf 23966), (2, leaf 23967), (3, leaf 23952)],
  branch [(0, leaf 23968), (1, leaf 23969), (2, leaf 23970), (3, leaf 23956)],
  branch [(0, leaf 23971), (1, leaf 23969), (2, leaf 23972), (3, leaf 23956)],
  branch [(0, leaf 23973), (1, leaf 23966), (2, leaf 23967), (3, leaf 23974)],
  branch [(0, leaf 23975), (1, leaf 23969), (3, leaf 23956), (64, leaf 23976)],
  branch [(0, leaf 23950), (1, leaf 23951), (2, leaf 23737), (3, leaf 23952)],
  branch [(0, leaf 23977), (1, leaf 23978), (3, leaf 23956), (128, leaf 23979)],
  branch [(0, leaf 23980), (1, leaf 23966), (3, leaf 23952), (128, leaf 23981)],
  branch [(0, leaf 23982), (1, leaf 23983), (2, leaf 23984), (3, leaf 23985), (7, leaf 23986), (15, leaf 23987)],
  branch [(0, leaf 23957), (1, leaf 23988), (2, leaf 23984), (3, leaf 23989)],
  branch [(0, leaf 23965), (1, leaf 23990), (2, leaf 23991), (3, leaf 23992)],
  branch [(0, leaf 23993), (1, leaf 23994), (2, leaf 23995), (3, leaf 23996)],
  branch [(0, leaf 23997), (1, leaf 23998), (2, leaf 23995), (3, leaf 23999), (7, leaf 24000)],
  branch [(0, leaf 24001), (1, leaf 24002), (2, leaf 23995), (3, leaf 24003), (7, leaf 24004)],
  branch [(0, leaf 23957), (1, leaf 23994), (2, leaf 23995), (3, leaf 23996)],
  branch [(0, leaf 23771), (1, leaf 23772), (2, leaf 23773), (3, leaf 23770)],
  branch [(0, leaf 23790), (1, leaf 23791), (2, leaf 23744), (3, leaf 23770)],
  branch [(0, leaf 24005), (1, leaf 23750), (2, leaf 24006), (3, leaf 24007)],
  branch [(0, leaf 23795), (1, leaf 23727), (2, leaf 23796), (3, leaf 24007)],
  branch [(0, leaf 23872), (1, leaf 23763), (2, leaf 23744), (3, leaf 23764), (7, leaf 24008)],
  branch [(0, leaf 23771), (1, leaf 23772), (2, leaf 23773), (3, leaf 23770)],
  branch [(0, leaf 24009), (1, leaf 23727), (2, leaf 24010), (3, leaf 24007)],
  branch [(0, leaf 24011), (1, leaf 23799), (3, leaf 24007), (128, leaf 24012)],
  branch [(0, leaf 24013), (1, leaf 23791), (3, leaf 23770), (128, leaf 24014)],
  branch [(0, leaf 23856), (1, leaf 23937), (2, leaf 23698), (3, leaf 24015)],
  branch [(0, leaf 23939), (1, leaf 23827), (2, leaf 24016), (3, leaf 24017)],
  branch [(0, leaf 24018), (1, leaf 23914), (2, leaf 23698), (3, leaf 23919)],
  branch [(0, leaf 24019), (1, leaf 24020), (2, leaf 24021), (3, leaf 24022), (7, leaf 24023)],
  branch [(0, leaf 23953), (1, leaf 24024), (2, leaf 24025), (3, leaf 24026), (7, leaf 24023)],
  branch [(0, leaf 24027), (1, leaf 24020), (2, leaf 24028), (3, leaf 24022), (7, leaf 24023)],
  branch [(0, leaf 24029), (1, leaf 24020), (3, leaf 24022), (7, leaf 24023), (128, leaf 24030)],
  branch [(0, leaf 24031), (1, leaf 24032), (2, leaf 24033), (3, leaf 24034), (7, leaf 24035)],
  branch [(0, leaf 24036), (1, leaf 24037), (2, leaf 24038), (3, leaf 24039), (7, leaf 24040)],
  branch [(0, leaf 24041), (1, leaf 24032), (2, leaf 24033), (3, leaf 24034), (7, leaf 24042)],
  branch [(0, leaf 24043), (1, leaf 24044), (2, leaf 24045), (3, leaf 24046)],
  branch [(0, leaf 24031), (1, leaf 24032), (2, leaf 24033), (3, leaf 24034), (7, leaf 24035)],
  branch [(0, leaf 23760), (1, leaf 24047), (2, leaf 23761), (3, leaf 24048)],
  branch [(0, leaf 24005), (1, leaf 23763), (2, leaf 24006), (3, leaf 23764), (7, leaf 24049)],
  branch [(0, leaf 23767), (1, leaf 24050), (2, leaf 23757), (3, leaf 24051), (7, leaf 24052)],
  branch [(0, leaf 23774), (1, leaf 23756), (2, leaf 23757), (3, leaf 23775)],
  branch [(0, leaf 23787), (1, leaf 24053), (2, leaf 23789), (3, leaf 24048)],
  branch [(0, leaf 24054), (1, leaf 24055), (2, leaf 24006), (3, leaf 24048)],
  branch [(0, leaf 24005), (1, leaf 23750), (2, leaf 24006), (3, leaf 24056)],
  branch [(0, leaf 24057), (1, leaf 23750), (2, leaf 23789), (3, leaf 24056)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 5760) (leaf 0))

private theorem checked5760_5764 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5764) :
    checkRoot i = true :=
  checkBlock_sound (start := 5760) (count := 4) (by decide +kernel) i hl hh
private theorem checked5764_5768 (i : Nat) (hl : 5764 ≤ i) (hh : i < 5768) :
    checkRoot i = true :=
  checkBlock_sound (start := 5764) (count := 4) (by decide +kernel) i hl hh
private theorem checked5760_5768 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5768) :
    checkRoot i = true :=
  replay_split checked5760_5764 checked5764_5768 i hl hh
private theorem checked5768_5772 (i : Nat) (hl : 5768 ≤ i) (hh : i < 5772) :
    checkRoot i = true :=
  checkBlock_sound (start := 5768) (count := 4) (by decide +kernel) i hl hh
private theorem checked5772_5776 (i : Nat) (hl : 5772 ≤ i) (hh : i < 5776) :
    checkRoot i = true :=
  checkBlock_sound (start := 5772) (count := 4) (by decide +kernel) i hl hh
private theorem checked5768_5776 (i : Nat) (hl : 5768 ≤ i) (hh : i < 5776) :
    checkRoot i = true :=
  replay_split checked5768_5772 checked5772_5776 i hl hh
private theorem checked5760_5776 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5776) :
    checkRoot i = true :=
  replay_split checked5760_5768 checked5768_5776 i hl hh
private theorem checked5776_5780 (i : Nat) (hl : 5776 ≤ i) (hh : i < 5780) :
    checkRoot i = true :=
  checkBlock_sound (start := 5776) (count := 4) (by decide +kernel) i hl hh
private theorem checked5780_5784 (i : Nat) (hl : 5780 ≤ i) (hh : i < 5784) :
    checkRoot i = true :=
  checkBlock_sound (start := 5780) (count := 4) (by decide +kernel) i hl hh
private theorem checked5776_5784 (i : Nat) (hl : 5776 ≤ i) (hh : i < 5784) :
    checkRoot i = true :=
  replay_split checked5776_5780 checked5780_5784 i hl hh
private theorem checked5784_5788 (i : Nat) (hl : 5784 ≤ i) (hh : i < 5788) :
    checkRoot i = true :=
  checkBlock_sound (start := 5784) (count := 4) (by decide +kernel) i hl hh
private theorem checked5788_5792 (i : Nat) (hl : 5788 ≤ i) (hh : i < 5792) :
    checkRoot i = true :=
  checkBlock_sound (start := 5788) (count := 4) (by decide +kernel) i hl hh
private theorem checked5784_5792 (i : Nat) (hl : 5784 ≤ i) (hh : i < 5792) :
    checkRoot i = true :=
  replay_split checked5784_5788 checked5788_5792 i hl hh
private theorem checked5776_5792 (i : Nat) (hl : 5776 ≤ i) (hh : i < 5792) :
    checkRoot i = true :=
  replay_split checked5776_5784 checked5784_5792 i hl hh
private theorem checked5760_5792 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5792) :
    checkRoot i = true :=
  replay_split checked5760_5776 checked5776_5792 i hl hh
private theorem checked5792_5796 (i : Nat) (hl : 5792 ≤ i) (hh : i < 5796) :
    checkRoot i = true :=
  checkBlock_sound (start := 5792) (count := 4) (by decide +kernel) i hl hh
private theorem checked5796_5800 (i : Nat) (hl : 5796 ≤ i) (hh : i < 5800) :
    checkRoot i = true :=
  checkBlock_sound (start := 5796) (count := 4) (by decide +kernel) i hl hh
private theorem checked5792_5800 (i : Nat) (hl : 5792 ≤ i) (hh : i < 5800) :
    checkRoot i = true :=
  replay_split checked5792_5796 checked5796_5800 i hl hh
private theorem checked5800_5804 (i : Nat) (hl : 5800 ≤ i) (hh : i < 5804) :
    checkRoot i = true :=
  checkBlock_sound (start := 5800) (count := 4) (by decide +kernel) i hl hh
private theorem checked5804_5808 (i : Nat) (hl : 5804 ≤ i) (hh : i < 5808) :
    checkRoot i = true :=
  checkBlock_sound (start := 5804) (count := 4) (by decide +kernel) i hl hh
private theorem checked5800_5808 (i : Nat) (hl : 5800 ≤ i) (hh : i < 5808) :
    checkRoot i = true :=
  replay_split checked5800_5804 checked5804_5808 i hl hh
private theorem checked5792_5808 (i : Nat) (hl : 5792 ≤ i) (hh : i < 5808) :
    checkRoot i = true :=
  replay_split checked5792_5800 checked5800_5808 i hl hh
private theorem checked5808_5812 (i : Nat) (hl : 5808 ≤ i) (hh : i < 5812) :
    checkRoot i = true :=
  checkBlock_sound (start := 5808) (count := 4) (by decide +kernel) i hl hh
private theorem checked5812_5816 (i : Nat) (hl : 5812 ≤ i) (hh : i < 5816) :
    checkRoot i = true :=
  checkBlock_sound (start := 5812) (count := 4) (by decide +kernel) i hl hh
private theorem checked5808_5816 (i : Nat) (hl : 5808 ≤ i) (hh : i < 5816) :
    checkRoot i = true :=
  replay_split checked5808_5812 checked5812_5816 i hl hh
private theorem checked5816_5820 (i : Nat) (hl : 5816 ≤ i) (hh : i < 5820) :
    checkRoot i = true :=
  checkBlock_sound (start := 5816) (count := 4) (by decide +kernel) i hl hh
private theorem checked5820_5824 (i : Nat) (hl : 5820 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  checkBlock_sound (start := 5820) (count := 4) (by decide +kernel) i hl hh
private theorem checked5816_5824 (i : Nat) (hl : 5816 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  replay_split checked5816_5820 checked5820_5824 i hl hh
private theorem checked5808_5824 (i : Nat) (hl : 5808 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  replay_split checked5808_5816 checked5816_5824 i hl hh
private theorem checked5792_5824 (i : Nat) (hl : 5792 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  replay_split checked5792_5808 checked5808_5824 i hl hh
private theorem checked5760_5824 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5824) :
    checkRoot i = true :=
  replay_split checked5760_5792 checked5792_5824 i hl hh
private theorem checked5824_5828 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5828) :
    checkRoot i = true :=
  checkBlock_sound (start := 5824) (count := 4) (by decide +kernel) i hl hh
private theorem checked5828_5832 (i : Nat) (hl : 5828 ≤ i) (hh : i < 5832) :
    checkRoot i = true :=
  checkBlock_sound (start := 5828) (count := 4) (by decide +kernel) i hl hh
private theorem checked5824_5832 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5832) :
    checkRoot i = true :=
  replay_split checked5824_5828 checked5828_5832 i hl hh
private theorem checked5832_5836 (i : Nat) (hl : 5832 ≤ i) (hh : i < 5836) :
    checkRoot i = true :=
  checkBlock_sound (start := 5832) (count := 4) (by decide +kernel) i hl hh
private theorem checked5836_5840 (i : Nat) (hl : 5836 ≤ i) (hh : i < 5840) :
    checkRoot i = true :=
  checkBlock_sound (start := 5836) (count := 4) (by decide +kernel) i hl hh
private theorem checked5832_5840 (i : Nat) (hl : 5832 ≤ i) (hh : i < 5840) :
    checkRoot i = true :=
  replay_split checked5832_5836 checked5836_5840 i hl hh
private theorem checked5824_5840 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5840) :
    checkRoot i = true :=
  replay_split checked5824_5832 checked5832_5840 i hl hh
private theorem checked5840_5844 (i : Nat) (hl : 5840 ≤ i) (hh : i < 5844) :
    checkRoot i = true :=
  checkBlock_sound (start := 5840) (count := 4) (by decide +kernel) i hl hh
private theorem checked5844_5848 (i : Nat) (hl : 5844 ≤ i) (hh : i < 5848) :
    checkRoot i = true :=
  checkBlock_sound (start := 5844) (count := 4) (by decide +kernel) i hl hh
private theorem checked5840_5848 (i : Nat) (hl : 5840 ≤ i) (hh : i < 5848) :
    checkRoot i = true :=
  replay_split checked5840_5844 checked5844_5848 i hl hh
private theorem checked5848_5852 (i : Nat) (hl : 5848 ≤ i) (hh : i < 5852) :
    checkRoot i = true :=
  checkBlock_sound (start := 5848) (count := 4) (by decide +kernel) i hl hh
private theorem checked5852_5856 (i : Nat) (hl : 5852 ≤ i) (hh : i < 5856) :
    checkRoot i = true :=
  checkBlock_sound (start := 5852) (count := 4) (by decide +kernel) i hl hh
private theorem checked5848_5856 (i : Nat) (hl : 5848 ≤ i) (hh : i < 5856) :
    checkRoot i = true :=
  replay_split checked5848_5852 checked5852_5856 i hl hh
private theorem checked5840_5856 (i : Nat) (hl : 5840 ≤ i) (hh : i < 5856) :
    checkRoot i = true :=
  replay_split checked5840_5848 checked5848_5856 i hl hh
private theorem checked5824_5856 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5856) :
    checkRoot i = true :=
  replay_split checked5824_5840 checked5840_5856 i hl hh
private theorem checked5856_5860 (i : Nat) (hl : 5856 ≤ i) (hh : i < 5860) :
    checkRoot i = true :=
  checkBlock_sound (start := 5856) (count := 4) (by decide +kernel) i hl hh
private theorem checked5860_5864 (i : Nat) (hl : 5860 ≤ i) (hh : i < 5864) :
    checkRoot i = true :=
  checkBlock_sound (start := 5860) (count := 4) (by decide +kernel) i hl hh
private theorem checked5856_5864 (i : Nat) (hl : 5856 ≤ i) (hh : i < 5864) :
    checkRoot i = true :=
  replay_split checked5856_5860 checked5860_5864 i hl hh
private theorem checked5864_5868 (i : Nat) (hl : 5864 ≤ i) (hh : i < 5868) :
    checkRoot i = true :=
  checkBlock_sound (start := 5864) (count := 4) (by decide +kernel) i hl hh
private theorem checked5868_5872 (i : Nat) (hl : 5868 ≤ i) (hh : i < 5872) :
    checkRoot i = true :=
  checkBlock_sound (start := 5868) (count := 4) (by decide +kernel) i hl hh
private theorem checked5864_5872 (i : Nat) (hl : 5864 ≤ i) (hh : i < 5872) :
    checkRoot i = true :=
  replay_split checked5864_5868 checked5868_5872 i hl hh
private theorem checked5856_5872 (i : Nat) (hl : 5856 ≤ i) (hh : i < 5872) :
    checkRoot i = true :=
  replay_split checked5856_5864 checked5864_5872 i hl hh
private theorem checked5872_5876 (i : Nat) (hl : 5872 ≤ i) (hh : i < 5876) :
    checkRoot i = true :=
  checkBlock_sound (start := 5872) (count := 4) (by decide +kernel) i hl hh
private theorem checked5876_5880 (i : Nat) (hl : 5876 ≤ i) (hh : i < 5880) :
    checkRoot i = true :=
  checkBlock_sound (start := 5876) (count := 4) (by decide +kernel) i hl hh
private theorem checked5872_5880 (i : Nat) (hl : 5872 ≤ i) (hh : i < 5880) :
    checkRoot i = true :=
  replay_split checked5872_5876 checked5876_5880 i hl hh
private theorem checked5880_5884 (i : Nat) (hl : 5880 ≤ i) (hh : i < 5884) :
    checkRoot i = true :=
  checkBlock_sound (start := 5880) (count := 4) (by decide +kernel) i hl hh
private theorem checked5884_5888 (i : Nat) (hl : 5884 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  checkBlock_sound (start := 5884) (count := 4) (by decide +kernel) i hl hh
private theorem checked5880_5888 (i : Nat) (hl : 5880 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5880_5884 checked5884_5888 i hl hh
private theorem checked5872_5888 (i : Nat) (hl : 5872 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5872_5880 checked5880_5888 i hl hh
private theorem checked5856_5888 (i : Nat) (hl : 5856 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5856_5872 checked5872_5888 i hl hh
private theorem checked5824_5888 (i : Nat) (hl : 5824 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5824_5856 checked5856_5888 i hl hh
private theorem checked5760_5888 (i : Nat) (hl : 5760 ≤ i) (hh : i < 5888) :
    checkRoot i = true :=
  replay_split checked5760_5824 checked5824_5888 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5760 ≤ i)
    (hh : i < 5888) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5760_5888 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5760
