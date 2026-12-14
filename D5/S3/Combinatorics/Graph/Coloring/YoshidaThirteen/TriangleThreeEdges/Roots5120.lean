/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots5120
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 5120. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5120

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 21825), (1, leaf 21826), (2, leaf 21827), (3, leaf 21828), (7, leaf 21829), (15, leaf 21830), (31, leaf 21831), (63, leaf 21832), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21835), (1, leaf 21836), (2, leaf 21837), (3, leaf 21822), (7, leaf 21838), (15, leaf 21839), (31, leaf 21840), (63, leaf 21841), (127, leaf 21842), (255, leaf 21843)],
  branch [(0, leaf 21585), (1, leaf 21844), (2, leaf 21821), (3, leaf 21845), (7, leaf 21846), (15, leaf 21847), (31, leaf 21848), (63, leaf 21849), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21850), (1, leaf 21836), (2, leaf 21827), (3, leaf 21851), (7, leaf 21852), (15, leaf 21853), (31, leaf 21854), (63, leaf 21855), (127, leaf 21819), (255, leaf 21820)],
  branch [(0, leaf 21856), (1, leaf 21857), (2, leaf 21827), (3, leaf 21858), (7, leaf 21859), (15, leaf 21860), (31, leaf 21861), (63, leaf 21862), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21863), (1, leaf 21864), (2, leaf 21865), (3, leaf 21866), (7, leaf 21867), (15, leaf 21868), (31, leaf 21869), (63, leaf 21870), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21811), (1, leaf 21844), (2, leaf 21813), (3, leaf 21845), (7, leaf 21846), (15, leaf 21847), (31, leaf 21848), (63, leaf 21849), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21871), (1, leaf 21872), (2, leaf 21837), (3, leaf 21822), (7, leaf 21873), (15, leaf 21824)],
  branch [(0, leaf 21585), (1, leaf 21812), (2, leaf 21821), (3, leaf 21814), (7, leaf 21815), (15, leaf 21874)],
  branch [(0, leaf 21585), (1, leaf 21844), (2, leaf 21821), (3, leaf 21845), (7, leaf 21846), (15, leaf 21847), (31, leaf 21848), (63, leaf 21849), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21811), (1, leaf 21812), (2, leaf 21813), (3, leaf 21814), (7, leaf 21815), (15, leaf 21875)],
  branch [(0, leaf 21811), (1, leaf 21844), (2, leaf 21813), (3, leaf 21845), (7, leaf 21846), (15, leaf 21847), (31, leaf 21848), (63, leaf 21849), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21876), (1, leaf 21844), (2, leaf 21877), (3, leaf 21845), (7, leaf 21846), (15, leaf 21847), (31, leaf 21848), (63, leaf 21849), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21878), (1, leaf 21879), (2, leaf 21837), (3, leaf 21880), (7, leaf 21881), (15, leaf 21882), (31, leaf 21883), (63, leaf 21884), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21574), (1, leaf 21826), (2, leaf 21827), (3, leaf 21828), (7, leaf 21829), (15, leaf 21830), (31, leaf 21831), (63, leaf 21832), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21835), (1, leaf 21836), (2, leaf 21837), (3, leaf 21851), (7, leaf 21852), (15, leaf 21874)],
  branch [(0, leaf 21871), (1, leaf 21857), (2, leaf 21837), (3, leaf 21858), (7, leaf 21859), (15, leaf 21860), (31, leaf 21861), (63, leaf 21862), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21585), (1, leaf 21844), (2, leaf 21821), (3, leaf 21845), (7, leaf 21846), (15, leaf 21847), (31, leaf 21848), (63, leaf 21849), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21825), (1, leaf 21826), (2, leaf 21827), (3, leaf 21828), (7, leaf 21829), (15, leaf 21830), (31, leaf 21831), (63, leaf 21832), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21850), (1, leaf 21836), (2, leaf 21827), (3, leaf 21851), (7, leaf 21852), (15, leaf 21875)],
  branch [(0, leaf 21856), (1, leaf 21857), (2, leaf 21827), (3, leaf 21858), (7, leaf 21859), (15, leaf 21860), (31, leaf 21861), (63, leaf 21862), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21863), (1, leaf 21864), (2, leaf 21865), (3, leaf 21866), (7, leaf 21867), (15, leaf 21868), (31, leaf 21869), (63, leaf 21870), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21811), (1, leaf 21844), (2, leaf 21813), (3, leaf 21845), (7, leaf 21846), (15, leaf 21847), (31, leaf 21848), (63, leaf 21849), (127, leaf 21833), (255, leaf 21834)],
  branch [(0, leaf 21885), (1, leaf 21886), (3, leaf 21887), (7, leaf 21888), (15, leaf 21889), (31, leaf 21890), (63, leaf 21891), (127, leaf 21833), (128, leaf 21892), (255, leaf 21834)],
  branch [(0, leaf 21893), (1, leaf 21826), (3, leaf 21828), (7, leaf 21829), (15, leaf 21830), (31, leaf 21831), (63, leaf 21832), (127, leaf 21833), (128, leaf 21894), (255, leaf 21834)],
  branch [(0, leaf 21895), (1, leaf 21896), (2, leaf 21897), (3, leaf 21898), (7, leaf 21899), (15, leaf 21900), (31, leaf 21901)],
  branch [(0, leaf 21902), (1, leaf 21903), (2, leaf 21897), (3, leaf 21904), (7, leaf 21905), (15, leaf 21906), (31, leaf 21907)],
  branch [(0, leaf 21696), (1, leaf 21908), (2, leaf 21909), (3, leaf 21910), (7, leaf 21911), (15, leaf 21912), (31, leaf 21907)],
  branch [(0, leaf 21913), (1, leaf 21914), (2, leaf 21915), (3, leaf 21916), (7, leaf 21917), (15, leaf 21918)],
  branch [(0, leaf 21902), (1, leaf 21914), (2, leaf 21897), (3, leaf 21898), (7, leaf 21919), (15, leaf 21920), (31, leaf 21921)],
  branch [(0, leaf 21696), (1, leaf 21922), (2, leaf 21909), (3, leaf 21923), (7, leaf 21924), (15, leaf 21925)],
  branch [(0, leaf 21696), (1, leaf 21908), (2, leaf 21909), (3, leaf 21910), (7, leaf 21911), (15, leaf 21912), (31, leaf 21907)],
  branch [(0, leaf 21926), (1, leaf 21922), (2, leaf 21927), (3, leaf 21916), (7, leaf 21928), (15, leaf 21929)],
  branch [(0, leaf 21729), (1, leaf 21930), (2, leaf 21897), (3, leaf 21931), (7, leaf 21932), (15, leaf 21933), (31, leaf 21907)],
  branch [(0, leaf 21934), (1, leaf 21896), (2, leaf 21915), (3, leaf 21916), (7, leaf 21917), (15, leaf 21918)],
  branch [(0, leaf 21913), (1, leaf 21903), (2, leaf 21915), (3, leaf 21935)],
  branch [(0, leaf 21926), (1, leaf 21908), (2, leaf 21927), (3, leaf 21935)],
  branch [(0, leaf 21895), (1, leaf 21896), (2, leaf 21897), (3, leaf 21936), (7, leaf 21937), (15, leaf 21938)],
  branch [(0, leaf 21902), (1, leaf 21903), (2, leaf 21897), (3, leaf 21904), (7, leaf 21905), (15, leaf 21906), (31, leaf 21907)],
  branch [(0, leaf 21691), (1, leaf 21939), (2, leaf 21940), (3, leaf 21941), (7, leaf 21942), (15, leaf 21943), (31, leaf 21944)],
  branch [(0, leaf 21696), (1, leaf 21908), (2, leaf 21909), (3, leaf 21910), (7, leaf 21911), (15, leaf 21912), (31, leaf 21907)],
  branch [(0, leaf 21913), (1, leaf 21914), (2, leaf 21915), (3, leaf 21916), (7, leaf 21919), (15, leaf 21929)],
  branch [(0, leaf 21926), (1, leaf 21922), (2, leaf 21927), (3, leaf 21923), (7, leaf 21924), (15, leaf 21925)],
  branch [(0, leaf 21926), (1, leaf 21908), (2, leaf 21927), (3, leaf 21935)],
  branch [(0, leaf 21895), (1, leaf 21896), (2, leaf 21897), (3, leaf 21898), (7, leaf 21899), (15, leaf 21900), (31, leaf 21901)],
  branch [(0, leaf 21902), (1, leaf 21903), (2, leaf 21897), (3, leaf 21904), (7, leaf 21905), (15, leaf 21906), (31, leaf 21907)],
  branch [(0, leaf 21691), (1, leaf 21939), (2, leaf 21940), (3, leaf 21941), (7, leaf 21942), (15, leaf 21943), (31, leaf 21945), (63, leaf 21946), (127, leaf 21947), (255, leaf 21948)],
  branch [(0, leaf 21696), (1, leaf 21908), (2, leaf 21909), (3, leaf 21910), (7, leaf 21911), (15, leaf 21912), (31, leaf 21907)],
  branch [(0, leaf 21902), (1, leaf 21914), (2, leaf 21897), (3, leaf 21898), (7, leaf 21919), (15, leaf 21920), (31, leaf 21921)],
  branch [(0, leaf 21716), (1, leaf 21949), (2, leaf 21940), (3, leaf 21950), (7, leaf 21951), (15, leaf 21938)],
  branch [(0, leaf 21696), (1, leaf 21922), (2, leaf 21909), (3, leaf 21923), (7, leaf 21924), (15, leaf 21925)],
  branch [(0, leaf 21727), (1, leaf 21939), (2, leaf 21940), (3, leaf 21941), (7, leaf 21942), (15, leaf 21943), (31, leaf 21944)],
  branch [(0, leaf 21696), (1, leaf 21908), (2, leaf 21909), (3, leaf 21910), (7, leaf 21911), (15, leaf 21912), (31, leaf 21907)],
  branch [(0, leaf 21952), (1, leaf 21908), (2, leaf 21953), (3, leaf 21910), (7, leaf 21911), (15, leaf 21912), (31, leaf 21944)],
  branch [(0, leaf 21954), (1, leaf 21955), (2, leaf 21915), (3, leaf 21935)],
  branch [(0, leaf 21374), (1, leaf 21930), (2, leaf 21897), (3, leaf 21931), (7, leaf 21932), (15, leaf 21933), (31, leaf 21907)],
  branch [(0, leaf 21934), (1, leaf 21896), (2, leaf 21915), (3, leaf 21936), (7, leaf 21937), (15, leaf 21938)],
  branch [(0, leaf 21913), (1, leaf 21903), (2, leaf 21915), (3, leaf 21935)],
  branch [(0, leaf 21926), (1, leaf 21908), (2, leaf 21927), (3, leaf 21935)],
  branch [(0, leaf 21729), (1, leaf 21930), (2, leaf 21897), (3, leaf 21931), (7, leaf 21932), (15, leaf 21933), (31, leaf 21907)],
  branch [(0, leaf 21895), (1, leaf 21896), (2, leaf 21897), (3, leaf 21936), (7, leaf 21937), (15, leaf 21938)],
  branch [(0, leaf 21902), (1, leaf 21903), (2, leaf 21897), (3, leaf 21904), (7, leaf 21905), (15, leaf 21906), (31, leaf 21907)],
  branch [(0, leaf 21691), (1, leaf 21939), (2, leaf 21940), (3, leaf 21941), (7, leaf 21942), (15, leaf 21943), (31, leaf 21944)],
  branch [(0, leaf 21696), (1, leaf 21908), (2, leaf 21909), (3, leaf 21910), (7, leaf 21911), (15, leaf 21912), (31, leaf 21907)],
  branch [(0, leaf 21956), (1, leaf 21957), (3, leaf 21935), (128, leaf 21958)],
  branch [(0, leaf 21799), (1, leaf 21930), (3, leaf 21931), (7, leaf 21932), (15, leaf 21933), (31, leaf 21907), (128, leaf 21800)],
  branch [(0, leaf 21825), (1, leaf 21959), (2, leaf 21960), (3, leaf 21961), (7, leaf 21962), (15, leaf 21963), (31, leaf 21964)],
  branch [(0, leaf 21965), (1, leaf 21959), (2, leaf 21966), (3, leaf 21961), (7, leaf 21967), (15, leaf 21968), (31, leaf 21969)],
  branch [(0, leaf 21528), (1, leaf 21970), (2, leaf 21516), (3, leaf 21971), (7, leaf 21972)],
  branch [(0, leaf 21973), (1, leaf 21959), (2, leaf 21974), (3, leaf 21961), (7, leaf 21972)],
  branch [(0, leaf 21535), (1, leaf 21975), (2, leaf 21976), (3, leaf 21977), (7, leaf 21972)],
  branch [(0, leaf 21978), (1, leaf 21959), (2, leaf 21966), (3, leaf 21961), (7, leaf 21979), (15, leaf 21980), (31, leaf 21981)],
  branch [(0, leaf 21548), (1, leaf 21982), (2, leaf 21983), (3, leaf 21984), (7, leaf 21985), (15, leaf 21986), (31, leaf 21969)],
  branch [(0, leaf 21561), (1, leaf 21959), (2, leaf 21974), (3, leaf 21961), (7, leaf 21979), (15, leaf 21987)],
  branch [(0, leaf 21472), (1, leaf 21959), (2, leaf 21976), (3, leaf 21961), (7, leaf 21972)],
  branch [(0, leaf 21574), (1, leaf 21988), (2, leaf 21960), (3, leaf 21989), (7, leaf 21962), (15, leaf 21963), (31, leaf 21964)],
  branch [(0, leaf 21580), (1, leaf 21988), (2, leaf 21966), (3, leaf 21989), (7, leaf 21967), (15, leaf 21968), (31, leaf 21969)],
  branch [(0, leaf 21581), (1, leaf 21988), (2, leaf 21974), (3, leaf 21989), (7, leaf 21972)],
  branch [(0, leaf 21825), (1, leaf 21959), (2, leaf 21960), (3, leaf 21961), (7, leaf 21962), (15, leaf 21963), (31, leaf 21964)],
  branch [(0, leaf 21965), (1, leaf 21959), (2, leaf 21966), (3, leaf 21961), (7, leaf 21967), (15, leaf 21968), (31, leaf 21969)],
  branch [(0, leaf 21528), (1, leaf 21970), (2, leaf 21516), (3, leaf 21971), (7, leaf 21972)],
  branch [(0, leaf 21973), (1, leaf 21959), (2, leaf 21974), (3, leaf 21961), (7, leaf 21972)],
  branch [(0, leaf 21535), (1, leaf 21975), (2, leaf 21976), (3, leaf 21977), (7, leaf 21972)],
  branch [(0, leaf 21885), (1, leaf 21988), (3, leaf 21989), (7, leaf 21972), (128, leaf 21892)],
  branch [(0, leaf 21990), (1, leaf 21959), (3, leaf 21961), (7, leaf 21972), (128, leaf 21991)],
  branch [(0, leaf 21992), (1, leaf 21993), (2, leaf 21994), (3, leaf 21995), (7, leaf 21996), (15, leaf 21997), (31, leaf 21998)],
  branch [(0, leaf 21603), (1, leaf 21993), (2, leaf 21999), (3, leaf 22000)],
  branch [(0, leaf 21472), (1, leaf 22001), (2, leaf 22002), (3, leaf 22003), (7, leaf 22004), (15, leaf 22005), (31, leaf 22006)],
  branch [(0, leaf 21475), (1, leaf 22007), (2, leaf 22008), (3, leaf 22009), (7, leaf 22010), (15, leaf 22011), (31, leaf 21998)],
  branch [(0, leaf 21478), (1, leaf 22012), (2, leaf 22013), (3, leaf 22014), (7, leaf 22015), (15, leaf 22016), (31, leaf 22006)],
  branch [(0, leaf 21480), (1, leaf 22017), (2, leaf 22018), (3, leaf 22019), (7, leaf 22020), (15, leaf 22021), (31, leaf 22022)],
  branch [(0, leaf 21482), (1, leaf 22023), (2, leaf 22024), (3, leaf 22000)],
  branch [(0, leaf 22025), (1, leaf 22026), (2, leaf 22027), (3, leaf 22028), (7, leaf 22029), (15, leaf 22030), (31, leaf 22006)],
  branch [(0, leaf 22031), (1, leaf 22032), (3, leaf 22033), (7, leaf 22034), (15, leaf 22035), (31, leaf 21998), (64, leaf 22036)],
  branch [(0, leaf 21992), (1, leaf 21993), (2, leaf 21994), (3, leaf 21995), (7, leaf 21996), (15, leaf 21997), (31, leaf 21998)],
  branch [(0, leaf 21214), (1, leaf 22017), (2, leaf 22018), (3, leaf 22019), (7, leaf 22020), (15, leaf 22021), (31, leaf 22037)],
  branch [(0, leaf 22038), (1, leaf 22023), (2, leaf 22024), (3, leaf 22000)],
  branch [(0, leaf 21603), (1, leaf 21993), (2, leaf 21999), (3, leaf 22000)],
  branch [(0, leaf 22039), (1, leaf 22040), (3, leaf 22041), (7, leaf 22042), (15, leaf 22043), (31, leaf 22006), (128, leaf 22044)],
  branch [(0, leaf 22045), (1, leaf 22012), (3, leaf 22014), (7, leaf 22015), (15, leaf 22016), (31, leaf 22006), (64, leaf 22036), (128, leaf 22046)],
  branch [(0, leaf 22047), (2, leaf 22048), (3, leaf 22028), (7, leaf 22029), (15, leaf 22030), (31, leaf 22006), (128, leaf 22049)],
  branch [(0, leaf 21439), (1, leaf 22050), (2, leaf 22051), (3, leaf 22052), (7, leaf 22053), (15, leaf 22054), (31, leaf 22055)],
  branch [(0, leaf 21484), (1, leaf 22056), (2, leaf 22057), (3, leaf 22058), (7, leaf 22059), (15, leaf 22060)],
  branch [(0, leaf 21484), (1, leaf 22050), (2, leaf 22057), (3, leaf 22061)],
  branch [(0, leaf 22062), (1, leaf 22063), (2, leaf 22064), (3, leaf 22061)],
  branch [(0, leaf 21475), (1, leaf 22065), (2, leaf 22066), (3, leaf 22067), (7, leaf 22068), (15, leaf 22069), (31, leaf 22055)],
  branch [(0, leaf 22070), (1, leaf 22071), (2, leaf 22064), (3, leaf 22072), (7, leaf 22073), (15, leaf 22074)],
  branch [(0, leaf 22075), (1, leaf 22076), (2, leaf 22064), (3, leaf 22061)],
  branch [(0, leaf 21484), (1, leaf 22050), (2, leaf 22057), (3, leaf 22061)],
  branch [(0, leaf 21486), (1, leaf 22065), (2, leaf 22066), (3, leaf 22067), (7, leaf 22068), (15, leaf 22069), (31, leaf 22055)],
  branch [(0, leaf 22077), (1, leaf 22071), (2, leaf 22066), (3, leaf 22072), (7, leaf 22073), (15, leaf 22074)],
  branch [(0, leaf 22078), (1, leaf 22076), (2, leaf 22066), (3, leaf 22079), (7, leaf 22080), (15, leaf 22081), (31, leaf 22055)],
  branch [(0, leaf 21435), (1, leaf 22082), (2, leaf 22083), (3, leaf 22084), (7, leaf 22085), (15, leaf 22086), (31, leaf 22087)],
  branch [(0, leaf 21439), (1, leaf 22050), (2, leaf 22051), (3, leaf 22052), (7, leaf 22053), (15, leaf 22054), (31, leaf 22055)],
  branch [(0, leaf 21488), (1, leaf 22088), (3, leaf 22061), (128, leaf 21491)],
  branch [(0, leaf 21494), (1, leaf 22065), (3, leaf 22067), (7, leaf 22068), (15, leaf 22069), (31, leaf 22055), (128, leaf 21495)],
  branch [(0, leaf 22089), (1, leaf 22090), (2, leaf 22091), (3, leaf 22092), (7, leaf 22093), (15, leaf 22094), (31, leaf 22095)],
  branch [(0, leaf 21585), (1, leaf 22096), (2, leaf 21821), (3, leaf 22097)],
  branch [(0, leaf 22098), (1, leaf 22099), (2, leaf 22100), (3, leaf 22101)],
  branch [(0, leaf 21574), (1, leaf 22102), (2, leaf 22103), (3, leaf 22104), (7, leaf 22105), (15, leaf 22106), (31, leaf 22095)],
  branch [(0, leaf 21835), (1, leaf 22107), (2, leaf 22100), (3, leaf 22097)],
  branch [(0, leaf 21871), (1, leaf 22108), (2, leaf 22100), (3, leaf 22109), (7, leaf 22110)],
  branch [(0, leaf 21585), (1, leaf 22090), (2, leaf 21821), (3, leaf 22101)],
  branch [(0, leaf 22111), (1, leaf 22112), (2, leaf 22103), (3, leaf 22113), (7, leaf 22114)],
  branch [(0, leaf 22089), (1, leaf 22090), (2, leaf 22091), (3, leaf 22092), (7, leaf 22093), (15, leaf 22094), (31, leaf 22095)],
  branch [(0, leaf 21595), (1, leaf 21886), (3, leaf 22101), (128, leaf 21600)],
  branch [(0, leaf 21729), (1, leaf 22115), (2, leaf 21344), (3, leaf 22116), (7, leaf 22117), (15, leaf 22118), (31, leaf 21907)],
  branch [(0, leaf 22119), (1, leaf 22120), (2, leaf 22121), (3, leaf 22122)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 5120) (leaf 0))

private theorem checked5120_5124 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5124) :
    checkRoot i = true :=
  checkBlock_sound (start := 5120) (count := 4) (by decide +kernel) i hl hh
private theorem checked5124_5128 (i : Nat) (hl : 5124 ≤ i) (hh : i < 5128) :
    checkRoot i = true :=
  checkBlock_sound (start := 5124) (count := 4) (by decide +kernel) i hl hh
private theorem checked5120_5128 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5128) :
    checkRoot i = true :=
  replay_split checked5120_5124 checked5124_5128 i hl hh
private theorem checked5128_5132 (i : Nat) (hl : 5128 ≤ i) (hh : i < 5132) :
    checkRoot i = true :=
  checkBlock_sound (start := 5128) (count := 4) (by decide +kernel) i hl hh
private theorem checked5132_5136 (i : Nat) (hl : 5132 ≤ i) (hh : i < 5136) :
    checkRoot i = true :=
  checkBlock_sound (start := 5132) (count := 4) (by decide +kernel) i hl hh
private theorem checked5128_5136 (i : Nat) (hl : 5128 ≤ i) (hh : i < 5136) :
    checkRoot i = true :=
  replay_split checked5128_5132 checked5132_5136 i hl hh
private theorem checked5120_5136 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5136) :
    checkRoot i = true :=
  replay_split checked5120_5128 checked5128_5136 i hl hh
private theorem checked5136_5140 (i : Nat) (hl : 5136 ≤ i) (hh : i < 5140) :
    checkRoot i = true :=
  checkBlock_sound (start := 5136) (count := 4) (by decide +kernel) i hl hh
private theorem checked5140_5144 (i : Nat) (hl : 5140 ≤ i) (hh : i < 5144) :
    checkRoot i = true :=
  checkBlock_sound (start := 5140) (count := 4) (by decide +kernel) i hl hh
private theorem checked5136_5144 (i : Nat) (hl : 5136 ≤ i) (hh : i < 5144) :
    checkRoot i = true :=
  replay_split checked5136_5140 checked5140_5144 i hl hh
private theorem checked5144_5148 (i : Nat) (hl : 5144 ≤ i) (hh : i < 5148) :
    checkRoot i = true :=
  checkBlock_sound (start := 5144) (count := 4) (by decide +kernel) i hl hh
private theorem checked5148_5152 (i : Nat) (hl : 5148 ≤ i) (hh : i < 5152) :
    checkRoot i = true :=
  checkBlock_sound (start := 5148) (count := 4) (by decide +kernel) i hl hh
private theorem checked5144_5152 (i : Nat) (hl : 5144 ≤ i) (hh : i < 5152) :
    checkRoot i = true :=
  replay_split checked5144_5148 checked5148_5152 i hl hh
private theorem checked5136_5152 (i : Nat) (hl : 5136 ≤ i) (hh : i < 5152) :
    checkRoot i = true :=
  replay_split checked5136_5144 checked5144_5152 i hl hh
private theorem checked5120_5152 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5152) :
    checkRoot i = true :=
  replay_split checked5120_5136 checked5136_5152 i hl hh
private theorem checked5152_5156 (i : Nat) (hl : 5152 ≤ i) (hh : i < 5156) :
    checkRoot i = true :=
  checkBlock_sound (start := 5152) (count := 4) (by decide +kernel) i hl hh
private theorem checked5156_5160 (i : Nat) (hl : 5156 ≤ i) (hh : i < 5160) :
    checkRoot i = true :=
  checkBlock_sound (start := 5156) (count := 4) (by decide +kernel) i hl hh
private theorem checked5152_5160 (i : Nat) (hl : 5152 ≤ i) (hh : i < 5160) :
    checkRoot i = true :=
  replay_split checked5152_5156 checked5156_5160 i hl hh
private theorem checked5160_5164 (i : Nat) (hl : 5160 ≤ i) (hh : i < 5164) :
    checkRoot i = true :=
  checkBlock_sound (start := 5160) (count := 4) (by decide +kernel) i hl hh
private theorem checked5164_5168 (i : Nat) (hl : 5164 ≤ i) (hh : i < 5168) :
    checkRoot i = true :=
  checkBlock_sound (start := 5164) (count := 4) (by decide +kernel) i hl hh
private theorem checked5160_5168 (i : Nat) (hl : 5160 ≤ i) (hh : i < 5168) :
    checkRoot i = true :=
  replay_split checked5160_5164 checked5164_5168 i hl hh
private theorem checked5152_5168 (i : Nat) (hl : 5152 ≤ i) (hh : i < 5168) :
    checkRoot i = true :=
  replay_split checked5152_5160 checked5160_5168 i hl hh
private theorem checked5168_5172 (i : Nat) (hl : 5168 ≤ i) (hh : i < 5172) :
    checkRoot i = true :=
  checkBlock_sound (start := 5168) (count := 4) (by decide +kernel) i hl hh
private theorem checked5172_5176 (i : Nat) (hl : 5172 ≤ i) (hh : i < 5176) :
    checkRoot i = true :=
  checkBlock_sound (start := 5172) (count := 4) (by decide +kernel) i hl hh
private theorem checked5168_5176 (i : Nat) (hl : 5168 ≤ i) (hh : i < 5176) :
    checkRoot i = true :=
  replay_split checked5168_5172 checked5172_5176 i hl hh
private theorem checked5176_5180 (i : Nat) (hl : 5176 ≤ i) (hh : i < 5180) :
    checkRoot i = true :=
  checkBlock_sound (start := 5176) (count := 4) (by decide +kernel) i hl hh
private theorem checked5180_5184 (i : Nat) (hl : 5180 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  checkBlock_sound (start := 5180) (count := 4) (by decide +kernel) i hl hh
private theorem checked5176_5184 (i : Nat) (hl : 5176 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  replay_split checked5176_5180 checked5180_5184 i hl hh
private theorem checked5168_5184 (i : Nat) (hl : 5168 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  replay_split checked5168_5176 checked5176_5184 i hl hh
private theorem checked5152_5184 (i : Nat) (hl : 5152 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  replay_split checked5152_5168 checked5168_5184 i hl hh
private theorem checked5120_5184 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  replay_split checked5120_5152 checked5152_5184 i hl hh
private theorem checked5184_5188 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5188) :
    checkRoot i = true :=
  checkBlock_sound (start := 5184) (count := 4) (by decide +kernel) i hl hh
private theorem checked5188_5192 (i : Nat) (hl : 5188 ≤ i) (hh : i < 5192) :
    checkRoot i = true :=
  checkBlock_sound (start := 5188) (count := 4) (by decide +kernel) i hl hh
private theorem checked5184_5192 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5192) :
    checkRoot i = true :=
  replay_split checked5184_5188 checked5188_5192 i hl hh
private theorem checked5192_5196 (i : Nat) (hl : 5192 ≤ i) (hh : i < 5196) :
    checkRoot i = true :=
  checkBlock_sound (start := 5192) (count := 4) (by decide +kernel) i hl hh
private theorem checked5196_5200 (i : Nat) (hl : 5196 ≤ i) (hh : i < 5200) :
    checkRoot i = true :=
  checkBlock_sound (start := 5196) (count := 4) (by decide +kernel) i hl hh
private theorem checked5192_5200 (i : Nat) (hl : 5192 ≤ i) (hh : i < 5200) :
    checkRoot i = true :=
  replay_split checked5192_5196 checked5196_5200 i hl hh
private theorem checked5184_5200 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5200) :
    checkRoot i = true :=
  replay_split checked5184_5192 checked5192_5200 i hl hh
private theorem checked5200_5204 (i : Nat) (hl : 5200 ≤ i) (hh : i < 5204) :
    checkRoot i = true :=
  checkBlock_sound (start := 5200) (count := 4) (by decide +kernel) i hl hh
private theorem checked5204_5208 (i : Nat) (hl : 5204 ≤ i) (hh : i < 5208) :
    checkRoot i = true :=
  checkBlock_sound (start := 5204) (count := 4) (by decide +kernel) i hl hh
private theorem checked5200_5208 (i : Nat) (hl : 5200 ≤ i) (hh : i < 5208) :
    checkRoot i = true :=
  replay_split checked5200_5204 checked5204_5208 i hl hh
private theorem checked5208_5212 (i : Nat) (hl : 5208 ≤ i) (hh : i < 5212) :
    checkRoot i = true :=
  checkBlock_sound (start := 5208) (count := 4) (by decide +kernel) i hl hh
private theorem checked5212_5216 (i : Nat) (hl : 5212 ≤ i) (hh : i < 5216) :
    checkRoot i = true :=
  checkBlock_sound (start := 5212) (count := 4) (by decide +kernel) i hl hh
private theorem checked5208_5216 (i : Nat) (hl : 5208 ≤ i) (hh : i < 5216) :
    checkRoot i = true :=
  replay_split checked5208_5212 checked5212_5216 i hl hh
private theorem checked5200_5216 (i : Nat) (hl : 5200 ≤ i) (hh : i < 5216) :
    checkRoot i = true :=
  replay_split checked5200_5208 checked5208_5216 i hl hh
private theorem checked5184_5216 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5216) :
    checkRoot i = true :=
  replay_split checked5184_5200 checked5200_5216 i hl hh
private theorem checked5216_5220 (i : Nat) (hl : 5216 ≤ i) (hh : i < 5220) :
    checkRoot i = true :=
  checkBlock_sound (start := 5216) (count := 4) (by decide +kernel) i hl hh
private theorem checked5220_5224 (i : Nat) (hl : 5220 ≤ i) (hh : i < 5224) :
    checkRoot i = true :=
  checkBlock_sound (start := 5220) (count := 4) (by decide +kernel) i hl hh
private theorem checked5216_5224 (i : Nat) (hl : 5216 ≤ i) (hh : i < 5224) :
    checkRoot i = true :=
  replay_split checked5216_5220 checked5220_5224 i hl hh
private theorem checked5224_5228 (i : Nat) (hl : 5224 ≤ i) (hh : i < 5228) :
    checkRoot i = true :=
  checkBlock_sound (start := 5224) (count := 4) (by decide +kernel) i hl hh
private theorem checked5228_5232 (i : Nat) (hl : 5228 ≤ i) (hh : i < 5232) :
    checkRoot i = true :=
  checkBlock_sound (start := 5228) (count := 4) (by decide +kernel) i hl hh
private theorem checked5224_5232 (i : Nat) (hl : 5224 ≤ i) (hh : i < 5232) :
    checkRoot i = true :=
  replay_split checked5224_5228 checked5228_5232 i hl hh
private theorem checked5216_5232 (i : Nat) (hl : 5216 ≤ i) (hh : i < 5232) :
    checkRoot i = true :=
  replay_split checked5216_5224 checked5224_5232 i hl hh
private theorem checked5232_5236 (i : Nat) (hl : 5232 ≤ i) (hh : i < 5236) :
    checkRoot i = true :=
  checkBlock_sound (start := 5232) (count := 4) (by decide +kernel) i hl hh
private theorem checked5236_5240 (i : Nat) (hl : 5236 ≤ i) (hh : i < 5240) :
    checkRoot i = true :=
  checkBlock_sound (start := 5236) (count := 4) (by decide +kernel) i hl hh
private theorem checked5232_5240 (i : Nat) (hl : 5232 ≤ i) (hh : i < 5240) :
    checkRoot i = true :=
  replay_split checked5232_5236 checked5236_5240 i hl hh
private theorem checked5240_5244 (i : Nat) (hl : 5240 ≤ i) (hh : i < 5244) :
    checkRoot i = true :=
  checkBlock_sound (start := 5240) (count := 4) (by decide +kernel) i hl hh
private theorem checked5244_5248 (i : Nat) (hl : 5244 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  checkBlock_sound (start := 5244) (count := 4) (by decide +kernel) i hl hh
private theorem checked5240_5248 (i : Nat) (hl : 5240 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5240_5244 checked5244_5248 i hl hh
private theorem checked5232_5248 (i : Nat) (hl : 5232 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5232_5240 checked5240_5248 i hl hh
private theorem checked5216_5248 (i : Nat) (hl : 5216 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5216_5232 checked5232_5248 i hl hh
private theorem checked5184_5248 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5184_5216 checked5216_5248 i hl hh
private theorem checked5120_5248 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5120_5184 checked5184_5248 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5120 ≤ i)
    (hh : i < 5248) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5120_5248 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5120
