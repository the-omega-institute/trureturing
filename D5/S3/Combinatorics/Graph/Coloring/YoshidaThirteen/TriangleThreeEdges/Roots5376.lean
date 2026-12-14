/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots5376
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 5376. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5376

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 22646), (1, leaf 22647), (2, leaf 22525), (3, leaf 22648), (7, leaf 22649)],
  branch [(0, leaf 22650), (1, leaf 22651), (2, leaf 22525), (3, leaf 22652), (7, leaf 22649)],
  branch [(0, leaf 22653), (1, leaf 22654), (3, leaf 22655), (4, leaf 22656)],
  branch [(0, leaf 22657), (1, leaf 22658), (2, leaf 22659), (3, leaf 22655)],
  branch [(0, leaf 22660), (1, leaf 22661), (2, leaf 22662), (3, leaf 22663), (7, leaf 22664), (15, leaf 22665), (31, leaf 22666)],
  branch [(0, leaf 22667), (1, leaf 22668), (2, leaf 22669), (3, leaf 22670), (7, leaf 22671), (15, leaf 22672), (31, leaf 22673)],
  branch [(0, leaf 22674), (1, leaf 22675), (2, leaf 22676), (3, leaf 22677), (7, leaf 22678), (15, leaf 22679), (31, leaf 22673)],
  branch [(0, leaf 22680), (1, leaf 22661), (2, leaf 22681), (3, leaf 22682), (7, leaf 22683), (15, leaf 22684)],
  branch [(0, leaf 22685), (1, leaf 22686), (2, leaf 22669), (3, leaf 22687), (7, leaf 22688), (15, leaf 22689), (31, leaf 22690)],
  branch [(0, leaf 22691), (1, leaf 22692), (2, leaf 22681), (3, leaf 22693), (7, leaf 22694), (15, leaf 22695), (31, leaf 22690)],
  branch [(0, leaf 22696), (1, leaf 22697), (2, leaf 22681), (3, leaf 22682), (7, leaf 22698)],
  branch [(0, leaf 22699), (1, leaf 22700), (2, leaf 22701), (3, leaf 22702)],
  branch [(0, leaf 22703), (1, leaf 22697), (2, leaf 22676), (3, leaf 22704), (7, leaf 22705), (15, leaf 22706), (31, leaf 22707)],
  branch [(0, leaf 22708), (1, leaf 22692), (2, leaf 22681), (3, leaf 22693), (7, leaf 22694), (15, leaf 22695), (31, leaf 22690)],
  branch [(0, leaf 22696), (1, leaf 22709), (2, leaf 22681), (3, leaf 22710), (7, leaf 22711), (15, leaf 22712), (31, leaf 22713)],
  branch [(0, leaf 22696), (1, leaf 22697), (2, leaf 22681), (3, leaf 22682), (7, leaf 22698)],
  branch [(0, leaf 22714), (1, leaf 22715), (2, leaf 22716), (3, leaf 22717), (7, leaf 22718), (15, leaf 22719), (31, leaf 22720)],
  branch [(0, leaf 22699), (1, leaf 22700), (2, leaf 22701), (3, leaf 22702)],
  branch [(0, leaf 22721), (1, leaf 22722), (2, leaf 22723), (3, leaf 22724), (7, leaf 22725), (15, leaf 22726), (31, leaf 22673)],
  branch [(0, leaf 22727), (1, leaf 22728), (2, leaf 22662), (3, leaf 22729), (7, leaf 22730), (15, leaf 22731), (31, leaf 22690)],
  branch [(0, leaf 22732), (1, leaf 22668), (2, leaf 22669), (3, leaf 22670), (7, leaf 22671), (15, leaf 22672), (31, leaf 22673)],
  branch [(0, leaf 22733), (1, leaf 22675), (2, leaf 22676), (3, leaf 22677), (7, leaf 22678), (15, leaf 22679), (31, leaf 22673)],
  branch [(0, leaf 22734), (1, leaf 22692), (2, leaf 22681), (3, leaf 22702)],
  branch [(0, leaf 22735), (1, leaf 22715), (2, leaf 22736), (3, leaf 22717), (7, leaf 22718), (15, leaf 22719), (31, leaf 22737)],
  branch [(0, leaf 22685), (1, leaf 22686), (2, leaf 22669), (3, leaf 22687), (7, leaf 22688), (15, leaf 22689), (31, leaf 22690)],
  branch [(0, leaf 22738), (1, leaf 22739), (2, leaf 22676), (3, leaf 22740), (7, leaf 22741), (15, leaf 22742), (31, leaf 22713)],
  branch [(0, leaf 22691), (1, leaf 22692), (2, leaf 22681), (3, leaf 22693), (7, leaf 22694), (15, leaf 22695), (31, leaf 22690)],
  branch [(0, leaf 22703), (1, leaf 22675), (2, leaf 22676), (3, leaf 22677), (7, leaf 22678), (15, leaf 22679), (31, leaf 22673)],
  branch [(0, leaf 22708), (1, leaf 22692), (2, leaf 22681), (3, leaf 22702)],
  branch [(0, leaf 22743), (1, leaf 22715), (2, leaf 22744), (3, leaf 22717), (7, leaf 22718), (15, leaf 22719), (31, leaf 22737)],
  branch [(0, leaf 22696), (1, leaf 22709), (2, leaf 22681), (3, leaf 22745)],
  branch [(0, leaf 22746), (1, leaf 22747), (3, leaf 22748), (7, leaf 22749), (15, leaf 22750), (31, leaf 22673), (128, leaf 22751)],
  branch [(0, leaf 22752), (1, leaf 22728), (3, leaf 22729), (7, leaf 22730), (15, leaf 22731), (31, leaf 22690), (128, leaf 22753)],
  branch [(0, leaf 22754), (1, leaf 22668), (3, leaf 22670), (7, leaf 22671), (15, leaf 22672), (31, leaf 22673), (128, leaf 22755)],
  branch [(0, leaf 22756), (1, leaf 22675), (3, leaf 22677), (7, leaf 22678), (15, leaf 22679), (31, leaf 22673), (128, leaf 22757)],
  branch [(0, leaf 22758), (1, leaf 22692), (3, leaf 22702), (128, leaf 22759)],
  branch [(0, leaf 22760), (128, branch [(0, leaf 16860), (1, leaf 16861), (3, leaf 16862)]), (129, leaf 22761), (130, branch [(0, leaf 16863), (1, leaf 16861), (3, leaf 16864)]), (132, leaf 22762), (136, leaf 22763), (144, leaf 22764), (160, leaf 22765), (192, leaf 22766)],
  branch [(0, leaf 22767), (1, leaf 22768), (2, leaf 22769), (3, leaf 22770), (7, leaf 22771)],
  branch [(0, leaf 22772), (1, leaf 22773), (2, leaf 22774), (3, leaf 22775)],
  branch [(0, leaf 22776), (1, leaf 22777), (2, leaf 22778), (3, leaf 22779), (7, leaf 22780)],
  branch [(0, leaf 22781), (1, leaf 22768), (2, leaf 22782), (3, leaf 22775)],
  branch [(0, leaf 22783), (1, leaf 22784), (2, leaf 22778), (3, leaf 22785), (7, leaf 22786)],
  branch [(0, leaf 22787), (1, leaf 22788), (2, leaf 22789), (3, leaf 22790), (7, leaf 22791)],
  branch [(0, leaf 22792), (1, leaf 22777), (2, leaf 22778), (3, leaf 22779), (7, leaf 22780)],
  branch [(0, leaf 22793), (1, leaf 22788), (2, leaf 22794), (3, leaf 22790), (7, leaf 22795)],
  branch [(0, leaf 22796), (1, leaf 22797), (2, leaf 22774), (3, leaf 22798), (7, leaf 22799), (15, leaf 22800)],
  branch [(0, leaf 22792), (1, leaf 22777), (2, leaf 22778), (3, leaf 22779), (7, leaf 22780)],
  branch [(0, leaf 22801), (1, leaf 22797), (2, leaf 22802), (3, leaf 22803), (7, leaf 22804), (15, leaf 22805)],
  branch [(0, leaf 22767), (1, leaf 22768), (2, leaf 22769), (3, leaf 22770), (7, leaf 22771)],
  branch [(0, leaf 22792), (1, leaf 22797), (2, leaf 22778), (3, leaf 22798), (7, leaf 22806), (15, leaf 22807)],
  branch [(0, leaf 22801), (1, leaf 22808), (2, leaf 22802), (3, leaf 22809), (7, leaf 22810)],
  branch [(0, leaf 22811), (1, leaf 22788), (2, leaf 22812), (3, leaf 22790), (7, leaf 22791)],
  branch [(0, leaf 22767), (1, leaf 22813), (2, leaf 22769), (3, leaf 22814), (7, leaf 22815)],
  branch [(0, leaf 22793), (1, leaf 22788), (2, leaf 22794), (3, leaf 22790), (7, leaf 22795)],
  branch [(0, leaf 22816), (1, leaf 22797), (2, leaf 22802), (3, leaf 22803), (7, leaf 22804), (15, leaf 22817)],
  branch [(0, leaf 22767), (1, leaf 22768), (2, leaf 22769), (3, leaf 22770), (7, leaf 22818)],
  branch [(0, leaf 22793), (1, leaf 22788), (2, leaf 22794), (3, leaf 22790), (7, leaf 22819)],
  branch [(0, leaf 22793), (1, leaf 22813), (2, leaf 22820), (3, leaf 22814), (7, leaf 22821)],
  branch [(0, leaf 22822), (1, leaf 22823), (2, leaf 22824), (3, leaf 22775)],
  branch [(0, leaf 22825), (1, leaf 22826), (2, leaf 22827), (3, leaf 22828), (7, leaf 22810)],
  branch [(0, leaf 22829), (1, leaf 22773), (2, leaf 22774), (3, leaf 22775)],
  branch [(0, leaf 22830), (1, leaf 22777), (2, leaf 22778), (3, leaf 22779), (7, leaf 22780)],
  branch [(0, leaf 22831), (1, leaf 22808), (2, leaf 22802), (3, leaf 22809), (7, leaf 22810)],
  branch [(0, leaf 22832), (1, leaf 22768), (2, leaf 22833), (3, leaf 22775)],
  branch [(0, leaf 22772), (1, leaf 22773), (2, leaf 22774), (3, leaf 22775)],
  branch [(0, leaf 22781), (1, leaf 22768), (2, leaf 22782), (3, leaf 22775)],
  branch [(0, leaf 22796), (1, leaf 22834), (2, leaf 22774), (3, leaf 22835), (7, leaf 22810)],
  branch [(0, leaf 22787), (1, leaf 22788), (2, leaf 22789), (3, leaf 22790), (7, leaf 22791)],
  branch [(0, leaf 22792), (1, leaf 22777), (2, leaf 22778), (3, leaf 22779), (7, leaf 22780)],
  branch [(0, leaf 22801), (1, leaf 22808), (2, leaf 22802), (3, leaf 22809), (7, leaf 22810)],
  branch [(0, leaf 22811), (1, leaf 22768), (2, leaf 22812), (3, leaf 22775)],
  branch [(0, leaf 22767), (1, leaf 22768), (2, leaf 22769), (3, leaf 22770), (7, leaf 22771)],
  branch [(0, leaf 22793), (1, leaf 22788), (2, leaf 22794), (3, leaf 22790), (7, leaf 22795)],
  branch [(0, leaf 22836), (1, leaf 22837), (3, leaf 22775), (128, leaf 22838)],
  branch [(0, leaf 22839), (1, leaf 22773), (3, leaf 22775), (128, leaf 22840)],
  branch [(0, leaf 22841), (2, leaf 22842), (3, leaf 22775), (128, leaf 22843)],
  branch [(0, leaf 22844), (1, leaf 22845), (2, leaf 22662), (3, leaf 22846), (7, leaf 22664), (15, leaf 22847)],
  branch [(0, leaf 22848), (1, leaf 22849), (2, leaf 22850), (3, leaf 22851), (7, leaf 22852)],
  branch [(0, leaf 22853), (1, leaf 22854), (2, leaf 22855), (3, leaf 22856), (7, leaf 22857), (15, leaf 22847)],
  branch [(0, leaf 22858), (1, leaf 21327), (2, leaf 22662), (3, leaf 22859)],
  branch [(0, leaf 22860), (1, leaf 22861), (2, leaf 22850), (3, leaf 22862)],
  branch [(0, leaf 22844), (1, leaf 22863), (2, leaf 22662), (3, leaf 22864), (7, leaf 22865)],
  branch [(0, leaf 22848), (1, leaf 22849), (2, leaf 22850), (3, leaf 22866)],
  branch [(0, leaf 22867), (1, leaf 22868), (2, leaf 22681), (3, leaf 22869)],
  branch [(0, leaf 22853), (1, leaf 22870), (2, leaf 22855), (3, leaf 22869)],
  branch [(0, leaf 22871), (1, leaf 22849), (2, leaf 22681), (3, leaf 22872)],
  branch [(0, leaf 22734), (1, leaf 22870), (2, leaf 22701), (3, leaf 22869)],
  branch [(0, leaf 22873), (1, leaf 22849), (2, leaf 22850), (3, leaf 22846), (7, leaf 22874)],
  branch [(0, leaf 22875), (1, leaf 22868), (2, leaf 22681), (3, leaf 22876), (7, leaf 22865)],
  branch [(0, leaf 22871), (1, leaf 22877), (2, leaf 22681), (3, leaf 22878)],
  branch [(0, leaf 22879), (1, leaf 22880), (2, leaf 22881), (3, leaf 22878)],
  branch [(0, leaf 22882), (1, leaf 22883), (2, leaf 22884), (3, leaf 22885)],
  branch [(0, leaf 22886), (1, leaf 22887), (2, leaf 22662), (3, leaf 22869)],
  branch [(0, leaf 22888), (1, leaf 22861), (2, leaf 22850), (3, leaf 22862)],
  branch [(0, leaf 22734), (1, leaf 22868), (2, leaf 22681), (3, leaf 22869)],
  branch [(0, leaf 22844), (1, leaf 22863), (2, leaf 22662), (3, leaf 22864), (7, leaf 22865)],
  branch [(0, leaf 22848), (1, leaf 22889), (2, leaf 22850), (3, leaf 22878)],
  branch [(0, leaf 22867), (1, leaf 22868), (2, leaf 22681), (3, leaf 22869)],
  branch [(0, leaf 22853), (1, leaf 22870), (2, leaf 22855), (3, leaf 22869)],
  branch [(0, leaf 22890), (1, leaf 22747), (3, leaf 22885), (128, leaf 22891)],
  branch [(0, leaf 22892), (1, leaf 22887), (3, leaf 22869), (128, leaf 22893)],
  branch [(0, leaf 22894), (1, leaf 22861), (3, leaf 22862), (128, leaf 22895)],
  branch [(0, leaf 22896), (128, branch [(0, leaf 16865), (1, leaf 16866)]), (129, leaf 22897), (130, leaf 22898), (132, leaf 22899), (136, leaf 22900), (144, leaf 22901), (160, leaf 22902), (192, leaf 22903)],
  branch [(0, leaf 22904), (1, leaf 22905), (2, leaf 22013), (3, leaf 22906), (7, leaf 22907), (15, leaf 22908), (31, leaf 22909)],
  branch [(0, leaf 22904), (1, leaf 22910), (2, leaf 22013), (3, leaf 22911), (7, leaf 22912), (15, leaf 22913), (31, leaf 22914)],
  branch [(0, leaf 22915), (1, leaf 22916), (2, leaf 22917), (3, leaf 22918), (7, leaf 22919), (15, leaf 22920), (31, leaf 22921)],
  branch [(0, leaf 22922), (1, leaf 22923), (2, leaf 22924), (3, leaf 22925), (7, leaf 22926), (15, leaf 22927), (31, leaf 22909)],
  branch [(0, leaf 22928), (1, leaf 22007), (2, leaf 22929), (3, leaf 22930), (7, leaf 22931), (15, leaf 22932), (31, leaf 22914)],
  branch [(0, leaf 22904), (1, leaf 22905), (2, leaf 22013), (3, leaf 22906), (7, leaf 22907), (15, leaf 22908), (31, leaf 22909)],
  branch [(0, leaf 22915), (1, leaf 22933), (2, leaf 22917), (3, leaf 22934), (7, leaf 22935), (15, leaf 22936), (31, leaf 22909)],
  branch [(0, leaf 22937), (1, leaf 22023), (2, leaf 22938), (3, leaf 22939)],
  branch [(0, leaf 22940), (1, leaf 22941), (2, leaf 22942), (3, leaf 22943), (7, leaf 22944), (15, leaf 22945), (31, leaf 22946)],
  branch [(0, leaf 22947), (1, leaf 22905), (3, leaf 22906), (7, leaf 22907), (15, leaf 22908), (31, leaf 22909), (64, leaf 22036)],
  branch [(0, leaf 22948), (1, leaf 22949), (3, leaf 22950), (7, leaf 22951), (15, leaf 22952), (31, leaf 22909), (128, leaf 22953)],
  branch [(0, leaf 22954), (2, leaf 22955), (3, leaf 22943), (7, leaf 22944), (15, leaf 22945), (31, leaf 22946), (128, leaf 22956)],
  branch [(0, leaf 22957), (1, leaf 22958), (2, leaf 22959), (3, leaf 22960), (7, leaf 22961), (15, leaf 22962), (31, leaf 22963)],
  branch [(0, leaf 22964), (1, leaf 22965), (2, leaf 22959), (3, leaf 22966), (7, leaf 22967)],
  branch [(0, leaf 22968), (1, leaf 22108), (2, leaf 22959), (3, leaf 22969), (7, leaf 22970), (15, leaf 22971), (31, leaf 22972)],
  branch [(0, leaf 22793), (1, leaf 22973), (2, leaf 22794), (3, leaf 22974)],
  branch [(0, leaf 22975), (1, leaf 22976), (2, leaf 22977), (3, leaf 22974)],
  branch [(0, leaf 22928), (1, leaf 22958), (2, leaf 22959), (3, leaf 22960), (7, leaf 22961), (15, leaf 22962), (31, leaf 22963)],
  branch [(0, leaf 22978), (1, leaf 22108), (2, leaf 22977), (3, leaf 22969), (7, leaf 22979)],
  branch [(0, leaf 22831), (1, leaf 22980), (2, leaf 22802), (3, leaf 22974)],
  branch [(0, leaf 22981), (1, leaf 22982), (3, leaf 22974), (128, leaf 22983)],
  branch [(0, leaf 22822), (1, leaf 22984), (2, leaf 22985), (3, leaf 22775)],
  branch [(0, leaf 22986), (1, leaf 22987), (2, leaf 22988), (3, leaf 22989)],
  branch [(0, leaf 22767), (1, leaf 22984), (2, leaf 22881), (3, leaf 22990)],
  branch [(0, leaf 22937), (1, leaf 22987), (2, leaf 22991), (3, leaf 22989)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 5376) (leaf 0))

private theorem checked5376_5380 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5380) :
    checkRoot i = true :=
  checkBlock_sound (start := 5376) (count := 4) (by decide +kernel) i hl hh
private theorem checked5380_5384 (i : Nat) (hl : 5380 ≤ i) (hh : i < 5384) :
    checkRoot i = true :=
  checkBlock_sound (start := 5380) (count := 4) (by decide +kernel) i hl hh
private theorem checked5376_5384 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5384) :
    checkRoot i = true :=
  replay_split checked5376_5380 checked5380_5384 i hl hh
private theorem checked5384_5388 (i : Nat) (hl : 5384 ≤ i) (hh : i < 5388) :
    checkRoot i = true :=
  checkBlock_sound (start := 5384) (count := 4) (by decide +kernel) i hl hh
private theorem checked5388_5392 (i : Nat) (hl : 5388 ≤ i) (hh : i < 5392) :
    checkRoot i = true :=
  checkBlock_sound (start := 5388) (count := 4) (by decide +kernel) i hl hh
private theorem checked5384_5392 (i : Nat) (hl : 5384 ≤ i) (hh : i < 5392) :
    checkRoot i = true :=
  replay_split checked5384_5388 checked5388_5392 i hl hh
private theorem checked5376_5392 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5392) :
    checkRoot i = true :=
  replay_split checked5376_5384 checked5384_5392 i hl hh
private theorem checked5392_5396 (i : Nat) (hl : 5392 ≤ i) (hh : i < 5396) :
    checkRoot i = true :=
  checkBlock_sound (start := 5392) (count := 4) (by decide +kernel) i hl hh
private theorem checked5396_5400 (i : Nat) (hl : 5396 ≤ i) (hh : i < 5400) :
    checkRoot i = true :=
  checkBlock_sound (start := 5396) (count := 4) (by decide +kernel) i hl hh
private theorem checked5392_5400 (i : Nat) (hl : 5392 ≤ i) (hh : i < 5400) :
    checkRoot i = true :=
  replay_split checked5392_5396 checked5396_5400 i hl hh
private theorem checked5400_5404 (i : Nat) (hl : 5400 ≤ i) (hh : i < 5404) :
    checkRoot i = true :=
  checkBlock_sound (start := 5400) (count := 4) (by decide +kernel) i hl hh
private theorem checked5404_5408 (i : Nat) (hl : 5404 ≤ i) (hh : i < 5408) :
    checkRoot i = true :=
  checkBlock_sound (start := 5404) (count := 4) (by decide +kernel) i hl hh
private theorem checked5400_5408 (i : Nat) (hl : 5400 ≤ i) (hh : i < 5408) :
    checkRoot i = true :=
  replay_split checked5400_5404 checked5404_5408 i hl hh
private theorem checked5392_5408 (i : Nat) (hl : 5392 ≤ i) (hh : i < 5408) :
    checkRoot i = true :=
  replay_split checked5392_5400 checked5400_5408 i hl hh
private theorem checked5376_5408 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5408) :
    checkRoot i = true :=
  replay_split checked5376_5392 checked5392_5408 i hl hh
private theorem checked5408_5412 (i : Nat) (hl : 5408 ≤ i) (hh : i < 5412) :
    checkRoot i = true :=
  checkBlock_sound (start := 5408) (count := 4) (by decide +kernel) i hl hh
private theorem checked5412_5416 (i : Nat) (hl : 5412 ≤ i) (hh : i < 5416) :
    checkRoot i = true :=
  checkBlock_sound (start := 5412) (count := 4) (by decide +kernel) i hl hh
private theorem checked5408_5416 (i : Nat) (hl : 5408 ≤ i) (hh : i < 5416) :
    checkRoot i = true :=
  replay_split checked5408_5412 checked5412_5416 i hl hh
private theorem checked5416_5420 (i : Nat) (hl : 5416 ≤ i) (hh : i < 5420) :
    checkRoot i = true :=
  checkBlock_sound (start := 5416) (count := 4) (by decide +kernel) i hl hh
private theorem checked5420_5424 (i : Nat) (hl : 5420 ≤ i) (hh : i < 5424) :
    checkRoot i = true :=
  checkBlock_sound (start := 5420) (count := 4) (by decide +kernel) i hl hh
private theorem checked5416_5424 (i : Nat) (hl : 5416 ≤ i) (hh : i < 5424) :
    checkRoot i = true :=
  replay_split checked5416_5420 checked5420_5424 i hl hh
private theorem checked5408_5424 (i : Nat) (hl : 5408 ≤ i) (hh : i < 5424) :
    checkRoot i = true :=
  replay_split checked5408_5416 checked5416_5424 i hl hh
private theorem checked5424_5428 (i : Nat) (hl : 5424 ≤ i) (hh : i < 5428) :
    checkRoot i = true :=
  checkBlock_sound (start := 5424) (count := 4) (by decide +kernel) i hl hh
private theorem checked5428_5432 (i : Nat) (hl : 5428 ≤ i) (hh : i < 5432) :
    checkRoot i = true :=
  checkBlock_sound (start := 5428) (count := 4) (by decide +kernel) i hl hh
private theorem checked5424_5432 (i : Nat) (hl : 5424 ≤ i) (hh : i < 5432) :
    checkRoot i = true :=
  replay_split checked5424_5428 checked5428_5432 i hl hh
private theorem checked5432_5436 (i : Nat) (hl : 5432 ≤ i) (hh : i < 5436) :
    checkRoot i = true :=
  checkBlock_sound (start := 5432) (count := 4) (by decide +kernel) i hl hh
private theorem checked5436_5440 (i : Nat) (hl : 5436 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  checkBlock_sound (start := 5436) (count := 4) (by decide +kernel) i hl hh
private theorem checked5432_5440 (i : Nat) (hl : 5432 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  replay_split checked5432_5436 checked5436_5440 i hl hh
private theorem checked5424_5440 (i : Nat) (hl : 5424 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  replay_split checked5424_5432 checked5432_5440 i hl hh
private theorem checked5408_5440 (i : Nat) (hl : 5408 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  replay_split checked5408_5424 checked5424_5440 i hl hh
private theorem checked5376_5440 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5440) :
    checkRoot i = true :=
  replay_split checked5376_5408 checked5408_5440 i hl hh
private theorem checked5440_5444 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5444) :
    checkRoot i = true :=
  checkBlock_sound (start := 5440) (count := 4) (by decide +kernel) i hl hh
private theorem checked5444_5448 (i : Nat) (hl : 5444 ≤ i) (hh : i < 5448) :
    checkRoot i = true :=
  checkBlock_sound (start := 5444) (count := 4) (by decide +kernel) i hl hh
private theorem checked5440_5448 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5448) :
    checkRoot i = true :=
  replay_split checked5440_5444 checked5444_5448 i hl hh
private theorem checked5448_5452 (i : Nat) (hl : 5448 ≤ i) (hh : i < 5452) :
    checkRoot i = true :=
  checkBlock_sound (start := 5448) (count := 4) (by decide +kernel) i hl hh
private theorem checked5452_5456 (i : Nat) (hl : 5452 ≤ i) (hh : i < 5456) :
    checkRoot i = true :=
  checkBlock_sound (start := 5452) (count := 4) (by decide +kernel) i hl hh
private theorem checked5448_5456 (i : Nat) (hl : 5448 ≤ i) (hh : i < 5456) :
    checkRoot i = true :=
  replay_split checked5448_5452 checked5452_5456 i hl hh
private theorem checked5440_5456 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5456) :
    checkRoot i = true :=
  replay_split checked5440_5448 checked5448_5456 i hl hh
private theorem checked5456_5460 (i : Nat) (hl : 5456 ≤ i) (hh : i < 5460) :
    checkRoot i = true :=
  checkBlock_sound (start := 5456) (count := 4) (by decide +kernel) i hl hh
private theorem checked5460_5464 (i : Nat) (hl : 5460 ≤ i) (hh : i < 5464) :
    checkRoot i = true :=
  checkBlock_sound (start := 5460) (count := 4) (by decide +kernel) i hl hh
private theorem checked5456_5464 (i : Nat) (hl : 5456 ≤ i) (hh : i < 5464) :
    checkRoot i = true :=
  replay_split checked5456_5460 checked5460_5464 i hl hh
private theorem checked5464_5468 (i : Nat) (hl : 5464 ≤ i) (hh : i < 5468) :
    checkRoot i = true :=
  checkBlock_sound (start := 5464) (count := 4) (by decide +kernel) i hl hh
private theorem checked5468_5472 (i : Nat) (hl : 5468 ≤ i) (hh : i < 5472) :
    checkRoot i = true :=
  checkBlock_sound (start := 5468) (count := 4) (by decide +kernel) i hl hh
private theorem checked5464_5472 (i : Nat) (hl : 5464 ≤ i) (hh : i < 5472) :
    checkRoot i = true :=
  replay_split checked5464_5468 checked5468_5472 i hl hh
private theorem checked5456_5472 (i : Nat) (hl : 5456 ≤ i) (hh : i < 5472) :
    checkRoot i = true :=
  replay_split checked5456_5464 checked5464_5472 i hl hh
private theorem checked5440_5472 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5472) :
    checkRoot i = true :=
  replay_split checked5440_5456 checked5456_5472 i hl hh
private theorem checked5472_5476 (i : Nat) (hl : 5472 ≤ i) (hh : i < 5476) :
    checkRoot i = true :=
  checkBlock_sound (start := 5472) (count := 4) (by decide +kernel) i hl hh
private theorem checked5476_5480 (i : Nat) (hl : 5476 ≤ i) (hh : i < 5480) :
    checkRoot i = true :=
  checkBlock_sound (start := 5476) (count := 4) (by decide +kernel) i hl hh
private theorem checked5472_5480 (i : Nat) (hl : 5472 ≤ i) (hh : i < 5480) :
    checkRoot i = true :=
  replay_split checked5472_5476 checked5476_5480 i hl hh
private theorem checked5480_5484 (i : Nat) (hl : 5480 ≤ i) (hh : i < 5484) :
    checkRoot i = true :=
  checkBlock_sound (start := 5480) (count := 4) (by decide +kernel) i hl hh
private theorem checked5484_5488 (i : Nat) (hl : 5484 ≤ i) (hh : i < 5488) :
    checkRoot i = true :=
  checkBlock_sound (start := 5484) (count := 4) (by decide +kernel) i hl hh
private theorem checked5480_5488 (i : Nat) (hl : 5480 ≤ i) (hh : i < 5488) :
    checkRoot i = true :=
  replay_split checked5480_5484 checked5484_5488 i hl hh
private theorem checked5472_5488 (i : Nat) (hl : 5472 ≤ i) (hh : i < 5488) :
    checkRoot i = true :=
  replay_split checked5472_5480 checked5480_5488 i hl hh
private theorem checked5488_5492 (i : Nat) (hl : 5488 ≤ i) (hh : i < 5492) :
    checkRoot i = true :=
  checkBlock_sound (start := 5488) (count := 4) (by decide +kernel) i hl hh
private theorem checked5492_5496 (i : Nat) (hl : 5492 ≤ i) (hh : i < 5496) :
    checkRoot i = true :=
  checkBlock_sound (start := 5492) (count := 4) (by decide +kernel) i hl hh
private theorem checked5488_5496 (i : Nat) (hl : 5488 ≤ i) (hh : i < 5496) :
    checkRoot i = true :=
  replay_split checked5488_5492 checked5492_5496 i hl hh
private theorem checked5496_5500 (i : Nat) (hl : 5496 ≤ i) (hh : i < 5500) :
    checkRoot i = true :=
  checkBlock_sound (start := 5496) (count := 4) (by decide +kernel) i hl hh
private theorem checked5500_5504 (i : Nat) (hl : 5500 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  checkBlock_sound (start := 5500) (count := 4) (by decide +kernel) i hl hh
private theorem checked5496_5504 (i : Nat) (hl : 5496 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5496_5500 checked5500_5504 i hl hh
private theorem checked5488_5504 (i : Nat) (hl : 5488 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5488_5496 checked5496_5504 i hl hh
private theorem checked5472_5504 (i : Nat) (hl : 5472 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5472_5488 checked5488_5504 i hl hh
private theorem checked5440_5504 (i : Nat) (hl : 5440 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5440_5472 checked5472_5504 i hl hh
private theorem checked5376_5504 (i : Nat) (hl : 5376 ≤ i) (hh : i < 5504) :
    checkRoot i = true :=
  replay_split checked5376_5440 checked5440_5504 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5376 ≤ i)
    (hh : i < 5504) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5376_5504 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5376
