/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.order35_minimum; premises=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight.scores1_valid,D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight.scores2_valid,D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight.scores3_valid,D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight.scores4_valid,D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight.scores5_valid,D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight.scores6_valid,D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight.scores7_valid,D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight.scores8_valid
   digest: Checked padded score profiles for representative orders one through eight. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoreChecker

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum

open SubcubicCatalog

open private checkScores checkScores_append
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoreChecker

-- Each row records an edge mask and four byte-sized profile counts.
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000
set_option linter.style.longLine false

private def scores1Batch0 : List (ℕ × ℕ) := [
  (0, 0)]
private theorem scores1Batch0_checked :
    checkScores 1 scores1Batch0 = true := by decide +kernel

private def scores1 : List (ℕ × ℕ) :=
  scores1Batch0

private theorem scores1_valid : checkScores 1 scores1 = true := by
  unfold scores1
  exact scores1Batch0_checked

private def scores2Batch0 : List (ℕ × ℕ) := [
  (1, 0)]
private theorem scores2Batch0_checked :
    checkScores 2 scores2Batch0 = true := by decide +kernel

private def scores2 : List (ℕ × ℕ) :=
  scores2Batch0

private theorem scores2_valid : checkScores 2 scores2 = true := by
  unfold scores2
  exact scores2Batch0_checked

private def scores3Batch0 : List (ℕ × ℕ) := [
  (6, 0), (7, 0)]
private theorem scores3Batch0_checked :
    checkScores 3 scores3Batch0 = true := by decide +kernel

private def scores3 : List (ℕ × ℕ) :=
  scores3Batch0

private theorem scores3_valid : checkScores 3 scores3 = true := by
  unfold scores3
  exact scores3Batch0_checked

private def scores4Batch0 : List (ℕ × ℕ) := [
  (56, 0), (26, 514), (58, 516),
  (30, 0), (62, 4), (63, 0)]
private theorem scores4Batch0_checked :
    checkScores 4 scores4Batch0 = true := by decide +kernel

private def scores4 : List (ℕ × ℕ) :=
  scores4Batch0

private theorem scores4_valid : checkScores 4 scores4 = true := by
  unfold scores4
  exact scores4Batch0_checked

private def scores5Batch0 : List (ℕ × ℕ) := [
  (456, 1027), (472, 1283), (856, 1799),
  (504, 0), (210, 1283), (466, 1541),
  (410, 1285), (474, 33687815), (490, 1287),
  (478, 1030)]
private theorem scores5Batch0_checked :
    checkScores 5 scores5Batch0 = true := by decide +kernel

private def scores5 : List (ℕ × ℕ) :=
  scores5Batch0

private theorem scores5_valid : checkScores 5 scores5 = true := by
  unfold scores5
  exact scores5Batch0_checked

private def scores6Batch0 : List (ℕ × ℕ) := [
  (13504, 2052), (28864, 2052), (11712, 2565),
  (7304, 2821), (7368, 67244038), (14536, 2823),
  (21704, 3849), (3464, 2564), (7560, 2564),
  (11656, 3078), (19848, 3592), (25992, 2566),
  (14792, 2567), (7384, 2564), (6488, 3590),
  (7512, 67244550)]
private theorem scores6Batch0_checked :
    checkScores 6 scores6Batch0 = true := by decide +kernel

private def scores6Batch1 : List (ℕ × ℕ) := [
  (13656, 67244297), (14680, 3594), (25944, 3081),
  (26968, 84087049), (7640, 3076), (11736, 2568),
  (7672, 0), (7506, 3080), (11602, 3080),
  (11730, 100930060), (7578, 100930058), (11674, 3083),
  (14810, 101061132)]
private theorem scores6Batch1_checked :
    checkScores 6 scores6Batch1 = true := by decide +kernel

private def scores6 : List (ℕ × ℕ) :=
  scores6Batch0 ++
  scores6Batch1

private theorem scores6_valid : checkScores 6 scores6 = true := by
  unfold scores6
  apply checkScores_append scores6Batch0_checked
  exact scores6Batch1_checked

private def scores7Batch0 : List (ℕ × ℕ) := [
  (826368, 3077), (461888, 3845), (366656, 4614),
  (1349696, 4358), (859200, 5129), (243776, 4614),
  (636992, 4615), (464064, 5896), (922816, 5385),
  (1840320, 134421000), (241856, 4101), (700608, 6153),
  (929984, 3845), (1618112, 5385), (367808, 5639),
  (472256, 5896)]
private theorem scores7Batch0_checked :
    checkScores 7 scores7Batch0 = true := by decide +kernel

private def scores7Batch1 : List (ℕ × ℕ) := [
  (734400, 6412), (931008, 4873), (233608, 4614),
  (201864, 4357), (234632, 100800519), (365704, 5897),
  (464008, 5128), (627848, 5384), (726152, 5383),
  (1152136, 6154), (924808, 5643), (240776, 168041739),
  (734344, 6153), (399560, 5383), (235720, 134421512),
  (366792, 134421514)]
private theorem scores7Batch1_checked :
    checkScores 7 scores7Batch1 = true := by decide +kernel

private def scores7Batch2 : List (ℕ × ℕ) := [
  (432328, 6923), (465096, 100800777), (628936, 5642),
  (694472, 6412), (727240, 100801034), (1153224, 134421515),
  (1218760, 6412), (239816, 134421002), (243912, 168041483),
  (702664, 6159), (235912, 4101), (366984, 4871),
  (236936, 5126), (466312, 5641), (630152, 201661964),
  (728456, 5129)]
private theorem scores7Batch2_checked :
    checkScores 7 scores7Batch2 = true := by decide +kernel

private def scores7Batch3 : List (ℕ × ℕ) := [
  (826760, 5900), (241032, 168042251), (634248, 168042254),
  (699784, 7183), (830856, 5901), (367176, 5641),
  (1153608, 6411), (1350216, 4873), (244168, 5129),
  (235864, 168042505), (366936, 6412), (432472, 134421773),
  (244056, 235282445), (637272, 168042001), (239954, 5899),
  (470354, 6416)]
private theorem scores7Batch3_checked :
    checkScores 7 scores7Batch3 = true := by decide +kernel

private def scores7 : List (ℕ × ℕ) :=
  scores7Batch0 ++
  scores7Batch1 ++
  scores7Batch2 ++
  scores7Batch3

private theorem scores7_valid : checkScores 7 scores7 = true := by
  unfold scores7
  apply checkScores_append scores7Batch0_checked
  apply checkScores_append scores7Batch1_checked
  apply checkScores_append scores7Batch2_checked
  exact scores7Batch3_checked

private def scores8Batch0 : List (ℕ × ℕ) := [
  (117670912, 5638), (40305664, 6407), (54692864, 6150),
  (44436480, 6919), (109448192, 6663), (235277312, 6151),
  (117672960, 6663), (46566400, 8970), (105286656, 8714),
  (109480960, 8459), (15600640, 5638), (28183552, 6919),
  (30186496, 8714), (23234624, 7688), (29526080, 7175),
  (15075392, 6919)]
private theorem scores8Batch0_checked :
    checkScores 8 scores8Batch0 = true := by decide +kernel

private def scores8Batch1 : List (ℕ × ℕ) := [
  (140904512, 6407), (23300160, 235153418), (117672000, 9226),
  (29788224, 7175), (46565440, 8202), (80119872, 8457),
  (105285696, 7688), (23268416, 184755465), (27462720, 9226),
  (58920000, 8457), (153291840, 8715), (15076416, 134357512),
  (27659328, 6919), (29756480, 6406), (46533696, 7945),
  (77990976, 9483)]
private theorem scores8Batch1_checked :
    checkScores 8 scores8Batch1 = true := by decide +kernel

private def scores8Batch2 : List (ℕ × ℕ) := [
  (140905536, 134357000), (145099840, 9483), (147196992, 9482),
  (170265664, 8202), (172362816, 7433), (203820096, 8459),
  (15141952, 235153930), (59182144, 8201), (78056512, 10254),
  (109513792, 134358283), (10819648, 6662), (15013952, 134357512),
  (27596864, 8713), (40179776, 7945), (44374080, 8200),
  (73734208, 8971)]
private theorem scores8Batch2_checked :
    checkScores 8 scores8Batch2 = true := by decide +kernel

private def scores8Batch3 : List (ℕ × ℕ) := [
  (77928512, 8970), (86317120, 8202), (103094336, 8201),
  (203757632, 184755209), (86218816, 8203), (117676096, 9226),
  (15046720, 235153930), (59086912, 9484), (73766976, 235154189),
  (77961280, 10254), (86349888, 184755980), (92641344, 10253),
  (103127104, 9998), (109418560, 10765), (117807168, 9229),
  (15145024, 8200)]
private theorem scores8Batch3_checked :
    checkScores 8 scores8Batch3 = true := by decide +kernel

private def scores8Batch4 : List (ℕ × ℕ) := [
  (52893760, 7688), (86448192, 7690), (103225408, 8201),
  (92903488, 10764), (74225728, 11278), (86808640, 184755979),
  (103585856, 8203), (153306176, 7689), (40322112, 8202),
  (14923840, 8200), (15076544, 6150), (27659456, 6150),
  (140905664, 5638), (145099968, 8714), (170265792, 134357771),
  (23270592, 184757003)]
private theorem scores8Batch4_checked :
    checkScores 8 scores8Batch4 = true := by decide +kernel

private def scores8Batch5 : List (ℕ × ℕ) := [
  (58922176, 9229), (25498816, 8200), (15013056, 184755977),
  (27595968, 134359050), (40178880, 8715), (44373184, 134358795),
  (59053248, 8716), (73733312, 184756748), (80024768, 9997),
  (86316224, 10509), (88413376, 134358539), (92607680, 10252),
  (103093440, 8971), (105190592, 184756236), (109384896, 184756491),
  (117773504, 184755979)]
private theorem scores8Batch5_checked :
    checkScores 8 scores8Batch5 = true := by decide +kernel

private def scores8Batch6 : List (ℕ × ℕ) := [
  (203756736, 9998), (210048192, 10509), (235214016, 235153674),
  (15144128, 285552395), (23532736, 235155468), (44504256, 184757519),
  (46601408, 235154703), (103224512, 10254), (117904576, 184756750),
  (15602880, 235153933), (89003200, 9232), (14921920, 7431),
  (23310528, 9738), (27504832, 235154442), (40087744, 8202),
  (58962112, 134358027)]
private theorem scores8Batch6_checked :
    checkScores 8 scores8Batch6 = true := by decide +kernel

private def scores8Batch7 : List (ℕ × ℕ) := [
  (73642176, 8715), (77836480, 235154701), (103002304, 184757007),
  (109293760, 9230), (117682368, 10253), (78295232, 235155472),
  (88780992, 12304), (74330304, 9226), (93204672, 7690),
  (15152320, 335950860), (27735232, 9738), (15160512, 386347279),
  (14938304, 8203), (29797824, 436746252), (14913672, 8457),
  (29593736, 235153420)]
private theorem scores8Batch7_checked :
    checkScores 8 scores8Batch7 = true := by decide +kernel

private def scores8Batch8 : List (ℕ × ℕ) := [
  (117674120, 10764), (15044744, 235153932), (109416584, 9738),
  (15078536, 184755723), (23467144, 9741), (105092232, 184757519),
  (88446088, 335949070), (15144072, 285551373), (27726984, 285551629),
  (29824136, 8971), (40309896, 10512), (44504200, 184756494),
  (59184264, 235153422), (73864328, 10257), (103224456, 11280),
  (80319624, 11281)]
private theorem scores8Batch8_checked :
    checkScores 8 scores8Batch8 = true := by decide +kernel

private def scores8Batch9 : List (ℕ × ℕ) := [
  (105485448, 9743), (15406216, 285552397), (23794824, 11792),
  (30086280, 235154446), (40572040, 10254), (74126472, 11537),
  (80417928, 235154959), (88806536, 134360078), (105583752, 9742),
  (14886024, 134358538), (23274632, 8971), (27468936, 8970),
  (40051848, 9740), (44246152, 8971), (140715144, 9997),
  (15279240, 9227)]
private theorem scores8Batch9_checked :
    checkScores 8 scores8Batch9 = true := by decide +kernel

private def scores8Batch10 : List (ℕ × ℕ) := [
  (15410312, 184757517), (23798920, 10766), (27993224, 10252),
  (40576136, 9741), (55352456, 235154963), (15604872, 9486),
  (23993480, 235154450), (30284936, 335948816), (55161992, 10770),
  (15414408, 335950864), (23803016, 11281), (15079624, 235154188),
  (23468232, 184757518), (40245448, 9741), (44439752, 10256),
  (46569672, 184758290)]
private theorem scores8Batch10_checked :
    checkScores 8 scores8Batch10 = true := by decide +kernel

private def scores8Batch11 : List (ℕ × ℕ) := [
  (54958280, 235155986), (59152584, 335949584), (88512712, 11796),
  (27728072, 285552912), (44505288, 184757266), (59185352, 335949326),
  (59186376, 403189776), (27629960, 9742), (52795784, 134359567),
  (103127432, 10254), (109418888, 9228), (27741576, 335950356),
  (27646344, 10258), (29615496, 10002), (14883400, 7176),
  (23272008, 8202)]
private theorem scores8Batch11_checked :
    checkScores 8 scores8Batch11 = true := by decide +kernel

private def scores8Batch12 : List (ℕ × ℕ) := [
  (73603656, 134359309), (24320584, 10254)]
private theorem scores8Batch12_checked :
    checkScores 8 scores8Batch12 = true := by decide +kernel

private def scores8 : List (ℕ × ℕ) :=
  scores8Batch0 ++
  scores8Batch1 ++
  scores8Batch2 ++
  scores8Batch3 ++
  scores8Batch4 ++
  scores8Batch5 ++
  scores8Batch6 ++
  scores8Batch7 ++
  scores8Batch8 ++
  scores8Batch9 ++
  scores8Batch10 ++
  scores8Batch11 ++
  scores8Batch12

private theorem scores8_valid : checkScores 8 scores8 = true := by
  unfold scores8
  apply checkScores_append scores8Batch0_checked
  apply checkScores_append scores8Batch1_checked
  apply checkScores_append scores8Batch2_checked
  apply checkScores_append scores8Batch3_checked
  apply checkScores_append scores8Batch4_checked
  apply checkScores_append scores8Batch5_checked
  apply checkScores_append scores8Batch6_checked
  apply checkScores_append scores8Batch7_checked
  apply checkScores_append scores8Batch8_checked
  apply checkScores_append scores8Batch9_checked
  apply checkScores_append scores8Batch10_checked
  apply checkScores_append scores8Batch11_checked
  exact scores8Batch12_checked

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum
