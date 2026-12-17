/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresNine
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.scores9_checked; premises=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresNine.scores9_valid
   digest: Checked padded score profiles for representative order nine. -/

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

private def scores9Batch0 : List (ℕ × ℕ) := [
  (13449134080, 8455), (30092132352, 8968), (9990930432, 9224),
  (11326947328, 12812), (3070459904, 9224), (5932909568, 10761),
  (13449102336, 9736), (1937835008, 9224), (7528875008, 8967),
  (5930845184, 9992), (38948406272, 10249), (39216841728, 9736),
  (13988103168, 12299), (21772731392, 12812), (1937867776, 167914505),
  (3816915968, 9992)]
private theorem scores9Batch0_checked :
    checkScores 9 scores9Batch0 = true := by decide +kernel

private def scores9Batch1 : List (ℕ × ℕ) := [
  (10259366912, 10762), (5658313728, 10248), (21764441088, 10761),
  (3003319296, 9736), (19646317568, 9224), (51858572288, 8456),
  (23637197824, 9736), (13981910016, 12555), (21766538240, 12813),
  (22571844608, 13836), (23645586432, 12300), (30088037376, 13324),
  (21772829696, 10761), (3810722816, 9736), (10253173760, 8711),
  (11326915584, 11787)]
private theorem scores9Batch1_checked :
    checkScores 9 scores9Batch1 = true := by decide +kernel

private def scores9Batch2 : List (ℕ × ℕ) := [
  (18037801984, 12812), (19648414720, 235089930), (26090865664, 11019),
  (26359301120, 12811), (27969913856, 11275), (3544384512, 12555),
  (6765609984, 9992), (9986835456, 11017), (11060577280, 11786),
  (18576770048, 12043), (19650511872, 12044), (26092962816, 11018),
  (23695918080, 11530), (11851465728, 12043), (13998949376, 13838),
  (6757483520, 12299)]
private theorem scores9Batch2_checked :
    checkScores 9 scores9Batch2 = true := by decide +kernel

private def scores9Batch3 : List (ℕ × ℕ) := [
  (11052450816, 11786), (38948408320, 9224), (1937869824, 8199),
  (5121412096, 235090442), (7537331200, 12042), (22032845824, 12300),
  (23643458560, 12555), (30085909504, 235090442), (55855713280, 13324),
  (3808594944, 12042), (7029820416, 9223), (11324787712, 12555),
  (11861658624, 11787), (15082884096, 9736), (27967785984, 235090186),
  (35215543296, 167914505)]
private theorem scores9Batch3_checked :
    checkScores 9 scores9Batch3 = true := by decide +kernel

private def scores9Batch4 : List (ℕ × ℕ) := [
  (36020849664, 11530), (36826156032, 13068), (37094591488, 13323),
  (43268606976, 11788), (43537042432, 11787), (44073913344, 11019),
  (45147655168, 13324), (60180040704, 235089418), (30094298112, 235092749),
  (1933741056, 235090442), (3007482880, 302266379), (7570885632, 11786),
  (9986804736, 167916556), (11865852928, 13070), (18039868416, 235091981),
  (26092932096, 12300)]
private theorem scores9Batch4_checked :
    checkScores 9 scores9Batch4 = true := by decide +kernel

private def scores9Batch5 : List (ℕ × ℕ) := [
  (26898238464, 235091468), (27971980288, 235091725), (15047461888, 12299),
  (23637396480, 12811), (30079847424, 13068), (1919290368, 11273),
  (7556434944, 8711), (11851402240, 9736), (13998885888, 11275),
  (18025417728, 10761), (26078481408, 235090957), (26883787776, 13324),
  (30105013248, 10507), (1923484672, 302266123), (7023758336, 14349),
  (11318725632, 14862)]
private theorem scores9Batch5_checked :
    checkScores 9 scores9Batch5 = true := by decide +kernel

private def scores9Batch6 : List (ℕ × ℕ) := [
  (11855596544, 167917069), (13466209280, 14606), (15076822016, 13838),
  (26082675712, 14352), (26351111168, 15119), (30109207552, 13583),
  (18893638656, 16911), (18094623744, 13324), (19705236480, 15631),
  (21852720128, 13839), (23731768320, 14094), (15078951936, 14865),
  (1894648832, 9736), (2968390656, 13580), (9410841600, 11275),
  (15047986176, 11787)]
private theorem scores9Batch6_checked :
    checkScores 9 scores9Batch6 = true := by decide +kernel

private def scores9Batch7 : List (ℕ × ℕ) := [
  (3517844480, 11273), (13449956352, 14350), (1909234688, 13580),
  (1898055744, 10505), (3777103936, 9992), (1902250048, 302265611),
  (7539394624, 11787), (13981845568, 12811), (20424296512, 11786),
  (22571780160, 12298), (1900185664, 167915786), (3510798400, 167915273),
  (5121411136, 13068), (5926717504, 12043), (7537330240, 11530),
  (18006313024, 13581)]
private theorem scores9Batch7_checked :
    checkScores 9 scores9Batch7 = true := by decide +kernel

private def scores9Batch8 : List (ℕ × ℕ) := [
  (19616925760, 13580), (2709686336, 9479), (1904379968, 235090186),
  (2978121792, 12555), (3783428160, 167915017), (5125605440, 12811),
  (5930911808, 11531), (7004653632, 11786), (9420572736, 11786),
  (10225879104, 11274), (11299620928, 11529), (18010507328, 12812),
  (18815813696, 12300), (35190376512, 12044), (19879069760, 235091982),
  (1908574272, 369441548)]
private theorem scores9Batch8_checked :
    checkScores 9 scores9Batch8 = true := by decide +kernel

private def scores9Batch9 : List (ℕ × ℕ) := [
  (2982316096, 235093005), (5129799744, 15375), (5935106112, 302266637),
  (9424767040, 15119), (9961637952, 235091981), (11035379776, 14094),
  (13182863424, 15118), (15061911616, 13325), (18014701632, 14864),
  (18820008000, 302266894), (19625314368, 14863), (19893749824, 235091469),
  (22041233472, 167917069), (23651846208, 167916556), (26067765312, 15375),
  (26336200768, 14351)]
private theorem scores9Batch9_checked :
    checkScores 9 scores9Batch9 = true := by decide +kernel

private def scores9Batch10 : List (ℕ × ℕ) := [
  (30094297152, 167917580), (19904235584, 14864), (2999093312, 13839),
  (1937934400, 235091469), (3011676224, 13326), (5964466240, 302266125),
  (9454127168, 13325), (11333175360, 13324), (18044061760, 14351),
  (19675646016, 15374), (19944081472, 14607), (1967294528, 167918349),
  (3041036352, 235092749), (3577907264, 167917067), (5188520000, 15631),
  (9483487296, 13325)]
private theorem scores9Batch10_checked :
    checkScores 9 scores9Batch10 = true := by decide +kernel

private def scores9Batch11 : List (ℕ × ℕ) := [
  (18073421888, 16144), (1904609344, 9480), (1894123584, 11786),
  (2967865408, 302267405), (15047460928, 14093), (18000250944, 302266382),
  (18537121856, 302267150), (22026782784, 13583), (23637395520, 15118),
  (30079846464, 15118), (3785754688, 11273), (13449431104, 11273),
  (18012833856, 11532), (22039365696, 12555), (26334332992, 11786),
  (1919289408, 302266893)]
private theorem scores9Batch11_checked :
    checkScores 9 scores9Batch11 = true := by decide +kernel

private def scores9Batch12 : List (ℕ × ℕ) := [
  (18025416768, 302266125), (21783513152, 11788), (26078480448, 13582),
  (26883786816, 15373), (1923483712, 302266637), (11318724672, 13579),
  (18029611072, 14351), (19908659264, 14605), (26351110208, 13580),
  (2965932096, 12299), (35190769728, 10506), (1908967488, 235091980),
  (5130192960, 12300), (5667063872, 13324), (9425160256, 13069),
  (13183256640, 12299)]
private theorem scores9Batch12_checked :
    checkScores 9 scores9Batch12 = true := by decide +kernel

private def scores9Batch13 : List (ℕ × ℕ) := [
  (3033040960, 14862), (3070462016, 302267920), (1908836416, 436617485),
  (1925613632, 436616719), (5146839104, 302268177), (5683710016, 436616719),
  (5952145472, 13069), (1959168064, 436617999), (9475360832, 15120),
  (5205559360, 302267664), (6010865728, 302268176), (9500526656, 13583),
  (5189044288, 15888), (6467816512, 11529), (1904413760, 302266123),
  (2978155584, 235092236)]
private theorem scores9Batch13_checked :
    checkScores 9 scores9Batch13 = true := by decide +kernel

private def scores9Batch14 : List (ℕ × ℕ) := [
  (3515026496, 167917580), (3783461952, 235090954), (5125639232, 235092236),
  (5662510144, 14606), (5930945600, 235091468), (6736251968, 14605),
  (7004687424, 13581), (7541558336, 167916811), (9420606528, 13068),
  (9957477440, 14351), (10225912896, 235091981), (11031219264, 14606),
  (11299654720, 14350), (11836525632, 167916556), (18010541120, 235091981),
  (18547412032, 14095)]
private theorem scores9Batch14_checked :
    checkScores 9 scores9Batch14 = true := by decide +kernel

private def scores9Batch15 : List (ℕ × ℕ) := [
  (18815847488, 12556), (19621153856, 13070), (19889589312, 14094),
  (21768637504, 14350), (26063604800, 235092493), (35190410304, 235091725),
  (35727281216, 14863), (36801023040, 14606), (2994932800, 235091980),
  (3531803712, 13838), (5933042752, 235093264), (19891686464, 16658),
  (1937968192, 302267406), (3011710016, 235093263), (3817016384, 302267661),
  (5159193664, 235093776)]
private theorem scores9Batch15_checked :
    checkScores 9 scores9Batch15 = true := by decide +kernel

private def scores9Batch16 : List (ℕ × ℕ) := [
  (5696064576, 302268432), (5964500032, 369442318), (9454160960, 14607),
  (9991031872, 15378), (10259467328, 235094288), (18044095552, 235094032),
  (18580966464, 15122), (19654708288, 14097), (11826236480, 402996238),
  (18805558336, 369443087), (26858622016, 235093777), (27932363840, 235094800),
  (30079847488, 302268686), (11838819392, 12813), (20428753984, 12556),
  (22039366720, 13838)]
private theorem scores9Batch16_checked :
    checkScores 9 scores9Batch16 = true := by decide +kernel

private def scores9Batch17 : List (ℕ × ℕ) := [
  (26334334016, 14863), (26871204928, 235093777), (30092430400, 235092749),
  (1908804672, 369442060), (3519417408, 13836), (3787852864, 10248),
  (7545949248, 12811), (9961868352, 167919120), (10230303808, 302267406),
  (11840916544, 12300), (13988400192, 335821325), (18014932032, 235091213),
  (20430851136, 12043), (21773028416, 14350), (22041463872, 12302),
  (26067995712, 14607)]
private theorem scores9Batch17_checked :
    checkScores 9 scores9Batch17 = true := by decide +kernel

private def scores9Batch18 : List (ℕ × ℕ) := [
  (26336431168, 13327), (26873302080, 235093264), (30094527552, 167917324),
  (1925581888, 369441550), (2999323712, 235093007), (3536194624, 167918095),
  (3804630080, 302267149), (5146807360, 369442062), (5952113728, 12812),
  (9978645568, 15122), (11052387392, 15633), (18031709248, 235092752),
  (18568580160, 15378), (18837015616, 302268176), (19642321984, 15889),
  (22058241088, 302266896)]
private theorem scores9Batch18_checked :
    checkScores 9 scores9Batch18 = true := by decide +kernel

private def scores9Batch19 : List (ℕ × ℕ) := [
  (26084772928, 16146), (3099987008, 235094288), (5247470656, 235095312),
  (10079308864, 16915), (10347744320, 302268945), (11153050688, 17682),
  (15179582528, 167919887), (10091891776, 15632), (2051411008, 235092752),
  (5272636480, 369441294), (1904806976, 235091212), (35190803520, 235090444),
  (35727674432, 14606), (38948899904, 13070), (5683743808, 436619026),
  (13199936576, 235093777)]
private theorem scores9Batch19_checked :
    checkScores 9 scores9Batch19 = true := by decide +kernel

private def scores9Batch20 : List (ℕ × ℕ) := [
  (14005242944, 503791888), (1938230336, 436617743), (3548843072, 14607),
  (3817278528, 12555), (5159455808, 235093520), (5696326720, 369444113),
  (9991294016, 235094547), (1898125376, 9480), (2971867200, 167914761),
  (3777173568, 8967), (5119350848, 12043), (6998399040, 11018),
  (9414318144, 167917325), (11293366336, 167917324), (35184121920, 12556),
  (1931679808, 12043)]
private theorem scores9Batch20_checked :
    checkScores 9 scores9Batch20 = true := by decide +kernel

private def scores9Batch21 : List (ℕ × ℕ) := [
  (3005421632, 235091724), (3810728000, 10761), (5152905280, 12300),
  (9447872576, 167919888), (1904547904, 235092236), (11031353408, 13070),
  (11020867648, 235092752), (18537060416, 369441807), (1906645056, 369443342),
  (3517257792, 13836), (3785693248, 369442060), (5127870528, 16657),
  (5933176896, 235093519), (7543789632, 302267919), (9422837824, 16146),
  (11033450560, 302267408)]
private theorem scores9Batch21_checked :
    checkScores 9 scores9Batch21 = true := by decide +kernel

private def scores9Batch22 : List (ℕ × ℕ) := [
  (11301886016, 235093776), (11838756928, 302268176), (13180934208, 15889),
  (13449369664, 16401), (15059982400, 14353), (26065836096, 235093008),
  (26334271552, 14863), (30092367936, 235094543), (11035547712, 302266638),
  (11046033472, 15378), (26078419008, 302268433), (1923422272, 369442830),
  (2997164096, 167919631), (3534035008, 302268687), (3802470464, 235092492),
  (5144647744, 14607)]
private theorem scores9Batch22_checked :
    checkScores 9 scores9Batch22 = true := by decide +kernel

private def scores9Batch23 : List (ℕ × ℕ) := [
  (9439615040, 16402), (9976485952, 302268688), (11050227776, 15377),
  (11318663232, 167919118), (13197711424, 14351), (18029549632, 16914),
  (18566420544, 302268176), (18834856000, 235094031), (19640162368, 16657),
  (21787646016, 14351), (26082613312, 235094032), (26351048768, 14862),
  (27961661504, 235094030), (18063104064, 16403), (19673716800, 17170),
  (23700248640, 17425)]
private theorem scores9Batch23_checked :
    checkScores 9 scores9Batch23 = true := by decide +kernel

private def scores9Batch24 : List (ℕ × ℕ) := [
  (18071492672, 15123), (18608363584, 14098), (19682105408, 302268433),
  (19950540864, 14096), (22634895424, 15377), (3045398592, 235093776),
  (21835880512, 16144), (3055884352, 167919120), (18625140800, 15634),
  (19698882624, 16914), (21846366272, 14864), (3785726016, 503793166),
  (5933209664, 470172689), (5949986880, 369443858), (11060746304, 436616978),
  (1938135104, 369443601)]
private theorem scores9Batch24_checked :
    checkScores 9 scores9Batch24 = true := by decide +kernel

private def scores9Batch25 : List (ℕ × ℕ) := [
  (3548747840, 436618257), (3817183296, 436617999), (9454327872, 302269459),
  (9991198784, 16149), (11064940608, 302267923), (13212424256, 15893),
  (3529971776, 302270225), (5677455424, 235094289), (1931941952, 15631),
  (3005683776, 436618511), (3810990144, 11786), (5153167424, 167919376),
  (9448134720, 235095571), (10253441088, 13837), (11058747456, 302267408),
  (13206231104, 13839)]
private theorem scores9Batch25_checked :
    checkScores 9 scores9Batch25 = true := by decide +kernel

private def scores9Batch26 : List (ℕ × ℕ) := [
  (5921085504, 14608), (10216052800, 15119), (5160147008, 302270228),
  (3788806208, 11532), (6766762048, 436618002), (7035197504, 14096),
  (3786741824, 503792400), (1924470848, 436619538), (1910020160, 15376),
  (2965587008, 11274), (1900233792, 167916555), (3510846528, 13580),
  (5121459264, 12556), (5658330176, 12811), (18006361152, 13838),
  (18543232064, 13837)]
private theorem scores9Batch26_checked :
    checkScores 9 scores9Batch26 = true := by decide +kernel

private def scores9Batch27 : List (ℕ × ℕ) := [
  (19616973888, 13069), (21764457536, 12812), (51829228608, 235091468),
  (1908622400, 12811), (5129847872, 167917837), (6740460608, 12299),
  (18014749760, 235093007), (19625362496, 12557), (21772846144, 12812),
  (5792547904, 16399), (5130110016, 11531), (3544430656, 570968081),
  (3529979968, 15119), (1904610496, 8455), (5662706880, 167916300),
  (3785755840, 13580)]
private theorem scores9Batch27_checked :
    checkScores 9 scores9Batch27 = true := by decide +kernel

private def scores9Batch28 : List (ℕ × ℕ) := [
  (7543852224, 167917069), (13449432256, 11531), (1904547008, 302267917),
  (5125772480, 14350), (5662643392, 235093519), (5931078848, 15633),
  (7541691584, 235092495), (3785692352, 436619023), (5933176000, 235095059),
  (7006917824, 402998033), (10228143296, 302269715), (11301885120, 470172177),
  (18818077888, 235095571), (1938101440, 369442577), (10259600576, 15637),
  (11333342400, 235093011)]
private theorem scores9Batch28_checked :
    checkScores 9 scores9Batch28 = true := by decide +kernel

private def scores9Batch29 : List (ℕ × ℕ) := [
  (7065638080, 235095316), (18876798144, 18453), (3045397696, 302269457),
  (3582268608, 436618257), (5192881344, 16402), (5729752256, 302269715),
  (5998187712, 17429), (7071929536, 235096083), (7608800448, 302268947),
  (22104315072, 16914), (7539503296, 235093521), (3785994432, 15120),
  (3781865664, 503794195), (11298058432, 436620309), (1917096072, 12556),
  (3798241416, 16146)]
private theorem scores9Batch29_checked :
    checkScores 9 scores9Batch29 = true := by decide +kernel

private def scores9Batch30 : List (ℕ × ℕ) := [
  (1925484680, 302268175), (2999226504, 15119), (3536097416, 14350),
  (5146710152, 13838), (9441677448, 15632), (9978548360, 15119),
  (11052290184, 14861), (11333243016, 14357), (1996722312, 16143),
  (3875770504, 302268691), (3802501256, 302268692), (7023726728, 302269204),
  (7560597640, 302268948), (3836055688, 302269972), (5983539336, 18197),
  (11889119368, 15891)]
private theorem scores9Batch30_checked :
    checkScores 9 scores9Batch30 = true := by decide +kernel

private def scores9Batch31 : List (ℕ × ℕ) := [
  (3569717384, 16403), (5717201032, 17429), (1988464776, 302270483),
  (5209690248, 302269714), (6820302984, 15633), (10224014472, 17174),
  (26330141832, 235094036), (11333244040, 436617237), (15091340424, 570967827),
  (5964665992, 302270487), (10259633288, 16921), (11320857736, 436619797),
  (10255504520, 302271255), (5159457928, 302269207), (15062471816, 537347605),
  (3544913032, 235095060)]
private theorem scores9Batch31_checked :
    checkScores 9 scores9Batch31 = true := by decide +kernel

private def scores9Batch32 : List (ℕ × ℕ) := [
  (9987363976, 15891), (7576065160, 16659), (1921197192, 235092494),
  (2994939016, 14094), (5142422664, 15120), (26334143624, 16659),
  (3802342536, 235094547), (5949826184, 369443344), (7023568008, 16917),
  (7560438920, 302268947), (11318535304, 15378), (11855406216, 14866),
  (19908469896, 17685), (3536004232, 235094800), (6757229704, 167919376),
  (5933442184, 15887)]
private theorem scores9Batch32_checked :
    checkScores 9 scores9Batch32 = true := by decide +kernel

private def scores9Batch33 : List (ℕ × ℕ) := [
  (13449634952, 15376), (10247120008, 302269972), (3536528520, 14607)]
private theorem scores9Batch33_checked :
    checkScores 9 scores9Batch33 = true := by decide +kernel

private def scores9 : List (ℕ × ℕ) :=
  scores9Batch0 ++
  scores9Batch1 ++
  scores9Batch2 ++
  scores9Batch3 ++
  scores9Batch4 ++
  scores9Batch5 ++
  scores9Batch6 ++
  scores9Batch7 ++
  scores9Batch8 ++
  scores9Batch9 ++
  scores9Batch10 ++
  scores9Batch11 ++
  scores9Batch12 ++
  scores9Batch13 ++
  scores9Batch14 ++
  scores9Batch15 ++
  scores9Batch16 ++
  scores9Batch17 ++
  scores9Batch18 ++
  scores9Batch19 ++
  scores9Batch20 ++
  scores9Batch21 ++
  scores9Batch22 ++
  scores9Batch23 ++
  scores9Batch24 ++
  scores9Batch25 ++
  scores9Batch26 ++
  scores9Batch27 ++
  scores9Batch28 ++
  scores9Batch29 ++
  scores9Batch30 ++
  scores9Batch31 ++
  scores9Batch32 ++
  scores9Batch33

private theorem scores9_valid : checkScores 9 scores9 = true := by
  unfold scores9
  apply checkScores_append scores9Batch0_checked
  apply checkScores_append scores9Batch1_checked
  apply checkScores_append scores9Batch2_checked
  apply checkScores_append scores9Batch3_checked
  apply checkScores_append scores9Batch4_checked
  apply checkScores_append scores9Batch5_checked
  apply checkScores_append scores9Batch6_checked
  apply checkScores_append scores9Batch7_checked
  apply checkScores_append scores9Batch8_checked
  apply checkScores_append scores9Batch9_checked
  apply checkScores_append scores9Batch10_checked
  apply checkScores_append scores9Batch11_checked
  apply checkScores_append scores9Batch12_checked
  apply checkScores_append scores9Batch13_checked
  apply checkScores_append scores9Batch14_checked
  apply checkScores_append scores9Batch15_checked
  apply checkScores_append scores9Batch16_checked
  apply checkScores_append scores9Batch17_checked
  apply checkScores_append scores9Batch18_checked
  apply checkScores_append scores9Batch19_checked
  apply checkScores_append scores9Batch20_checked
  apply checkScores_append scores9Batch21_checked
  apply checkScores_append scores9Batch22_checked
  apply checkScores_append scores9Batch23_checked
  apply checkScores_append scores9Batch24_checked
  apply checkScores_append scores9Batch25_checked
  apply checkScores_append scores9Batch26_checked
  apply checkScores_append scores9Batch27_checked
  apply checkScores_append scores9Batch28_checked
  apply checkScores_append scores9Batch29_checked
  apply checkScores_append scores9Batch30_checked
  apply checkScores_append scores9Batch31_checked
  apply checkScores_append scores9Batch32_checked
  exact scores9Batch33_checked

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum
