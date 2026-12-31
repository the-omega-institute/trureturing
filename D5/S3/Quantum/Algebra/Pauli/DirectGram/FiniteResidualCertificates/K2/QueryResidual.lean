import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K2.QueryBase

/- Actual K2 lookup cache; all 784 source cells are checked exactly once. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.K2Queries

local instance : NeZero IntegerResidualGenerated.K2.dimension := ⟨by decide⟩

private def residualRow00 : Index → Int :=
  ![6417050386581176238897, 25806273186034341, (-7337288460593091),
    (-7337288460593091), (-7337288460593091), (-7337288460593091),
    (-7337288460593091), (-7337288460593091), 0,
    0, 25806273186034341, (-7337288460593091),
    (-7337288460593091), (-7337288460593091), (-7337288460593091),
    (-7337288460593091), (-7337288460593091), (-49579350923417679),
    0, 0, 0,
    0, (-5781191204136348), 5781191204136348,
    0, 0, 5781191204136348,
    (-5781191204136348)]

private def residualRow01 : Index → Int :=
  ![25806273186034341, 6416924057613434663298, (-17134963967574453),
    (-17134963967574453), (-17134963967574453), (-17134963967574453),
    (-17134963967574453), (-17134963967574453), 0,
    0, (-10831327473025332), (-7759677213240953),
    (-7759677213240953), (-7759677213240953), (-7759677213240953),
    (-7759677213240953), (-7759677213240953), 24143270797038393,
    0, 0, 0,
    0, 27015955098017886, (-27015955098017886),
    0, 0, (-27015955098017886),
    27015955098017886]

private def residualRow02 : Index → Int :=
  ![(-7337288460593091), (-17134963967574453), 6416986831377255818685,
    (-7912921869847995), (-7912921869847995), 11940430259637165,
    11940430259637165, 11940430259637165, 0,
    0, 6861725013342199, 22963354460713485,
    17422465689553925, 17422465689553925, 13782175311044525,
    13782175311044525, 13782175311044525, (-13717591734061215),
    0, 0, 0,
    0, 17098491900284652, (-17098491900284652),
    0, 0, (-17098491900284652),
    17098491900284652]

private def residualRow03 : Index → Int :=
  ![(-7337288460593091), (-17134963967574453), (-7912921869847995),
    6417006640784037392094, 4459343356874406, (-1279551904367451),
    (-1279551904367451), (-1279551904367451), 0,
    0, 26442327471720160, 18701590688427647,
    934322432767542, 24586134228878222, (-6428672172087781),
    (-6428672172087781), (-6428672172087781), (-21009375550270107),
    0, 0, 0,
    0, 1643162855629152, (-1643162855629152),
    0, 0, (-1643162855629152),
    1643162855629152]

private def residualRow04 : Index → Int :=
  ![(-7337288460593091), (-17134963967574453), (-7912921869847995),
    4459343356874406, 6417024819908680249272, (-13496942990964147),
    (-13496942990964147), (-13496942990964147), 0,
    0, 24666854436194971, 13768873389149879,
    1667238449796920, 21370849163220375, (-4544957288804548),
    (-4544957288804548), (-4544957288804548), (-30707743720892238),
    0, 0, 0,
    0, 20181388876384593, (-20181388876384593),
    0, 0, (-20181388876384593),
    20181388876384593]

private def residualRow05 : Index → Int :=
  ![(-7337288460593091), (-17134963967574453), 11940430259637165,
    (-1279551904367451), (-13496942990964147), 6417041300865809275662,
    11928287531922762, 11928287531922762, 0,
    0, 8824465172600077, 11949526862694806,
    20153447814765650, 34965729932468720, (-4546643547260997),
    (-21775636940304247), (-21775636940304247), 10771587293735268,
    0, 0, 0,
    0, (-11941079949114459), 11941079949114459,
    0, 0, 11941079949114459,
    (-11941079949114459)]

private def residualRow06 : Index → Int :=
  ![(-7337288460593091), (-17134963967574453), 11940430259637165,
    (-1279551904367451), (-13496942990964147), 11928287531922762,
    6417037717456167688887, 6897743165472159, 0,
    0, 4853129017940203, (-5027393283368071),
    3176527668702773, 17988809786405843, (-14426594290354246),
    (-14519171351723220), (-28790411977522195), 15211357562960559,
    0, 0, 0,
    0, 8932129611655107, (-8932129611655107),
    0, 0, (-8932129611655107),
    8932129611655107]

private def residualRow07 : Index → Int :=
  ![(-7337288460593091), (-17134963967574453), 11940430259637165,
    (-1279551904367451), (-13496942990964147), 11928287531922762,
    6897743165472159, 6417019311028778134683, 0,
    0, 985529981543107, (-18983828132919265),
    (-10779907180848421), 4032374936854649, 336533656503044,
    (-2778698550261634), (-35838881742991509), (-8581917761740323),
    0, 0, 0,
    0, (-7533875922322893), 7533875922322893,
    0, 0, 7533875922322893,
    (-7533875922322893)]

private def residualRow08 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 6416982227447565951177,
    (-3023565652764657), 0, 0,
    0, 0, 0,
    0, 0, 0,
    (-48392120726830881), (-24445197537141654), (-1652585707079307),
    (-18179161718820102), 0, 0,
    1652585707079307, 18179161718820102, 0,
    0]

private def residualRow09 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-3023565652764657),
    6416990938484269905762, 0, 0,
    0, 0, 0,
    0, 0, 0,
    12696040471583196, 43662443613512724, (-18182533967781183),
    27554068493903952, 0, 0,
    18182533967781183, (-27554068493903952), 0,
    0]

private def residualRow10 : Index → Int :=
  ![25806273186034341, (-10831327473025332), 6861725013342199,
    26442327471720160, 24666854436194971, 8824465172600077,
    4853129017940203, 985529981543107, 0,
    0, 6417020651963306216832, 20152260645163647,
    5001129181310262, 11173956158477112, 18422444518981503,
    19529658259766655, 18332054747371365, (-17163417422232081),
    0, 0, 0,
    0, 12928401818585253, (-12928401818585253),
    0, 0, (-12928401818585253),
    12928401818585253]

private def residualRow11 : Index → Int :=
  ![(-7337288460593091), (-7759677213240953), 22963354460713485,
    18701590688427647, 13768873389149879, 11949526862694806,
    (-5027393283368071), (-18983828132919265), 0,
    0, 20152260645163647, 6416947957685736549078,
    (-27703969632780441), (-25749610067141961), (-22517079858818259),
    (-10086041387869161), 447421493657424, 21680187620124033,
    0, 0, 0,
    0, (-1434683946520968), 1434683946520968,
    0, 0, 1434683946520968,
    (-1434683946520968)]

private def residualRow12 : Index → Int :=
  ![(-7337288460593091), (-7759677213240953), 17422465689553925,
    934322432767542, 1667238449796920, 20153447814765650,
    3176527668702773, (-10779907180848421), 0,
    0, 5001129181310262, (-27703969632780441),
    6416971885621671589215, (-30657865786881333), (-11711247684661239),
    719790786287859, 11253253667814444, 12192348174972966,
    0, 0, 0,
    0, 2942039360751348, (-2942039360751348),
    0, 0, (-2942039360751348),
    2942039360751348]

private def residualRow13 : Index → Int :=
  ![(-7337288460593091), (-7759677213240953), 17422465689553925,
    24586134228878222, 21370849163220375, 34965729932468720,
    17988809786405843, 4032374936854649, 0,
    0, 11173956158477112, (-25749610067141961),
    (-30657865786881333), 6416967215885603329953, (-1988116335802311),
    10442922135146787, 20976385016673372, 24337053975255021,
    0, 0, 0,
    0, (-25871583727596750), 25871583727596750,
    0, 0, 25871583727596750,
    (-25871583727596750)]

private def residualRow14 : Index → Int :=
  ![(-7337288460593091), (-7759677213240953), 13782175311044525,
    (-6428672172087781), (-4544957288804548), (-4546643547260997),
    (-14426594290354246), 336533656503044, 0,
    0, 18422444518981503, (-22517079858818259),
    (-11711247684661239), (-1988116335802311), 6416950958977805254008,
    23812854829343580, 14745097452110025, (-4611428650233405),
    0, 0, 0,
    0, (-2607479361724380), 2607479361724380,
    0, 0, 2607479361724380,
    (-2607479361724380)]

private def residualRow15 : Index → Int :=
  ![(-7337288460593091), (-7759677213240953), 13782175311044525,
    (-6428672172087781), (-4544957288804548), (-21775636940304247),
    (-14519171351723220), (-2778698550261634), 0,
    0, 19529658259766655, (-10086041387869161),
    719790786287859, 10442922135146787, 23812854829343580,
    6417012365775449394957, 35704596325590192, (-10375140201516090),
    0, 0, 0,
    0, (-520576793629035), 520576793629035,
    0, 0, 520576793629035,
    (-520576793629035)]

private def residualRow16 : Index → Int :=
  ![(-7337288460593091), (-7759677213240953), 13782175311044525,
    (-6428672172087781), (-4544957288804548), (-21775636940304247),
    (-28790411977522195), (-35838881742991509), 0,
    0, 18332054747371365, 447421493657424,
    11253253667814444, 20976385016673372, 14745097452110025,
    35704596325590192, 6417056780900279225712, 18460114572200301,
    0, 0, 0,
    0, 9677643092140881, (-9677643092140881),
    0, 0, (-9677643092140881),
    9677643092140881]

private def residualRow17 : Index → Int :=
  ![(-49579350923417679), 24143270797038393, (-13717591734061215),
    (-21009375550270107), (-30707743720892238), 10771587293735268,
    15211357562960559, (-8581917761740323), 0,
    0, (-17163417422232081), 21680187620124033,
    12192348174972966, 24337053975255021, (-4611428650233405),
    (-10375140201516090), 18460114572200301, 6417006888766529763708,
    0, 0, 0,
    0, (-50377743693539262), 50377743693539262,
    0, 0, 50377743693539262,
    (-50377743693539262)]

private def residualRow18 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-48392120726830881),
    12696040471583196, 0, 0,
    0, 0, 0,
    0, 0, 0,
    6417004941518613857415, 67370268817997145, 21209191936786854,
    (-13249549769103648), 0, 0,
    (-21209191936786854), 13249549769103648, 0,
    0]

private def residualRow19 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-24445197537141654),
    43662443613512724, 0, 0,
    0, 0, 0,
    0, 0, 0,
    67370268817997145, 6416924960867800588209, (-44327097937857735),
    34600607174024892, 0, 0,
    44327097937857735, (-34600607174024892), 0,
    0]

private def residualRow20 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-1652585707079307),
    (-18182533967781183), 0, 0,
    0, 0, 0,
    0, 0, 0,
    21209191936786854, (-44327097937857735), 6416939072094082347816,
    34394816137149468, 0, 0,
    48400571754046512, 8435182400445528, 0,
    0]

private def residualRow21 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, (-18179161718820102),
    27554068493903952, 0, 0,
    0, 0, 0,
    0, 0, 0,
    (-13249549769103648), 34600607174024892, 34394816137149468,
    6416942967516489921513, 0, 0,
    (-19749966753377133), (-34803419545212318), 0,
    0]

private def residualRow22 : Index → Int :=
  ![(-5781191204136348), 27015955098017886, 17098491900284652,
    1643162855629152, 20181388876384593, (-11941079949114459),
    8932129611655107, (-7533875922322893), 0,
    0, 12928401818585253, (-1434683946520968),
    2942039360751348, (-25871583727596750), (-2607479361724380),
    (-520576793629035), 9677643092140881, (-50377743693539262),
    0, 0, 0,
    0, 6416936474451659791635, 57001407663868668,
    0, 0, 57001407663868668,
    5377909063085559]

private def residualRow23 : Index → Int :=
  ![5781191204136348, (-27015955098017886), (-17098491900284652),
    (-1643162855629152), (-20181388876384593), 11941079949114459,
    (-8932129611655107), 7533875922322893, 0,
    0, (-12928401818585253), 1434683946520968,
    (-2942039360751348), 25871583727596750, 2607479361724380,
    520576793629035, (-9677643092140881), 50377743693539262,
    0, 0, 0,
    0, 57001407663868668, 6417028705162473988590,
    0, 0, (-84899456070459030),
    65780316908950644]

private def residualRow24 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 1652585707079307,
    18182533967781183, 0, 0,
    0, 0, 0,
    0, 0, 0,
    (-21209191936786854), 44327097937857735, 48400571754046512,
    (-19749966753377133), 0, 0,
    6416970883332302077785, 28594893491077914, 0,
    0]

private def residualRow25 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 18179161718820102,
    (-27554068493903952), 0, 0,
    0, 0, 0,
    0, 0, 0,
    13249549769103648, (-34600607174024892), 8435182400445528,
    (-34803419545212318), 0, 0,
    28594893491077914, 6416972659375737032574, 0,
    0]

private def residualRow26 : Index → Int :=
  ![5781191204136348, (-27015955098017886), (-17098491900284652),
    (-1643162855629152), (-20181388876384593), 11941079949114459,
    (-8932129611655107), 7533875922322893, 0,
    0, (-12928401818585253), 1434683946520968,
    (-2942039360751348), 25871583727596750, 2607479361724380,
    520576793629035, (-9677643092140881), 50377743693539262,
    0, 0, 0,
    0, 57001407663868668, (-84899456070459030),
    0, 0, 6416973049896927309792,
    (-34740488664143262)]

private def residualRow27 : Index → Int :=
  ![(-5781191204136348), 27015955098017886, 17098491900284652,
    1643162855629152, 20181388876384593, (-11941079949114459),
    8932129611655107, (-7533875922322893), 0,
    0, 12928401818585253, (-1434683946520968),
    2942039360751348, (-25871583727596750), (-2607479361724380),
    (-520576793629035), 9677643092140881, (-50377743693539262),
    0, 0, 0,
    0, 5377909063085559, 65780316908950644,
    0, 0, (-34740488664143262),
    6416922391486530770847]

def residualValues : Index → Index → Int :=
  ![residualRow00, residualRow01, residualRow02, residualRow03, residualRow04,
    residualRow05, residualRow06, residualRow07, residualRow08, residualRow09,
    residualRow10, residualRow11, residualRow12, residualRow13, residualRow14,
    residualRow15, residualRow16, residualRow17, residualRow18, residualRow19,
    residualRow20, residualRow21, residualRow22, residualRow23, residualRow24,
    residualRow25, residualRow26, residualRow27]

private theorem residual_row00_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 0 j = residualRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row01_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 1 j = residualRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row02_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 2 j = residualRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row03_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 3 j = residualRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row04_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 4 j = residualRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row05_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 5 j = residualRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row06_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 6 j = residualRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row07_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 7 j = residualRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row08_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 8 j = residualRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row09_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 9 j = residualRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row10_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 10 j = residualRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row11_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 11 j = residualRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row12_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 12 j = residualRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row13_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 13 j = residualRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row14_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 14 j = residualRow14 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row15_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 15 j = residualRow15 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row16_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 16 j = residualRow16 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row17_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 17 j = residualRow17 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row18_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 18 j = residualRow18 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row19_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 19 j = residualRow19 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row20_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 20 j = residualRow20 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row21_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 21 j = residualRow21 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row22_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 22 j = residualRow22 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row23_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 23 j = residualRow23 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row24_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 24 j = residualRow24 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row25_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 25 j = residualRow25 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row26_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 26 j = residualRow26 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

private theorem residual_row27_query (j : Index) :
    IntegerResidualGenerated.K2.rnum 27 j = residualRow27 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply H1Queries.array_query
    decide +kernel

theorem residual_query (i j : Index) :
    IntegerResidualGenerated.K2.rnum i j = residualValues i j := by
  fin_cases i
  · exact residual_row00_query j
  · exact residual_row01_query j
  · exact residual_row02_query j
  · exact residual_row03_query j
  · exact residual_row04_query j
  · exact residual_row05_query j
  · exact residual_row06_query j
  · exact residual_row07_query j
  · exact residual_row08_query j
  · exact residual_row09_query j
  · exact residual_row10_query j
  · exact residual_row11_query j
  · exact residual_row12_query j
  · exact residual_row13_query j
  · exact residual_row14_query j
  · exact residual_row15_query j
  · exact residual_row16_query j
  · exact residual_row17_query j
  · exact residual_row18_query j
  · exact residual_row19_query j
  · exact residual_row20_query j
  · exact residual_row21_query j
  · exact residual_row22_query j
  · exact residual_row23_query j
  · exact residual_row24_query j
  · exact residual_row25_query j
  · exact residual_row26_query j
  · exact residual_row27_query j

end PauliDirectGramDraft.FiniteResidualCertificates.K2Queries
