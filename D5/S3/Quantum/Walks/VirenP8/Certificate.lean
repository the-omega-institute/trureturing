/- GID: D5/S3/Quantum/Walks/VirenP8/Certificate
   generality: I
   mirror-B: none(waiver:included-in-viren-p8-support-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Algebra.MatrixExponential]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Walks/VirenP8/Support.result; premises=D5/S3/Quantum/Walks/VirenP8/Certificate.exactB_isUnit,D5/S3/Quantum/Walks/VirenP8/Certificate.positive_starting_weights
   digest: Certified invertibility and a positive solution at the seventeen source times. -/

import D5.S3.Quantum.Walks.VirenP8.CentersFirst
import D5.S3.Quantum.Walks.VirenP8.CentersLast
import D5.S3.Quantum.Walks.VirenP8.ExponentialBounds
import D5.S3.Quantum.Walks.VirenP8.Physical

set_option autoImplicit false

/-! The seventeen Appendix A sample times give an exact positive law.
The integer estimates certify a rounded, scaled evaluation of the physical matrix exponential.
A residual bound then transfers invertibility and positivity to the exact matrix. -/

namespace D5.S3.Quantum.Walks.VirenP8.Certificate

open Matrix NormedSpace ExponentialBounds
open scoped Matrix.Norms.Operator BigOperators

/-- Integer centers for the initial Taylor approximation and the eight squarings. -/
private def centerData (s : Fin 17) (k : Fin 9) : Array (Array ℤ) :=
  if s.val < 8 then CentersFirst.centerAt s.val k.val else CentersLast.centerAt s.val k.val

private def timeData : Array ℕ := #[77, 214, 332, 384, 1287, 1798, 3032, 4256, 6086, 6388, 6871, 7308, 8168, 8581, 9132, 9354, 9809]

private def powerData : Array (Array (Array ℤ)) := #[
    #[
  #[1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1]],
    #[
  #[0, -1, 0, 0, 0, 0, 0, 0],
  #[1, 0, 1, 0, 0, 0, 0, 0],
  #[0, -1, 0, -1, 0, 0, 0, 0],
  #[0, 0, 1, 0, 1, 0, 0, 0],
  #[0, 0, 0, -1, 0, -1, 0, 0],
  #[0, 0, 0, 0, 1, 0, 1, 0],
  #[0, 0, 0, 0, 0, -1, 0, -1],
  #[0, 0, 0, 0, 0, 0, 1, 0]],
    #[
  #[-1, 0, -1, 0, 0, 0, 0, 0],
  #[0, -2, 0, -1, 0, 0, 0, 0],
  #[-1, 0, -2, 0, -1, 0, 0, 0],
  #[0, -1, 0, -2, 0, -1, 0, 0],
  #[0, 0, -1, 0, -2, 0, -1, 0],
  #[0, 0, 0, -1, 0, -2, 0, -1],
  #[0, 0, 0, 0, -1, 0, -2, 0],
  #[0, 0, 0, 0, 0, -1, 0, -1]],
    #[
  #[0, 2, 0, 1, 0, 0, 0, 0],
  #[-2, 0, -3, 0, -1, 0, 0, 0],
  #[0, 3, 0, 3, 0, 1, 0, 0],
  #[-1, 0, -3, 0, -3, 0, -1, 0],
  #[0, 1, 0, 3, 0, 3, 0, 1],
  #[0, 0, -1, 0, -3, 0, -3, 0],
  #[0, 0, 0, 1, 0, 3, 0, 2],
  #[0, 0, 0, 0, -1, 0, -2, 0]],
    #[
  #[2, 0, 3, 0, 1, 0, 0, 0],
  #[0, 5, 0, 4, 0, 1, 0, 0],
  #[3, 0, 6, 0, 4, 0, 1, 0],
  #[0, 4, 0, 6, 0, 4, 0, 1],
  #[1, 0, 4, 0, 6, 0, 4, 0],
  #[0, 1, 0, 4, 0, 6, 0, 3],
  #[0, 0, 1, 0, 4, 0, 5, 0],
  #[0, 0, 0, 1, 0, 3, 0, 2]],
    #[
  #[0, -5, 0, -4, 0, -1, 0, 0],
  #[5, 0, 9, 0, 5, 0, 1, 0],
  #[0, -9, 0, -10, 0, -5, 0, -1],
  #[4, 0, 10, 0, 10, 0, 5, 0],
  #[0, -5, 0, -10, 0, -10, 0, -4],
  #[1, 0, 5, 0, 10, 0, 9, 0],
  #[0, -1, 0, -5, 0, -9, 0, -5],
  #[0, 0, 1, 0, 4, 0, 5, 0]],
    #[
  #[-5, 0, -9, 0, -5, 0, -1, 0],
  #[0, -14, 0, -14, 0, -6, 0, -1],
  #[-9, 0, -19, 0, -15, 0, -6, 0],
  #[0, -14, 0, -20, 0, -15, 0, -5],
  #[-5, 0, -15, 0, -20, 0, -14, 0],
  #[0, -6, 0, -15, 0, -19, 0, -9],
  #[-1, 0, -6, 0, -14, 0, -14, 0],
  #[0, -1, 0, -5, 0, -9, 0, -5]],
    #[
  #[0, 14, 0, 14, 0, 6, 0, 1],
  #[-14, 0, -28, 0, -20, 0, -7, 0],
  #[0, 28, 0, 34, 0, 21, 0, 6],
  #[-14, 0, -34, 0, -35, 0, -20, 0],
  #[0, 20, 0, 35, 0, 34, 0, 14],
  #[-6, 0, -21, 0, -34, 0, -28, 0],
  #[0, 7, 0, 20, 0, 28, 0, 14],
  #[-1, 0, -6, 0, -14, 0, -14, 0]],
    #[
  #[14, 0, 28, 0, 20, 0, 7, 0],
  #[0, 42, 0, 48, 0, 27, 0, 7],
  #[28, 0, 62, 0, 55, 0, 27, 0],
  #[0, 48, 0, 69, 0, 55, 0, 20],
  #[20, 0, 55, 0, 69, 0, 48, 0],
  #[0, 27, 0, 55, 0, 62, 0, 28],
  #[7, 0, 27, 0, 48, 0, 42, 0],
  #[0, 7, 0, 20, 0, 28, 0, 14]],
    #[
  #[0, -42, 0, -48, 0, -27, 0, -7],
  #[42, 0, 90, 0, 75, 0, 34, 0],
  #[0, -90, 0, -117, 0, -82, 0, -27],
  #[48, 0, 117, 0, 124, 0, 75, 0],
  #[0, -75, 0, -124, 0, -117, 0, -48],
  #[27, 0, 82, 0, 117, 0, 90, 0],
  #[0, -34, 0, -75, 0, -90, 0, -42],
  #[7, 0, 27, 0, 48, 0, 42, 0]],
    #[
  #[-42, 0, -90, 0, -75, 0, -34, 0],
  #[0, -132, 0, -165, 0, -109, 0, -34],
  #[-90, 0, -207, 0, -199, 0, -109, 0],
  #[0, -165, 0, -241, 0, -199, 0, -75],
  #[-75, 0, -199, 0, -241, 0, -165, 0],
  #[0, -109, 0, -199, 0, -207, 0, -90],
  #[-34, 0, -109, 0, -165, 0, -132, 0],
  #[0, -34, 0, -75, 0, -90, 0, -42]],
    #[
  #[0, 132, 0, 165, 0, 109, 0, 34],
  #[-132, 0, -297, 0, -274, 0, -143, 0],
  #[0, 297, 0, 406, 0, 308, 0, 109],
  #[-165, 0, -406, 0, -440, 0, -274, 0],
  #[0, 274, 0, 440, 0, 406, 0, 165],
  #[-109, 0, -308, 0, -406, 0, -297, 0],
  #[0, 143, 0, 274, 0, 297, 0, 132],
  #[-34, 0, -109, 0, -165, 0, -132, 0]],
    #[
  #[132, 0, 297, 0, 274, 0, 143, 0],
  #[0, 429, 0, 571, 0, 417, 0, 143],
  #[297, 0, 703, 0, 714, 0, 417, 0],
  #[0, 571, 0, 846, 0, 714, 0, 274],
  #[274, 0, 714, 0, 846, 0, 571, 0],
  #[0, 417, 0, 714, 0, 703, 0, 297],
  #[143, 0, 417, 0, 571, 0, 429, 0],
  #[0, 143, 0, 274, 0, 297, 0, 132]]]

private def normData : Array (Array ℕ) := #[
  #[1006015606857, 1012031104823, 1024061338136, 1048115698604, 1096175494768, 1191902741205, 1380211677614, 1731824799533],
  #[1016718360370, 1033434381419, 1066850028189, 1133549901175, 1265895507836, 1522152691730, 1968559282870, 2394447108155],
  #[1025936044726, 1051863349184, 1103656668516, 1206751765922, 1409002231124, 1782257033185, 2295057433146, 2694381206900],
  #[1029997747960, 1059981968480, 1119855531517, 1238841655041, 1470719490924, 1886422508840, 2368636250402, 2424989619482],
  #[1100461930351, 1200412774371, 1396728468795, 1760890466526, 2275187928274, 2711646430465, 2447759558380, 2455345041206],
  #[1140236922146, 1279078556235, 1546995469532, 2006523741806, 2394790668597, 2649892786258, 2508431539201, 2676892077064],
  #[1235761367221, 1464827202440, 1876728468985, 2363572359546, 2455284401155, 2328244404037, 2581536699809, 2533391846741],
  #[1329416575207, 1640360974759, 2137795827872, 2572611333253, 2463377212690, 2236714971781, 2488332816637, 2487238940936],
  #[1466448512548, 1879401415326, 2365008056261, 2444629013362, 2317343247114, 2569716397011, 2548813854180, 2449334203096],
  #[1488632375119, 1915544260678, 2381401872209, 2506235806181, 2284470846968, 2762484618330, 2397775835751, 2573237196627],
  #[1523819823775, 1971143338824, 2394720898491, 2617870149651, 2498713322739, 2548487878501, 2482068023236, 2583553436992],
  #[1555327471772, 2018989785373, 2393099985995, 2647090852125, 2466559166237, 2614616683312, 2314843175972, 2305550209622],
  #[1616345896122, 2105881322881, 2501223075673, 2395981561586, 2609779202387, 2613117436016, 2515357578879, 2520766501982],
  #[1645149608313, 2143994591264, 2585249843460, 2477244874689, 2144114902858, 2413173235157, 2566705882692, 2412213062462],
  #[1683037351964, 2191005191257, 2665519975374, 2528729267636, 2196113426286, 2521845160969, 2575460400357, 2699472810846],
  #[1698120408327, 2208670556666, 2687324420408, 2504399662030, 2325171206015, 2607301670807, 2443346588946, 2514813369499],
  #[1728693400450, 2242526859737, 2712856794652, 2461412537815, 2564755301452, 2548977332024, 2285599226127, 2519666555224]]

private def errorData : Array (Array ℕ) := #[
  #[14, 37, 83, 178, 382, 846, 2025, 5598, 19398],
  #[14, 37, 85, 190, 439, 1120, 3418, 13466, 64496],
  #[14, 37, 86, 198, 486, 1378, 4920, 22592, 121751],
  #[14, 37, 87, 203, 511, 1512, 5713, 27073, 131312],
  #[14, 39, 102, 293, 1040, 4741, 25720, 125921, 618368],
  #[14, 40, 111, 352, 1421, 6814, 36121, 181223, 970237],
  #[14, 43, 134, 511, 2424, 11912, 55477, 286440, 1451338],
  #[14, 46, 159, 688, 3548, 17489, 78244, 389403, 1937085],
  #[14, 50, 196, 936, 4585, 21259, 109268, 557016, 2728645],
  #[14, 50, 200, 961, 4825, 22054, 121856, 584375, 3007480],
  #[14, 51, 210, 1014, 5318, 26585, 135512, 672709, 3475968],
  #[14, 52, 218, 1052, 5578, 27525, 143943, 666419, 3072934],
  #[14, 54, 236, 1189, 5706, 29791, 155703, 783306, 3949072],
  #[14, 55, 244, 1270, 6301, 27029, 130460, 669713, 3230990],
  #[14, 56, 254, 1363, 6902, 30324, 152953, 787857, 4253606],
  #[14, 56, 256, 1384, 6941, 32287, 168372, 822791, 4138341],
  #[14, 57, 264, 1441, 7102, 36438, 185768, 849191, 4279366]]

private def inverseData : Array (Array ℤ) := #[
  #[-1656553639901, -7708312091718, -639592180149, 295348717935, 4357764781635, 1785038063708, 6138914088727, -1187963524090, -2969163725688, 2526601843262, -256224146905, -8199013592783, 3120796720151, -415189246851, 4528832220025, 6488362903149, 6055992920879],
  #[-2049056081616, -4014397939428, 3173290692318, 1394590630776, 2621629825630, 531930917377, 2850228306318, 890990754415, 24898646644, 4078902801164, 573779994847, -8310858591920, 1292589583631, -1745354383018, 4885282951604, 4522785780871, 4360942034574],
  #[-6661699987242, -8453205987463, 6085887015763, 262288497977, 10329037391037, 3755615287001, 7773460300992, 1385670607522, 213095593151, 11853269680104, 936522085576, -14529823898012, 6741645373074, -3434910209771, 10348839569496, 10903584290470, 9450178812636],
  #[1304749784724, -2454989314315, -2833102393390, 1611663340322, -2225059941119, 289162174291, 1200691220406, 1345189128861, -878985458880, -2685726515991, 222491774675, -1782155137317, -981826026500, 659710907597, -1860954201266, -166013053376, 505474453162],
  #[6450016904962, 6351744560953, -4747132877783, -1996671307434, -9456230782881, -2937735068861, -6657258110387, -5113137242027, 464474838497, -7724546279229, -1185573351630, 14236044676203, -7483261649835, 1123471205053, -6946940696897, -10652676394982, -8608243008664],
  #[2200750581581, 4489198804354, -664773292080, -51974751683, -3895878400279, -351380059589, -3674697875127, -113456427030, -202128339852, -3898287671081, -634447077555, 7637314110697, -2438139058663, 897453223442, -5780451733045, -4684197900122, -3854079414234],
  #[3017651335862, 2607572750076, -4927353407732, 1053003769135, -3436989895132, -1071624942987, -2929046010050, -1893170928231, -417481193487, -5731616705639, -535792519619, 7549548746387, -2260156587179, 2411322936929, -4335555474533, -4865656816779, -4301976085905],
  #[-158314596924, -287463995052, -150103097670, 334950865714, 395571109875, 69824636421, 318837531179, 335310407050, -146737866101, -766892562, -58710360023, 592986260381, 298877360129, 22121701929, 386216604366, -708595912171, 284000899540],
  #[-3779811440457, -887260222792, 2644126704777, 900962672589, 4421841593379, 1215806614260, 2865044735252, 1841000380127, -694462065876, 4355412770520, 1374970129894, -4329399589488, 3228123919133, 1661613049804, 2630657751164, 5577186023701, 3896755143516],
  #[-1411737868876, -2144622969862, 1923320761824, -717680972116, 1312465383980, 528964252470, 1421911871956, 272162175213, 428052878992, 2740144531884, 253268076011, -4567511067243, 1030114380128, -859689616870, 2329050878726, 4770409615218, 3014576673236],
  #[2930586914736, 4038521069458, -2722630831434, -1275094326662, -3875527635078, -810656404987, -3652202796731, -1359687877362, 353590651484, -4384434977381, -709453366176, 5849377642276, -3166410935172, 537883554804, -1915893513895, -4322829716860, -5225586240326],
  #[7128081667105, 11817356315519, -5784683169173, -1200414448977, -10942560013505, -2926265417793, -11094834105892, -4138514530528, 2647313867634, -11936063250588, -614926546954, 18299991999832, -8799942556866, 3914928067373, -10710043160302, -14614126468351, -10697805946884],
  #[-205470917201, -522027942644, -592744743906, 628970153957, -207211766331, 49489578987, 663122810975, 1054355511007, -1711244822513, -282435002427, 1144081268354, -489329958159, 1339026709391, 372653675353, -1136061534073, 1188511877996, 733565072960],
  #[-3105175308771, 619075702809, 4100983499518, 1291958045530, 2272212643921, 581228760879, 2341761216466, 2873440698497, 727673790945, 5325269480308, 703660780038, -3921775458555, 2939050978877, -1980361486183, 1369660075315, 2968157406158, 2911655384791],
  #[-3307408293661, -3442318427899, 3400602755286, -36023668277, 6017171264383, 177019107623, 4296360256279, 2437685112177, 766069113905, 4453774524341, 933429658349, -6004877785488, 3043164379065, -1284298567786, 4380965605703, 4729227725024, 2798568002717],
  #[-1060500020972, 169864581269, 2146613699984, -54160503217, 2136006063635, -720256667898, -516988717046, 4164810824516, -644607839265, 2700213972907, -141115111065, -3793523011512, 1865135971386, -1719024217398, -13601267548, 2278004604554, 823261530168],
  #[1363890966652, -178734893263, -412709136150, -2441716715571, 175758376848, -166160830904, -1345304723316, -2794685070118, 2039641930412, -1389712309594, -2005961287815, 1763004654702, 231211439247, -162330594408, 1839995925157, -3412133964499, -2147280232168]]

section Arithmetic

set_option Elab.async false

/-- The time numerators from Appendix A, in units of one hundredth. -/
def timeNumerator (s : Fin 17) : ℕ := timeData[s.val]!
noncomputable def sampleTime (s : Fin 17) : ℝ := (timeNumerator s : ℝ) / 100

private def KPower (k : Fin 13) : IZ 8 := fun i j => ((powerData[k.val]!)[i.val]!)[j.val]!

private def center (s : Fin 17) (k : Fin 9) : IZ 8 :=
  fun i j => ((centerData s k)[i.val]!)[j.val]!

private def centerNorm (s : Fin 17) (k : Fin 8) : ℕ := (normData[s.val]!)[k.val]!
private def centerError (s : Fin 17) (k : Fin 9) : ℕ := (errorData[s.val]!)[k.val]!

private def taylorCoeff (k : Fin 13) : ℤ :=
  (Nat.factorial 12 / Nat.factorial k.val : ℕ) * inputScale ^ (12 - k.val)

private def taylorNumerator (s : Fin 17) : IZ 8 := fun i j =>
  (List.ofFn fun k : Fin 13 => taylorCoeff k * (timeNumerator s : ℤ) ^ k.val * KPower k i j).sum

private def dot {n : ℕ} (A B : IZ n) (i j : Fin n) : ℤ :=
  (List.ofFn fun v : Fin n => A i v * B v j).sum

private theorem dot_eq {n : ℕ} (A B : IZ n) (i j : Fin n) : dot A B i j = (A * B) i j := by
  rw [dot, List.sum_ofFn, Matrix.mul_apply]

private def approximateZ : IZ 17 := fun r s =>
  Fin.cases scale (fun k =>
    let (i, j) := Physical.coord k
    (center s 8 i j)^2 / scale) r

private def inverseZ : IZ 17 := fun i j => (inverseData[i.val]!)[j.val]!

private def residualZ : IZ 17 := fun i j =>
  (if i = j then scale * scale else 0) - dot inverseZ approximateZ i j

private def weightZ (i : Fin 17) : ℤ :=
  (List.ofFn fun j : Fin 17 => inverseZ i j * (if j = 0 then 8 else 1)).sum

set_option maxRecDepth 4096
set_option maxHeartbeats 0
set_option maxSynthPendingDepth 8

private def checkEntries {n : ℕ} (A B : IZ n) : Bool :=
  (List.ofFn fun i : Fin n =>
    (List.ofFn fun j : Fin n => @decide _ (Int.decEq (A i j) (B i j))).all id).all id

private theorem checked_entries {n : ℕ} (A B : IZ n) (h : checkEntries A B = true) :
    ∀ i j, A i j = B i j := by
  intro i j
  have hi := List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact @of_decide_eq_true _ (Int.decEq _ _) (List.all_eq_true.mp hi _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

private theorem time_input : ∀ s, 0 < timeNumerator s ∧ timeNumerator s ≤ 9809 := by decide +kernel

private theorem generator_row : ∀ i, rowSum Physical.Kz i ≤ 2 := by decide +kernel

private theorem power_zero : ∀ i j, KPower 0 i j = (if i = j then 1 else 0) :=
  checked_entries (KPower 0) (fun i j => if i = j then 1 else 0) rfl

private theorem power_step : ∀ (k : Fin 12) i j,
    KPower k.succ i j = dot (KPower k.castSucc) Physical.Kz i j := by
  intro k
  suffices h : checkEntries (KPower k.succ) (dot (KPower k.castSucc) Physical.Kz) = true
  · exact checked_entries _ _ h
  fin_cases k <;> rfl

private theorem integer_inverse_norm : ∀ i, rowSum inverseZ i ≤ 138 * 1000000000000 := by
  decide +kernel

private theorem integer_residual_norm : ∀ i, rowSum residualZ i ≤ 100000000000000 := by
  decide +kernel

private theorem integer_weight_bounds : ∀ i, 192000000000 ≤ weightZ i ∧ weightZ i ≤ 1064000000000 := by
  decide +kernel

private theorem initial_rounding : ∀ s i j,
    center s 0 i j = scale * taylorNumerator s i j / numeratorScale := by
  intro s
  suffices h : checkEntries (center s 0)
      (fun i j => scale * taylorNumerator s i j / numeratorScale) = true
  · exact checked_entries _ _ h
  fin_cases s <;> rfl

private theorem center_step : ∀ s (k : Fin 8) i j, center s k.succ i j =
    dot (center s k.castSucc) (center s k.castSucc) i j / scale := by
  intro s k
  suffices h : checkEntries (center s k.succ)
      (fun i j => dot (center s k.castSucc) (center s k.castSucc) i j / scale) = true
  · exact checked_entries _ _ h
  fin_cases s <;> fin_cases k <;> rfl

private theorem center_norm : ∀ s (k : Fin 8) i, rowSum (center s k.castSucc) i ≤ centerNorm s k := by
  decide +kernel

private theorem error_zero : ∀ s : Fin 17, centerError s 0 = 14 := by decide +kernel

private theorem error_step : ∀ s (k : Fin 8),
    (centerError s k.castSucc) * (2 * centerNorm s k + centerError s k.castSucc) +
      8 * 1000000000000 ≤ centerError s k.succ * 1000000000000 := by decide +kernel

private theorem error_final : ∀ s, centerError s 8 ≤ 4300000 := by decide +kernel

end Arithmetic

set_option maxHeartbeats 800000

private theorem scaled_generator (s : Fin 17) :
    ‖(sampleTime s / 256) • Physical.K‖ ≤ (77 : ℝ) / 100 := by
  have he : scaled 1 Physical.Kz = Physical.K := by
    apply Matrix.ext
    intro i j
    simp [Physical.K]
  have hK : ‖Physical.K‖ ≤ 2 := by
    simpa only [he, Int.cast_one, div_one, Nat.cast_ofNat] using
      scaled_norm (d := 1) (A := Physical.Kz) (by decide) 2 generator_row
  have hm : (timeNumerator s : ℝ) ≤ 9809 := by exact_mod_cast (time_input s).2
  have hs : 0 ≤ sampleTime s / 256 := by unfold sampleTime; positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  calc
    sampleTime s / 256 * ‖Physical.K‖ ≤ sampleTime s / 256 * 2 :=
      mul_le_mul_of_nonneg_left hK hs
    _ ≤ _ := by unfold sampleTime; linarith

private theorem KPower_eq (k : Fin 13) : KPower k = Physical.Kz ^ k.val := by
  induction k using Fin.induction with
  | zero =>
      apply Matrix.ext
      intro i j
      simpa [Matrix.one_apply] using power_zero i j
  | succ k ih =>
      rw [Fin.val_succ, pow_succ, ← Fin.val_castSucc k, ← ih]
      exact Matrix.ext fun i j => (power_step k i j).trans (dot_eq _ _ _ _)

private theorem scalarCoeff (k : Fin 13) :
    (taylorCoeff k : ℝ) / (numeratorScale : ℝ) =
      (Nat.factorial k.val : ℝ)⁻¹ / (25600 : ℝ)^k.val := by
  fin_cases k <;> norm_num [taylorCoeff, numeratorScale, inputScale, Nat.factorial]

private theorem taylor_eq (s : Fin 17) :
    scaled numeratorScale (taylorNumerator s) =
      ∑ k ∈ Finset.range 13, (Nat.factorial k : ℝ)⁻¹ • ((sampleTime s / 256) • Physical.K)^k := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Matrix.ext
  intro i j
  rw [scaled_apply]
  simp only [taylorNumerator, List.sum_ofFn, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Finset.sum_div, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, smul_pow, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  have hk : ((KPower k i j : ℤ) : ℝ) = (Physical.K ^ k.val) i j := by
    rw [KPower_eq]
    exact congrArg (fun X : RM 8 => X i j) (Matrix.map_pow _ (Int.castRingHom ℝ) _)
  have ht : sampleTime s / 256 = (timeNumerator s : ℝ) / 25600 := by
    unfold sampleTime
    ring
  have hc := scalarCoeff k
  rw [hk, ht, div_pow]
  push_cast
  rw [show (taylorCoeff k : ℝ) * (timeNumerator s : ℝ) ^ k.val *
       (Physical.K ^ k.val) i j / (numeratorScale : ℝ) =
       ((taylorCoeff k : ℝ) / (numeratorScale : ℝ)) *
        (timeNumerator s : ℝ) ^ k.val * (Physical.K ^ k.val) i j by ring, hc]
  ring

private noncomputable def exactPower (s : Fin 17) (k : Fin 9) : RM 8 :=
  NormedSpace.exp (((2 : ℝ)^k.val * (sampleTime s / 256)) • Physical.K)

private theorem exactPower_step (s : Fin 17) (k : Fin 8) :
    exactPower s k.succ = exactPower s k.castSucc * exactPower s k.castSucc := by
  rw [exactPower, exactPower]
  simp only [Fin.val_succ, Fin.val_castSucc, pow_succ']
  rw [show 2 * (2 : ℝ)^k.val * (sampleTime s / 256) =
      (2 : ℝ)^k.val * (sampleTime s / 256) + (2 : ℝ)^k.val * (sampleTime s / 256) by ring,
    add_smul, ← two_nsmul, Matrix.exp_nsmul, pow_two]

private theorem exactPower_final (s : Fin 17) : exactPower s 8 = Physical.E (sampleTime s) := by
  unfold exactPower Physical.E
  norm_num
  rw [show (256 : ℝ) * (sampleTime s / 256) = sampleTime s by ring]

private theorem analytic_start (s : Fin 17) :
    ‖exactPower s 0 - scaled scale (center s 0)‖ ≤ (centerError s 0 : ℝ) / scale := by
  have ht := tail12 ((sampleTime s / 256) • Physical.K) (77 / 100)
    (by norm_num) (by norm_num) (scaled_generator s)
  rw [← taylor_eq] at ht
  have hr := round_matrix numeratorScale_pos (initial_rounding s)
  have hzero : exactPower s 0 = NormedSpace.exp ((sampleTime s / 256) • Physical.K) := by
    simp [exactPower]
  rw [hzero, error_zero]
  calc
    _ ≤ ‖NormedSpace.exp ((sampleTime s / 256) • Physical.K) -
          scaled numeratorScale (taylorNumerator s)‖ +
        ‖scaled numeratorScale (taylorNumerator s) - scaled scale (center s 0)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      apply (add_le_add ht hr).trans
      norm_num [scale, Nat.factorial]

private theorem analytic_step (s : Fin 17) (k : Fin 8)
    (h : ‖exactPower s k.castSucc - scaled scale (center s k.castSucc)‖ ≤
      (centerError s k.castSucc : ℝ) / scale) :
    ‖exactPower s k.succ - scaled scale (center s k.succ)‖ ≤ (centerError s k.succ : ℝ) / scale := by
  rw [exactPower_step]
  let X := exactPower s k.castSucc
  let Y := scaled scale (center s k.castSucc)
  let e : ℝ := (centerError s k.castSucc : ℝ) / scale
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hr := square_round_matrix (fun i j => (center_step s k i j).trans
    (congrArg (fun x : ℤ => x / scale) (dot_eq _ _ _ _)))
  have hy := scaled_norm scale_pos (centerNorm s k) (center_norm s k)
  have hc : (↑(centerError s k.castSucc) : ℝ) *
      (2 * ↑(centerNorm s k) + ↑(centerError s k.castSucc)) + 8 * (scale : ℝ) ≤
      (↑(centerError s k.succ) : ℝ) * (scale : ℝ) := by
    unfold scale
    exact_mod_cast error_step s k
  calc
    _ ≤ ‖X * X - Y * Y‖ + ‖Y * Y - scaled scale (center s k.succ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ e * (2 * ‖Y‖ + e) + 8 / (scale : ℝ) :=
      add_le_add (square_error X Y e h) hr
    _ ≤ e * (2 * ((centerNorm s k : ℝ) / scale) + e) + 8 / (scale : ℝ) := by
      dsimp [Y]
      gcongr
    _ ≤ _ := by
      dsimp [e]
      field_simp
      nlinarith

private theorem analytic_all (s : Fin 17) (k : Fin 9) :
    ‖exactPower s k - scaled scale (center s k)‖ ≤ (centerError s k : ℝ) / scale := by
  induction k using Fin.induction with
  | zero => exact analytic_start s
  | succ k ih => exact analytic_step s k ih

private theorem amplitude_bound (s : Fin 17) :
    ‖Physical.E (sampleTime s) - scaled scale (center s 8)‖ ≤ (43 : ℝ) / 10000000 := by
  have h := analytic_all s 8
  rw [exactPower_final] at h
  refine h.trans ?_
  have h' : (centerError s 8 : ℝ) ≤ 4300000 := by exact_mod_cast error_final s
  norm_num [scale]
  linarith

/-- A constant normalizing coordinate followed by the sixteen physical coordinates. -/
noncomputable def column (t : ℝ) : Fin 17 → ℝ :=
  Fin.cases 1 (fun k => Physical.mixingMatrix t (Physical.coord k).1 (Physical.coord k).2)

noncomputable def exactB : RM 17 := Matrix.of fun r s => column (sampleTime s) r
private noncomputable def approxB : RM 17 := scaled scale approximateZ
private noncomputable def approxR : RM 17 := scaled scale inverseZ
noncomputable def target : Fin 17 → ℝ := fun i => if i = 0 then 1 else 1/8
private noncomputable def approxWeight : Fin 17 → ℝ := approxR *ᵥ target

private theorem amplitude_le_one (t : ℝ) (i j : Fin 8) : |Physical.E t i j| ≤ 1 := by
  have h := Finset.single_le_sum
    (f := fun j => (Physical.E t i j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have hr := Physical.rowSum t i
  simp only [Physical.physical] at hr
  rw [hr] at h
  rw [abs_le]
  constructor <;> nlinarith

private theorem mixing_round (s : Fin 17) (i j : Fin 8) :
    |Physical.mixingMatrix (sampleTime s) i j - (((center s 8 i j)^2 / scale : ℤ) : ℝ) / scale| ≤
      (9 : ℝ) / 1000000 := by
  let x := Physical.E (sampleTime s) i j
  let z := center s 8 i j
  let y : ℝ := (z : ℝ) / scale
  have hx : |x| ≤ 1 := amplitude_le_one _ _ _
  have hxy : |x - y| ≤ (43 : ℝ) / 10000000 :=
    (by simpa only [Matrix.sub_apply, scaled_apply] using
      (entry_bound (A := Physical.E (sampleTime s) - scaled scale (center s 8)) i j).trans (amplitude_bound s))
  have hxy' : |y - x| ≤ (43 : ℝ) / 10000000 := by rwa [abs_sub_comm]
  have hy : |y| ≤ (1 : ℝ) + 43 / 10000000 :=
    (calc |y| = |(y - x) + x| := by rw [sub_add_cancel]
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ ≤ _ := by linarith)
  have hs : |x + y| ≤ (2 : ℝ) + 43 / 10000000 :=
    (abs_add_le x y).trans (by linarith)
  have hdiff : |x^2 - y^2| ≤ (43 : ℝ) / 10000000 * (2 + 43 / 10000000) := by
    rw [show x^2 - y^2 = (x-y)*(x+y) by ring, abs_mul]
    gcongr
  have hr := scaled_square_entry (x := z ^ 2) (y := z^2 / scale) rfl
  push_cast at hr
  rw [← pow_two (scale : ℝ), ← div_pow] at hr
  change |y ^ 2 - ((z ^ 2 / scale : ℤ) : ℝ) / scale| ≤ 1 / (scale : ℝ) at hr
  rw [Physical.physical]
  change |x^2 - ((z ^ 2 / scale : ℤ) : ℝ) / scale| ≤ _
  calc
    _ ≤ |x^2 - y^2| + |y^2 - ((z^2 / scale : ℤ) : ℝ) / scale| := abs_sub_le _ _ _
    _ ≤ _ := by
      apply (add_le_add hdiff hr).trans
      norm_num [scale]

private theorem approxB_error : ‖exactB - approxB‖ ≤ 17 * ((9 : ℝ) / 1000000) := by
  apply entrywise_norm (by norm_num)
  intro r s
  rw [Matrix.sub_apply, approxB, scaled_apply]
  refine Fin.cases ?_ (fun k => ?_) r
  · norm_num [exactB, approximateZ, column, scale]
  · simpa [exactB, approximateZ, column] using
      mixing_round s (Physical.coord k).1 (Physical.coord k).2

private theorem approxR_norm : ‖approxR‖ ≤ 138 := by
  change ‖scaled scale inverseZ‖ ≤ 138
  have h := scaled_norm (A := inverseZ) scale_pos (138 * 1000000000000) integer_inverse_norm
  refine h.trans ?_
  norm_num [scale]

private theorem approximate_residual : ‖1 - approxR * approxB‖ ≤ (1 : ℝ) / 10000000000 := by
  rw [approxR, approxB, scaled_residual scale_pos]
  have hz : (Matrix.of fun i j => (if i = j then scale * scale else 0) -
      (inverseZ * approximateZ) i j) = residualZ := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, residualZ, dot_eq]
  rw [hz]
  have h := scaled_norm (A := residualZ) (mul_pos scale_pos scale_pos)
    100000000000000 integer_residual_norm
  norm_num [scale] at h
  exact h

private theorem physical_residual : ‖1 - approxR * exactB‖ < (1 : ℝ) / 40 := by
  have he : (1 : RM 17) - approxR * exactB =
      (1 - approxR * approxB) - approxR * (exactB - approxB) := by noncomm_ring
  rw [he]
  calc
    _ ≤ ‖1 - approxR * approxB‖ + ‖approxR * (exactB - approxB)‖ := norm_sub_le _ _
    _ ≤ (1 : ℝ) / 10000000000 + 138 * (17 * (9 / 1000000)) := by
      apply add_le_add approximate_residual
      apply (Matrix.linfty_opNorm_mul _ _).trans
      exact mul_le_mul approxR_norm approxB_error (norm_nonneg _) (by norm_num)
    _ < _ := by norm_num

private theorem approxWeight_eq (i : Fin 17) :
    approxWeight i = (weightZ i : ℝ) / (8 * (scale : ℝ)) := by
  have hs : (scale : ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  unfold approxWeight approxR
  change (∑ j, scaled scale inverseZ i j * target j) = _
  simp only [scaled_apply, weightZ, List.sum_ofFn, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0 <;> simp [target, hj] <;> field_simp

private theorem approxWeight_bounds (i : Fin 17) :
    (24 : ℝ) / 1000 ≤ approxWeight i ∧ approxWeight i ≤ (133 : ℝ) / 1000 := by
  have hlo : (192000000000 : ℝ) ≤ (weightZ i : ℝ) := by exact_mod_cast (integer_weight_bounds i).1
  have hhi : (weightZ i : ℝ) ≤ 1064000000000 := by exact_mod_cast (integer_weight_bounds i).2
  rw [approxWeight_eq]
  norm_num [scale]
  constructor <;> linarith

private theorem approxWeight_norm : ‖approxWeight‖ ≤ (133 : ℝ) / 1000 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact (approxWeight_bounds i).2
  · have h := (approxWeight_bounds i).1
    linarith

/-- The physical sample matrix is invertible because its preconditioned residual is small. -/
theorem exactB_isUnit : IsUnit exactB := by
  let D : RM 17 := 1 - approxR * exactB
  have hD : ‖D‖ < 1 := physical_residual.trans (by norm_num)
  have hu : IsUnit (1 - D) := ⟨Units.oneSub D hD, rfl⟩
  change IsUnit ((1 : RM 17) - (1 - approxR * exactB)) at hu
  rw [sub_sub_cancel] at hu
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hu)

private theorem exactWeight_error {w : Fin 17 → ℝ} (hw : exactB *ᵥ w = target) :
    ‖w - approxWeight‖ < (1 : ℝ) / 250 := by
  let D : RM 17 := 1 - approxR * exactB
  have hD : ‖D‖ ≤ (1 : ℝ) / 40 := physical_residual.le
  have he : w - approxWeight = D *ᵥ w := by
    simp only [D, sub_mulVec, one_mulVec, ← mulVec_mulVec, hw, approxWeight]
  have h := Matrix.linfty_opNorm_mulVec D w
  rw [← he] at h
  have hw' : ‖w‖ ≤ ‖w - approxWeight‖ + ‖approxWeight‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w - approxWeight) approxWeight
  have hbound : ‖w - approxWeight‖ ≤
      (1 / 40 : ℝ) * (‖w - approxWeight‖ + 133 / 1000) := by
    apply h.trans
    exact mul_le_mul hD (hw'.trans (add_le_add le_rfl approxWeight_norm)) (norm_nonneg _) (by norm_num)
  linarith

theorem sampleTime_pos (s : Fin 17) : 0 < sampleTime s := by
  have h : (0 : ℝ) < timeNumerator s := by exact_mod_cast (time_input s).1
  unfold sampleTime
  positivity

/-- The exact physical sample system has a strictly positive solution. -/
theorem positive_starting_weights :
    ∃ w : Fin 17 → ℝ, (∀ s, 0 < w s) ∧ exactB *ᵥ w = target ∧
      ‖w - approxWeight‖ < (1 : ℝ) / 250 := by
  obtain ⟨U, hU⟩ := exactB_isUnit
  let w : Fin 17 → ℝ := (↑U⁻¹ : RM 17) *ᵥ target
  have hw : exactB *ᵥ w = target := by
    rw [← hU]
    simp [w, mulVec_mulVec]
  have he := exactWeight_error hw
  refine ⟨w, fun s => ?_, hw, he⟩
  have h := (norm_le_pi_norm (w - approxWeight) s).trans_lt he
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h
  have hs := (approxWeight_bounds s).1
  linarith

end D5.S3.Quantum.Walks.VirenP8.Certificate
