/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedCertificates/DimensionEleven
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational certificate for the eleven-dimensional witness. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.LastBlock

/-! Omega original.

# A finite certificate in dimension 11

There are 12 early labels and 16 fresh prefixes. The final simplex has
8 vertices in 7 orthonormal coordinates; the axial part has 4.
All decimal thresholds and all upper bounds for square roots are rational.
-/

open scoped BigOperators
namespace SimpleGraph.PinnedSimplex.LastBlock.DimensionEleven

def earlySizes : Fin 2 → ℕ := ![3, 4]

def branches : List (List ℕ) :=
  [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3],
    [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  ]

def siteRows : List (List ℤ) :=
  [
    [-612114, 623456, -215556, -55035, -816909],
    [-476506, 573465, 357632, -245517, -609904],
    [-88921, 87805, -41070, -3677, -219094],
    [-520926, 475320, -64108, 680135, -9],
    [-289956, -899820, -483469, -454412, -822939],
    [271365, -167328, 828143, -461637, -819850],
    [19920, -191316, 22633, -154248, -238244],
    [-48914, -693918, 292721, -606118, -847390],
    [882149, 213320, -627601, -345816, -822978],
    [771433, -51632, -375792, 406473, -850988],
    [199792, -47856, -125875, 62865, -239369],
    [262756, -348424, -41922, 904230, -819984],
    [-1185056, 1213124, -323817, -43533, -1414214],
    [-1038734, 1232289, 818135, -311086, -805539],
    [-581529, 605798, 55611, 147527, -243152],
    [-1031136, 966699, 85970, 1369852, -2],
    [-434143, -1060518, -355361, -519138, -773013],
    [342734, -299908, 908121, -682391, -772882],
    [-70737, -513827, 239319, -460275, -249868],
    [-231728, -1232665, 656288, -1118975, -1414214],
    [1045832, 327620, -667005, -226258, -772990],
    [1380190, 43989, -695915, 896597, -1414214],
    [567515, -6840, -296678, 338535, -250796],
    [440165, -431184, -123197, 1025451, -772894],
    [-807735, 825795, -248308, -51210, -1414214],
    [-735791, 920848, 838541, -367064, -1414214],
    [-258309, 266033, -7798, 48560, -265689],
    [-704054, 651590, -13036, 926925, 2218],
    [-609569, -1546697, -653113, -834825, -1414214],
    [314638, -327632, 1548304, -842015, -1414214],
    [-12347, -300518, 97366, -258289, -281123],
    [-106061, -863166, 406830, -767616, -1414214],
    [1546301, 467658, -1057334, -406478, -1414214],
    [963758, -21603, -475932, 560344, -1414214],
    [324659, -32425, -183927, 158079, -282320],
    [511980, -458398, -75480, 1688893, -1414214]
  ]

def spokeRows : List (List ℤ) :=
  [
    [0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [-24221, 24232, -12173, -2474, -102872],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [-961, 465, 1302, 7406, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [-6858, -20814, 14798, -19819, -93294],
    [0, 0, -1, 0, 0],
    [24069, 3524, -11499, 19141, -93221],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [-1511, 3095, 9397, -2953, -29455],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [-16270, -22668, -23554, -4771, -103962],
    [11118, 9282, 30109, -6940, -96329],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [20601, 15024, -16396, -21060, -104214],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0],
    [-5967, -12140, 8017, 31471, -99314]
  ]

def spokeRoots : List (List ℤ) :=
  [
    [10000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1028978455, 0, 0, 75949843, 0, 0, 0, 933157407, 10000, 932428320, 0, 0],
    [0, 294624059, 0, 0, 1039864883, 963527252, 0, 0, 1042375282, 0, 0, 993380219]
  ]

def gainRows (u v : ℕ) : Axis 4 :=
  match u, v with
  | 1, 4 => ![187801, -192717, 38220, -3834]
  | 1, 5 => ![393601, -527335, -730035, 184510]
  | 1, 6 => ![151215, -159210, -35806, -51274]
  | 1, 7 => ![155852, -148639, -54006, -235302]
  | 2, 8 => ![-26881, -590988, 370875, -715865]
  | 2, 9 => ![-420086, -644443, 467309, -435709]
  | 2, 10 => ![26157, 97116, -64175, 91874]
  | 2, 11 => ![62322, 185334, -124110, 175969]
  | 3, 12 => ![715925, -61303, -407771, 563397]
  | 3, 13 => ![-208691, -32382, 110277, -167711]
  | 3, 14 => ![-110278, -11362, 51129, -81606]
  | 3, 15 => ![690559, 299808, -328655, 570289]
  | _, _ => 0

def flowRows (u v : ℕ) : Axis 4 :=
  match u, v with
  | 0, 1 => ![26693, -27792, 1474, -1979]
  | 0, 8 => ![12582, 26926, 5633, 16836]
  | 0, 9 => ![-572, 7274, -26986, 14694]
  | 0, 12 => ![-27840, -9807, 17869, 943]
  | 0, 15 => ![-10863, 3399, 2010, -30495]
  | 1, 5 => ![1511, -3095, -9397, 2953]
  | 2, 8 => ![3688, -4258, 17921, -12065]
  | 2, 9 => ![-10546, -16556, -3123, -7754]
  | 3, 12 => ![7239, -5217, -1473, 20117]
  | 3, 15 => ![16830, 8741, -10027, -976]
  | _, _ => 0

def freshRoot (u v : ℕ) : ℚ :=
  match u, v with
  | 0, 1 => 386134774
  | 0, 8 => 346193268
  | 0, 9 => 315815784
  | 0, 12 => 345171445
  | 0, 15 => 326120085
  | 1, 5 => 104348438
  | 2, 8 => 223261814
  | 2, 9 => 213353439
  | 3, 12 => 220563739
  | 3, 15 => 214743402
  | _, _ => 0

def code (p : Fresh (sizes earlySizes 7)) : ℕ :=
  nodeCode earlySizes 7 branches p

def data : Data earlySizes 4 7 where
  site := fun s x => (99998 / 100000000000 : ℚ) •
    lookupRow 4 siteRows (s.val * 12 + labelCode earlySizes x)
  gain := fun p r i => (99998 / 100000000000 : ℚ) * gainRows (code p) (code r) i
  spoke := fun s x => (1 / 1000000 : ℚ) •
    lookupRow 4 spokeRows (s.val * 12 + labelCode earlySizes x)
  flow := fun p r i => flowRows (code p) (code r) i / 1000000
  spokeCap := fun s x => lookup spokeRoots s.val (labelCode earlySizes x) / 10000000000
  freshCap := fun p r => freshRoot (code p) (code r) / 10000000000
  length := 1000000000000
  correction := 1 / 100000
  threshold := (2829 / 2000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Check the finite sum of rational flow coordinates at every fresh prefix.
private theorem balance_coordinates :
    ∀ p k,
      (∑ r, data.flow p r k) - (∑ r, data.flow r p k) -
        (∑ s, ∑ x, if Data.branchMatches p s x then (data.spoke s x).1 k else 0) = 0 := by
  decide +kernel

private theorem balance (p : Fresh (sizes earlySizes 7)) : data.freshDivergence p = 0 := by
  funext k
  rw [Pi.zero_apply, Data.freshDivergence_apply]
  exact balance_coordinates p k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The triangle check enumerates the finite equality patterns.
/-- Every local rational condition, including all old-clique triangles. -/
theorem certificate : data.Certificate := by
  constructor <;> first | exact balance | decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Reduce the finite exact rational sums in the kernel.
/-- Exact totals for pairing, mass upper bound and old-divergence energy. -/
theorem totals :
    data.numerator = (282906487834928443 / 200000000000000000) ∧
    data.massCap = (2500002977 / 2500000000) ∧
    data.energy = (334782321099 / 400000000000) := by decide +kernel

@[simp] theorem threshold_eq : (data.threshold : ℝ) = (2829 / 2000 : ℝ) := by
  change ((2829 / 2000 : ℚ) : ℝ) = _
  norm_num

theorem corrected_comparison :
    ((2829 / 2000) : ℝ) < ((data.numerator : ℝ) - data.correction) /
      ((data.massCap : ℝ) + data.correction) :=
  threshold_eq ▸ certificate.corrected_ratio

end SimpleGraph.PinnedSimplex.LastBlock.DimensionEleven
