/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedCertificates/DimensionThree
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational certificate for the three-dimensional witness. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.LastBlock

/-! Omega original.

# A finite certificate in dimension 3

There are 12 early labels and 22 fresh prefixes. The final simplex has
2 vertices in 1 orthonormal coordinates; the axial part has 2.
All decimal thresholds and all upper bounds for square roots are rational.
-/

open scoped BigOperators
namespace SimpleGraph.PinnedSimplex.LastBlock.DimensionThree

def earlySizes : Fin 3 → ℕ := ![3, 2, 2]

def branches : List (List ℕ) :=
  [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3],
    [4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9],
    [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
  ]

def siteRows : List (List ℤ) :=
  [
    [179405, -84820, -5249],
    [1195418, -587217, 0],
    [161657, -76073, -5165],
    [161657, -76073, -5165],
    [87190, -39392, -5136],
    [87190, -39392, -5136],
    [87190, -39392, -5136],
    [87190, -39392, -5136],
    [17747, 946364, -722802],
    [-493130, 252043, -942814],
    [-39594, 2293, -5538],
    [-738133, -574416, -722796],
    [306206, -147615, -3543],
    [1114277, -547388, 3],
    [154230, -72479, -3674],
    [154230, -72479, -3674],
    [87339, -39480, -3498],
    [87339, -39480, -3498],
    [87339, -39480, -3498],
    [87339, -39480, -3498],
    [54558, 1004787, -561374],
    [-1337405, 671674, -1414214],
    [-398765, 82489, -11541],
    [-762473, -639044, -561373],
    [185261, -87849, -4006],
    [1225793, -602572, -3],
    [160473, -75531, -3982],
    [160473, -75531, -3982],
    [87382, -39504, -3890],
    [87382, -39504, -3890],
    [87382, -39504, -3890],
    [87382, -39504, -3890],
    [348586, 950648, -822457],
    [-1043379, 617543, -1153131],
    [-274941, 58035, -10311],
    [-908996, -727970, -806840],
    [212911, -101461, -5491],
    [1198145, -588962, -107],
    [160114, -75358, -5502],
    [160114, -75358, -5502],
    [87434, -39532, -5376],
    [87434, -39532, -5376],
    [87434, -39532, -5376],
    [87434, -39532, -5376],
    [-173390, 1797505, -1414214],
    [-834787, 436071, -1414214],
    [-186897, 35688, -11722],
    [-1532013, -935974, -1414214]
  ]

def spokeRows : List (List ℤ) :=
  [
    [0, 0, 0],
    [120375, -59830, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, -1, 0],
    [-95250, 47342, -204699],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [0, 0, 0],
    [34982, 101901, -207360],
    [0, 0, 0],
    [0, 0, 0],
    [-60107, -89412, -207359]
  ]

def spokeRoots : List (List ℤ) :=
  [
    [0, 1344238429, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 10000, 1796236838, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1819522985, 0, 0, 1819511876]
  ]

def gainRows (u v : ℕ) : Axis 2 :=
  match u, v with
  | 1, 4 => ![-5162, 2533]
  | 1, 5 => ![7338, -3615]
  | 1, 10 => ![-31076, 15375]
  | 1, 11 => ![25790, -12799]
  | 1, 12 => ![6881, -3395]
  | 1, 13 => ![6881, -3395]
  | 2, 6 => ![43, -24]
  | 2, 7 => ![43, -24]
  | 2, 14 => ![95, -52]
  | 2, 15 => ![95, -52]
  | 2, 16 => ![95, -52]
  | 2, 17 => ![95, -52]
  | 3, 8 => ![29189, -46537]
  | 3, 9 => ![-102346, 109698]
  | 3, 18 => ![-919003, 394251]
  | 3, 19 => ![242825, -128661]
  | 3, 20 => ![61880, 9057]
  | 3, 21 => ![-869161, 494529]
  | 4, 10 => ![3720, -1815]
  | 4, 11 => ![1405, -722]
  | 5, 12 => ![-358, 173]
  | 5, 13 => ![-358, 173]
  | 6, 14 => ![52, -28]
  | 6, 15 => ![52, -28]
  | 7, 16 => ![52, -28]
  | 7, 17 => ![52, -28]
  | 8, 18 => ![-470605, 422043]
  | 8, 19 => ![152893, -85117]
  | 9, 20 => ![81374, -42988]
  | 9, 21 => ![-473161, 48890]
  | _, _ => 0

def flowRows (u v : ℕ) : Axis 2 :=
  match u, v with
  | 0, 18 => ![35082, -80426]
  | 0, 21 => ![85293, 20596]
  | 3, 18 => ![-70064, -21475]
  | 3, 21 => ![-25186, 68816]
  | _, _ => 0

def freshRoot (u v : ℕ) : ℚ :=
  match u, v with
  | 0, 18 => 877444483
  | 0, 21 => 877444646
  | 3, 18 => 732812372
  | 3, 21 => 732801232
  | _, _ => 0

def code (p : Fresh (sizes earlySizes 1)) : ℕ :=
  nodeCode earlySizes 1 branches p

def data : Data earlySizes 2 1 where
  site := fun s x => (99998 / 100000000000 : ℚ) •
    lookupRow 2 siteRows (s.val * 12 + labelCode earlySizes x)
  gain := fun p r i => (99998 / 100000000000 : ℚ) * gainRows (code p) (code r) i
  spoke := fun s x => (1 / 1000000 : ℚ) •
    lookupRow 2 spokeRows (s.val * 12 + labelCode earlySizes x)
  flow := fun p r i => flowRows (code p) (code r) i / 1000000
  spokeCap := fun s x => lookup spokeRoots s.val (labelCode earlySizes x) / 10000000000
  freshCap := fun p r => freshRoot (code p) (code r) / 10000000000
  length := 1000000000000
  correction := 1 / 100000
  threshold := (1551 / 1250)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Check the finite sum of rational flow coordinates at every fresh prefix.
private theorem balance_coordinates :
    ∀ p k,
      (∑ r, data.flow p r k) - (∑ r, data.flow r p k) -
        (∑ s, ∑ x, if Data.branchMatches p s x then (data.spoke s x).1 k else 0) = 0 := by
  decide +kernel

private theorem balance (p : Fresh (sizes earlySizes 1)) : data.freshDivergence p = 0 := by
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
    data.numerator = (31022638880763081 / 25000000000000000) ∧
    data.massCap = (10000022861 / 10000000000) ∧
    data.energy = (349641321141 / 250000000000) := by decide +kernel

@[simp] theorem threshold_eq : (data.threshold : ℝ) = (1551 / 1250 : ℝ) := by
  change ((1551 / 1250 : ℚ) : ℝ) = _
  norm_num

theorem corrected_comparison :
    ((1551 / 1250) : ℝ) < ((data.numerator : ℝ) - data.correction) /
      ((data.massCap : ℝ) + data.correction) :=
  threshold_eq ▸ certificate.corrected_ratio

end SimpleGraph.PinnedSimplex.LastBlock.DimensionThree
