/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/Factor000Leaves00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Correspondence/Factor000Leaves00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.completeFactor000_segment00
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.QuerySupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.ArraySizes

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def completeFactor000Leaf00 : List Int :=
  [19161925, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment00 :
    (IntegerResidualData.h0FactorRows000.toList.drop 0).take (64-0) = completeFactor000Leaf00 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf01 : List Int :=
  [0, 0, 0, (-9704923),
    17048311, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment01 :
    (IntegerResidualData.h0FactorRows000.toList.drop 64).take (128-64) = completeFactor000Leaf01 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf02 : List Int :=
  [0, 0, 0, 0,
    0, 0, (-9704923), 824535,
    17028360, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment02 :
    (IntegerResidualData.h0FactorRows000.toList.drop 128).take (192-128) = completeFactor000Leaf02 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf03 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, (-9704923), 824535, 785576,
    17010230, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment03 :
    (IntegerResidualData.h0FactorRows000.toList.drop 192).take (256-192) = completeFactor000Leaf03 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf04 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-9704923), 1073181, 1022473, 976343,
    16955662, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment04 :
    (IntegerResidualData.h0FactorRows000.toList.drop 256).take (320-256) = completeFactor000Leaf04 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf05 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 2872310,
    (-2507452), 2817321, 2690212, (-2687248),
    22390213, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment05 :
    (IntegerResidualData.h0FactorRows000.toList.drop 320).take (384-320) = completeFactor000Leaf05 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf06 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 2872310, 2692752,
    (-2640776), 2690212, (-2687248), 15069931,
    16559554, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment06 :
    (IntegerResidualData.h0FactorRows000.toList.drop 384).take (448-384) = completeFactor000Leaf06 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf07 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 2872310, 2692752, 2565520,
    (-2762073), (-2687248), 15069931, 6661783,
    15160457, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment07 :
    (IntegerResidualData.h0FactorRows000.toList.drop 448).take (512-448) = completeFactor000Leaf07 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf08 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-9704923), 1073181, 1022473, 976343,
    643237, 2001730, 884880, 577710,
    16791577, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment08 :
    (IntegerResidualData.h0FactorRows000.toList.drop 512).take (576-512) = completeFactor000Leaf08 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf09 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 2872310,
    (-2507452), 2817321, 2690212, 2541370,
    14428317, (-2877974), (-1878936), (-4314557),
    16232052, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment09 :
    (IntegerResidualData.h0FactorRows000.toList.drop 576).take (640-576) = completeFactor000Leaf09 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf10 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 2872310, 2692752,
    (-2640776), 2690212, 2541370, 7582589,
    12608070, (-1878936), (-4314557), 14965305,
    6286426, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment10 :
    (IntegerResidualData.h0FactorRows000.toList.drop 640).take (704-640) = completeFactor000Leaf10 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf11 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 2872310, 2692752, 2565520,
    (-2762073), 2541370, 7582589, 3351944,
    12298711, (-4314557), 14965305, 3015585,
    5515922, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment11 :
    (IntegerResidualData.h0FactorRows000.toList.drop 704).take (768-704) = completeFactor000Leaf11 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf12 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-9704923), 1073181, 1022473, 976343,
    643237, 2001730, 884880, 577710,
    319748, 1083414, 218313, 129456,
    16751615, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment12 :
    (IntegerResidualData.h0FactorRows000.toList.drop 768).take (832-768) = completeFactor000Leaf12 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf13 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 2872310,
    (-2507452), 2817321, 2690212, 2541370,
    14428317, (-2877974), (-1878936), 965154,
    5787314, (-414462), (-245768), (-4710267),
    15008384, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment13 :
    (IntegerResidualData.h0FactorRows000.toList.drop 832).take (896-832) = completeFactor000Leaf13 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf14 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 2872310, 2692752,
    (-2640776), 2690212, 2541370, 7582589,
    12608070, (-1878936), 965154, 5175159,
    2623455, (-245768), (-4710267), 13958300,
    5515201, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment14 :
    (IntegerResidualData.h0FactorRows000.toList.drop 896).take (960-896) = completeFactor000Leaf14 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf15 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 2872310, 2692752, 2565520,
    (-2762073), 2541370, 7582589, 3351944,
    12298711, 965154, 5175159, 1042821,
    2419803, (-4710267), 13958300, 2657634,
    4832642, 0, 0, 0]

theorem completeFactor000_segment15 :
    (IntegerResidualData.h0FactorRows000.toList.drop 960).take (1024-960) = completeFactor000Leaf15 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf16 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-9704923), 1073181, 1022473, 976343,
    893242, (-3002377), (-1327225), (-866502),
    1325421, (-1743726), (-351370), (-208356),
    1422249, (-1246521), (-237335), (-140338)]

theorem completeFactor000_segment16 :
    (IntegerResidualData.h0FactorRows000.toList.drop 1024).take (1088-1024) = completeFactor000Leaf16 := by
  rw [List.take_eq_takeTR]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def completeFactor000Leaf00 : List Int :=
  [18188476, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment00 :
    (IntegerResidualData.k0FactorRows000.toList.drop 0).take (64-0) = completeFactor000Leaf00 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf01 : List Int :=
  [0, 0, 0, (-13934427),
    10908772, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment01 :
    (IntegerResidualData.k0FactorRows000.toList.drop 64).take (128-64) = completeFactor000Leaf01 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf02 : List Int :=
  [0, 0, 0, 0,
    0, 0, (-13934427), (-3055138),
    10472222, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment02 :
    (IntegerResidualData.k0FactorRows000.toList.drop 128).take (192-128) = completeFactor000Leaf02 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf03 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, (-13934427), (-3055138), (-4073794),
    9647364, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment03 :
    (IntegerResidualData.k0FactorRows000.toList.drop 192).take (256-192) = completeFactor000Leaf03 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf04 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-13934427), 332796, 443759, 669086,
    10874095, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment04 :
    (IntegerResidualData.k0FactorRows000.toList.drop 256).take (320-256) = completeFactor000Leaf04 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf05 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 5868668,
    (-2853536), 757222, 1141718, (-2876457),
    10344573, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment05 :
    (IntegerResidualData.k0FactorRows000.toList.drop 320).take (384-320) = completeFactor000Leaf05 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf06 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 5868668, 1526088,
    (-2527273), 1141718, (-2876457), 5088157,
    9006712, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment06 :
    (IntegerResidualData.k0FactorRows000.toList.drop 384).take (448-384) = completeFactor000Leaf06 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf07 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 5868668, 1526088, 2034922,
    (-1884070), (-2876457), 5088157, 2969504,
    8503111, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment07 :
    (IntegerResidualData.k0FactorRows000.toList.drop 448).take (512-448) = completeFactor000Leaf07 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf08 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-13934427), 332796, 443759, 669086,
    (-3134344), 723245, 422094, 299686,
    10374525, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment08 :
    (IntegerResidualData.k0FactorRows000.toList.drop 512).take (576-512) = completeFactor000Leaf08 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf09 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 5868668,
    (-2853536), 757222, 1141718, 1517134,
    4861319, (-2200522), (-1562370), (-2760851),
    8628122, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment09 :
    (IntegerResidualData.k0FactorRows000.toList.drop 576).take (640-576) = completeFactor000Leaf09 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf10 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 5868668, 1526088,
    (-2527273), 1141718, 1517134, 475194,
    5314970, (-1562370), (-2760851), 6714028,
    5419069, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment10 :
    (IntegerResidualData.k0FactorRows000.toList.drop 640).take (704-640) = completeFactor000Leaf10 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf11 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 5868668, 1526088, 2034922,
    (-1884070), 1517134, 475194, 277329,
    5532901, (-2760851), 6714028, 2371492,
    4872611, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment11 :
    (IntegerResidualData.k0FactorRows000.toList.drop 704).take (768-704) = completeFactor000Leaf11 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf12 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-13934427), 332796, 443759, 669086,
    (-3134344), 723245, 422094, 299686,
    (-4308470), 838974, 296338, 185345,
    9393712, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment12 :
    (IntegerResidualData.k0FactorRows000.toList.drop 768).take (832-768) = completeFactor000Leaf12 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf13 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 5868668,
    (-2853536), 757222, 1141718, 1517134,
    4861319, (-2200522), (-1562370), 1844307,
    2062875, (-657621), (-411309), (-2358595),
    8261068, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment13 :
    (IntegerResidualData.k0FactorRows000.toList.drop 832).take (896-832) = completeFactor000Leaf13 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf14 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 5868668, 1526088,
    (-2527273), 1141718, 1517134, 475194,
    5314970, (-1562370), 1844307, 1192207,
    1807363, (-411309), (-2358595), 6675568,
    4866420, 0, 0, 0,
    0, 0, 0, 0]

theorem completeFactor000_segment14 :
    (IntegerResidualData.k0FactorRows000.toList.drop 896).take (960-896) = completeFactor000Leaf14 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf15 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 5868668, 1526088, 2034922,
    (-1884070), 1517134, 475194, 277329,
    5532901, 1844307, 1192207, 421105,
    1805106, (-2358595), 6675568, 2174928,
    4353358, 0, 0, 0]

theorem completeFactor000_segment15 :
    (IntegerResidualData.k0FactorRows000.toList.drop 960).take (1024-960) = completeFactor000Leaf15 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor000Leaf16 : List Int :=
  [0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    0, 0, 0, 0,
    (-13934427), 332796, 443759, 669086,
    264394, (-569635), (-332445), (-236036),
    417060, (-490719), (-173329), (-108409),
    703326, (-440866), (-143636), (-88804)]

theorem completeFactor000_segment16 :
    (IntegerResidualData.k0FactorRows000.toList.drop 1024).take (1088-1024) = completeFactor000Leaf16 := by
  rw [List.take_eq_takeTR]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
