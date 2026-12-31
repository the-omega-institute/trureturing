/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Correspondence/Factor064Leaves00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite completeFactor064_segment00 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Correspondence/Factor064Leaves00.completeFactor064_segment00
   digest: Exact completeFactor064_segment00 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.ArraySizes

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def completeFactor064Leaf00 : List Int :=
  [5868668, (-596113), (-794871), (-1198484),
    (-473589), 2132010, 1244265, 883428,
    (-864248), 1796836, 634669, 396954,
    (-1539210), 1540593, 501932, 310322,
    (-2275060), (-1812422), (-1023276), (-717643),
    (-2860689), (-1794090), (-1311674), 2080612,
    773069, 279080, 175151, 1241858,
    501249, 320916, 3222881, 434750,
    144081, 89284, 703410, 261419,
    164857, 1523263, 541114, 261379,
    174514, 804315, 420142, 287034,
    945561, (-1590236), (-1198346), 2385371,
    620774, 255134, 163939, 935320,
    417933, 273546, (-104086), (-1183704),
    (-844630), (-1426754), (-2244406), (-892404),
    (-569677), (-3404697), (-1475877), (-959239)]

theorem completeFactor064_segment00 :
    (IntegerResidualData.k0FactorRows064.toList.drop 0).take (64-0) = completeFactor064Leaf00 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor064Leaf01 : List Int :=
  [4909671, 0, 0, 5868668,
    (-596113), (-794871), (-1198484), (-473589),
    2132010, 1244265, 883428, (-864248),
    1796836, 634669, 396954, (-1539210),
    1540593, 501932, 310322, 2151118,
    217465, 122779, 86107, 343242,
    215265, 157382, (-1774824), (-2249721),
    (-812155), (-509711), (-3613952), (-1458692),
    (-933903), 3222881, 434750, 144081,
    89284, 703410, 261419, 164857,
    1523263, 541114, 261379, 174514,
    804315, 420142, 287034, (-1110836),
    1479521, (-1198346), 2385371, 620774,
    255134, 163939, 935320, 417933,
    273546, (-1087283), 479379, (-844630),
    (-1426754), (-2244406), (-892404), (-569677)]

theorem completeFactor064_segment01 :
    (IntegerResidualData.k0FactorRows064.toList.drop 64).take (128-64) = completeFactor064Leaf01 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor064Leaf02 : List Int :=
  [(-3404697), (-1475877), (-959239), 2409807,
    4277582, 0, 5868668, (-596113),
    (-794871), (-1198484), (-473589), 2132010,
    1244265, 883428, (-864248), 1796836,
    634669, 396954, (-1539210), 1540593,
    501932, 310322, 2151118, 217465,
    122779, 86107, 343242, 215265,
    157382, 2914549, 53114, 19174,
    12034, 85323, 34439, 22049,
    (-493034), (-2542512), (-842616), (-522152),
    (-4113688), (-1528835), (-964116), 1523263,
    541114, 261379, 174514, 804315,
    420142, 287034, (-1110836), (-744137),
    1752505, 2385371, 620774, 255134,
    163939, 935320, 417933, 273546,
    (-1087283), (-642790), 728029, (-1426754)]

theorem completeFactor064_segment02 :
    (IntegerResidualData.k0FactorRows064.toList.drop 128).take (192-128) = completeFactor064Leaf02 := by
  rw [List.take_eq_takeTR]
  decide +kernel

def completeFactor064Leaf03 : List Int :=
  [(-2244406), (-892404), (-569677), (-3404697),
    (-1475877), (-959239), 2409807, 1408317,
    4039102]

theorem completeFactor064_segment03 :
    (IntegerResidualData.k0FactorRows064.toList.drop 192).take (201-192) = completeFactor064Leaf03 := by
  rw [List.take_eq_takeTR]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
