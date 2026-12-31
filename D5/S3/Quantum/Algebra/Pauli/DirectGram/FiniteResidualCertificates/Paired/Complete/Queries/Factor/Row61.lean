/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row61
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row61.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row61_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow61 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, (-3896540), (-3289076),
    (-1374414), (-886190), (-7867511),
    4202660, 2712031, (-2717498),
    (-839155), (-174883), (-103893),
    (-2294695), 957067, 571373,
    (-2800307), (-378751), (-73492),
    (-43496), (-1324005), 589204,
    350714, 1071646, (-2778717),
    (-629820), (-376084), 5933146,
    (-755314), (-455163), 50895,
    27067, 18598, 1246268,
    (-1902275), (-374063), (-221533),
    3785932, (-279729), (-166861),
    (-54677), (-27742), (-18785),
    (-4564993), (-6589352), (-1250726),
    (-739454), 12833246, 0,
    0, 0, 0,
    0]

def fullFactorRow61List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, (-3896540), (-3289076),
    (-1374414), (-886190), (-7867511),
    4202660, 2712031, (-2717498),
    (-839155), (-174883), (-103893),
    (-2294695), 957067, 571373,
    (-2800307), (-378751), (-73492),
    (-43496), (-1324005), 589204,
    350714, 1071646, (-2778717),
    (-629820), (-376084), 5933146,
    (-755314), (-455163), 50895,
    27067, 18598, 1246268,
    (-1902275), (-374063), (-221533),
    3785932, (-279729), (-166861),
    (-54677), (-27742), (-18785),
    (-4564993), (-6589352), (-1250726),
    (-739454), 12833246, 0,
    0, 0, 0,
    0]

theorem full_factor_row61_slice :
    (completeFactorFlat.drop 4087).take 67 = fullFactorRow61List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row61_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 61 j = fullFactorRow61 j := by
  change IntegerResidualGenerated.H0.factorNumerators[4087 + j.val]! = fullFactorRow61 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow61List
    4087 67 j (fullFactorRow61 j) complete_factor_actual_toList full_factor_row61_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow61 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), (-2738212), (-2368052),
    (-1382021), (-981235), 1157484,
    458811, 162059, 101360,
    1761134, 240148, 78241,
    48373, (-722772), 1847261,
    1042946, 731438, (-3808417),
    1422323, 1039872, (-939599),
    1644341, 593612, 372552,
    (-1832147), 420930, 269493,
    (-1531940), 1473815, 488438,
    302675, (-1212268), 261419,
    164857, 1523263, 541114,
    261379, 174514, 258475,
    (-1949289), (-1331720), 270647,
    181304, 136624, 2385371,
    620774, 255134, 163939,
    (-717322), (-1378559), (-902297),
    116108, 68642, 48979,
    (-1426754), (-2244406), (-892404),
    (-569677), 6228578, 0,
    0, 0, 0,
    0]

def fullFactorRow61List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), (-2738212), (-2368052),
    (-1382021), (-981235), 1157484,
    458811, 162059, 101360,
    1761134, 240148, 78241,
    48373, (-722772), 1847261,
    1042946, 731438, (-3808417),
    1422323, 1039872, (-939599),
    1644341, 593612, 372552,
    (-1832147), 420930, 269493,
    (-1531940), 1473815, 488438,
    302675, (-1212268), 261419,
    164857, 1523263, 541114,
    261379, 174514, 258475,
    (-1949289), (-1331720), 270647,
    181304, 136624, 2385371,
    620774, 255134, 163939,
    (-717322), (-1378559), (-902297),
    116108, 68642, 48979,
    (-1426754), (-2244406), (-892404),
    (-569677), 6228578, 0,
    0, 0, 0,
    0]

theorem full_factor_row61_slice :
    (completeFactorFlat.drop 4087).take 67 = fullFactorRow61List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row61_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 61 j = fullFactorRow61 j := by
  change IntegerResidualGenerated.K0.factorNumerators[4087 + j.val]! = fullFactorRow61 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow61List
    4087 67 j (fullFactorRow61 j) complete_factor_actual_toList full_factor_row61_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
