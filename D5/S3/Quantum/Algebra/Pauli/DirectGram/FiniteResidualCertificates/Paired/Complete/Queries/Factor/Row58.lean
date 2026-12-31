/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row58
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row58.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row58_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow58 : Index → Int :=
  ![2872310, (-2507452), 2817321,
    2690212, (-4106252), (-3853556),
    2821779, 1842248, (-3741779),
    (-848521), 601783, 356846,
    (-3635006), (-392567), 380422,
    224946, (-3896540), (-7541193),
    4347577, 2803217, (-3664762),
    (-1537439), (-992129), (-2717498),
    (-1797800), 1095504, 650807,
    (-1497525), (-338349), (-201996),
    (-2800307), (-1031192), 670780,
    396998, (-813254), (-175274),
    (-104329), 1071646, 6591163,
    (-765833), (-457302), 14260,
    3652, 2201, 50895,
    27067, 18598, 1246268,
    4259144, (-280799), (-166299),
    (-13806), (-3080), (-1837),
    (-54677), (-27742), (-18785),
    (-4564993), 14499064, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow58List : List Int :=
  [2872310, (-2507452), 2817321,
    2690212, (-4106252), (-3853556),
    2821779, 1842248, (-3741779),
    (-848521), 601783, 356846,
    (-3635006), (-392567), 380422,
    224946, (-3896540), (-7541193),
    4347577, 2803217, (-3664762),
    (-1537439), (-992129), (-2717498),
    (-1797800), 1095504, 650807,
    (-1497525), (-338349), (-201996),
    (-2800307), (-1031192), 670780,
    396998, (-813254), (-175274),
    (-104329), 1071646, 6591163,
    (-765833), (-457302), 14260,
    3652, 2201, 50895,
    27067, 18598, 1246268,
    4259144, (-280799), (-166299),
    (-13806), (-3080), (-1837),
    (-54677), (-27742), (-18785),
    (-4564993), 14499064, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row58_slice :
    (completeFactorFlat.drop 3886).take 67 = fullFactorRow58List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row58_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 58 j = fullFactorRow58 j := by
  change IntegerResidualGenerated.H0.factorNumerators[3886 + j.val]! = fullFactorRow58 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow58List
    3886 67 j (fullFactorRow58 j) complete_factor_actual_toList full_factor_row58_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow58 : Index → Int :=
  ![5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, (-722772), (-4374827),
    1237435, 867837, 872237,
    547026, 399935, (-939599),
    (-2414114), 272557, 171058,
    841177, 339523, 217374,
    (-1531940), (-1774248), 115045,
    71291, 869100, 322998,
    203689, 1523263, 28338,
    (-2037994), (-1360702), 135910,
    70994, 48502, 270647,
    181304, 136624, 2385371,
    (-919168), (-1422161), (-913827),
    55478, 24789, 16225,
    116108, 68642, 48979,
    (-1426754), 6704734, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow58List : List Int :=
  [5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, (-722772), (-4374827),
    1237435, 867837, 872237,
    547026, 399935, (-939599),
    (-2414114), 272557, 171058,
    841177, 339523, 217374,
    (-1531940), (-1774248), 115045,
    71291, 869100, 322998,
    203689, 1523263, 28338,
    (-2037994), (-1360702), 135910,
    70994, 48502, 270647,
    181304, 136624, 2385371,
    (-919168), (-1422161), (-913827),
    55478, 24789, 16225,
    116108, 68642, 48979,
    (-1426754), 6704734, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row58_slice :
    (completeFactorFlat.drop 3886).take 67 = fullFactorRow58List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row58_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 58 j = fullFactorRow58 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3886 + j.val]! = fullFactorRow58 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow58List
    3886 67 j (fullFactorRow58 j) complete_factor_actual_toList full_factor_row58_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
