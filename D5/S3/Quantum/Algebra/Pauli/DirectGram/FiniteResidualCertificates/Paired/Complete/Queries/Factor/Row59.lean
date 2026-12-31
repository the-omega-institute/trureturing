/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row59
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row59.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row59_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow59 : Index → Int :=
  ![2872310, 2692752, (-2640776),
    2690212, (-4106252), (-506713),
    (-4749271), 1842248, (-3741779),
    (-549241), (-883439), 356846,
    (-3635006), (-225305), (-498064),
    224946, (-3896540), (-2205746),
    (-8420552), 2803217, (-3664762),
    (-1537439), (-992129), (-2717498),
    (-1210529), (-1722450), 650807,
    (-1497525), (-338349), (-201996),
    (-2800307), (-705489), (-1007764),
    396998, (-813254), (-175274),
    (-104329), 1071646, 5616824,
    3532877, (-457302), 14260,
    3652, 2201, 50895,
    27067, 18598, 1246268,
    3835707, 1872568, (-166299),
    (-13806), (-3080), (-1837),
    (-54677), (-27742), (-18785),
    (-4564993), 13490654, 5312733,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow59List : List Int :=
  [2872310, 2692752, (-2640776),
    2690212, (-4106252), (-506713),
    (-4749271), 1842248, (-3741779),
    (-549241), (-883439), 356846,
    (-3635006), (-225305), (-498064),
    224946, (-3896540), (-2205746),
    (-8420552), 2803217, (-3664762),
    (-1537439), (-992129), (-2717498),
    (-1210529), (-1722450), 650807,
    (-1497525), (-338349), (-201996),
    (-2800307), (-705489), (-1007764),
    396998, (-813254), (-175274),
    (-104329), 1071646, 5616824,
    3532877, (-457302), 14260,
    3652, 2201, 50895,
    27067, 18598, 1246268,
    3835707, 1872568, (-166299),
    (-13806), (-3080), (-1837),
    (-54677), (-27742), (-18785),
    (-4564993), 13490654, 5312733,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row59_slice :
    (completeFactorFlat.drop 3953).take 67 = fullFactorRow59List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row59_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 59 j = fullFactorRow59 j := by
  change IntegerResidualGenerated.H0.factorNumerators[3953 + j.val]! = fullFactorRow59 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow59List
    3953 67 j (fullFactorRow59 j) complete_factor_actual_toList full_factor_row59_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow59 : Index → Int :=
  ![5868668, 1526088, (-2527273),
    1141718, (-611834), (-714675),
    (-2779311), 528812, (-678519),
    (-972821), (-993650), 101457,
    (-944341), (-738543), (-635214),
    48373, (-722772), (-1200374),
    (-4385141), 867837, 872237,
    547026, 399935, (-939599),
    (-1683334), (-1751747), 171058,
    841177, 339523, 217374,
    (-1531940), (-1354367), (-1151903),
    71291, 869100, 322998,
    203689, 1523263, (-1578766),
    1289077, (-1360702), 135910,
    70994, 48502, 270647,
    181304, 136624, 2385371,
    (-1653587), 364777, (-913827),
    55478, 24789, 16225,
    116108, 68642, 48979,
    (-1426754), 4874160, 4603914,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow59List : List Int :=
  [5868668, 1526088, (-2527273),
    1141718, (-611834), (-714675),
    (-2779311), 528812, (-678519),
    (-972821), (-993650), 101457,
    (-944341), (-738543), (-635214),
    48373, (-722772), (-1200374),
    (-4385141), 867837, 872237,
    547026, 399935, (-939599),
    (-1683334), (-1751747), 171058,
    841177, 339523, 217374,
    (-1531940), (-1354367), (-1151903),
    71291, 869100, 322998,
    203689, 1523263, (-1578766),
    1289077, (-1360702), 135910,
    70994, 48502, 270647,
    181304, 136624, 2385371,
    (-1653587), 364777, (-913827),
    55478, 24789, 16225,
    116108, 68642, 48979,
    (-1426754), 4874160, 4603914,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row59_slice :
    (completeFactorFlat.drop 3953).take 67 = fullFactorRow59List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row59_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 59 j = fullFactorRow59 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3953 + j.val]! = fullFactorRow59 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow59List
    3953 67 j (fullFactorRow59 j) complete_factor_actual_toList full_factor_row59_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
