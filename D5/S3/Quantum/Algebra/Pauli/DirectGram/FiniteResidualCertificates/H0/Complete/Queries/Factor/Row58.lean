/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row58
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row58_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row58.full_factor_row58_query
   digest: Exact full_factor_row58_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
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
