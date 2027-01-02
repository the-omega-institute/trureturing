/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row49
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row49_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row49.full_factor_row49_query
   digest: Exact full_factor_row49_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow49 : Index → Int :=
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
    27067, 18598, (-4706378),
    13997355, 5726291, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow49List : List Int :=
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
    27067, 18598, (-4706378),
    13997355, 5726291, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row49_slice :
    (completeFactorFlat.drop 3283).take 67 = fullFactorRow49List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row49_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 49 j = fullFactorRow49 j := by
  change IntegerResidualGenerated.H0.factorNumerators[3283 + j.val]! = fullFactorRow49 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow49List
    3283 67 j (fullFactorRow49 j) complete_factor_actual_toList full_factor_row49_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
