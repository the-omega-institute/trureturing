/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row38
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row38_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row38.full_factor_row38_query
   digest: Exact full_factor_row38_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow38 : Index → Int :=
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
    (-104329), (-4754575), 16542422,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow38List : List Int :=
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
    (-104329), (-4754575), 16542422,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row38_slice :
    (completeFactorFlat.drop 2546).take 67 = fullFactorRow38List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row38_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 38 j = fullFactorRow38 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2546 + j.val]! = fullFactorRow38 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow38List
    2546 67 j (fullFactorRow38 j) complete_factor_actual_toList full_factor_row38_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
