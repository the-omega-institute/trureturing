/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row25
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row25_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row25.full_factor_row25_query
   digest: Exact full_factor_row25_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow25 : Index → Int :=
  ![2872310, 2692752, (-2640776),
    2690212, (-4106252), (-506713),
    (-4749271), 1842248, (-3741779),
    (-549241), (-883439), 356846,
    (-3635006), (-225305), (-498064),
    224946, 3007275, 6465481,
    10655840, (-1861766), 2125928,
    891868, 575534, (-4302900),
    14340117, 6248437, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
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

def fullFactorRow25List : List Int :=
  [2872310, 2692752, (-2640776),
    2690212, (-4106252), (-506713),
    (-4749271), 1842248, (-3741779),
    (-549241), (-883439), 356846,
    (-3635006), (-225305), (-498064),
    224946, 3007275, 6465481,
    10655840, (-1861766), 2125928,
    891868, 575534, (-4302900),
    14340117, 6248437, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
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

theorem full_factor_row25_slice :
    (completeFactorFlat.drop 1675).take 67 = fullFactorRow25List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row25_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 25 j = fullFactorRow25 j := by
  change IntegerResidualGenerated.H0.factorNumerators[1675 + j.val]! = fullFactorRow25 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow25List
    1675 67 j (fullFactorRow25 j) complete_factor_actual_toList full_factor_row25_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
