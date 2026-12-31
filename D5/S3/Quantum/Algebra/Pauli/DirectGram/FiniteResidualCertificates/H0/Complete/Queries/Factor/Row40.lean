/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row40
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row40_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row40.full_factor_row40_query
   digest: Exact full_factor_row40_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow40 : Index → Int :=
  ![2872310, 2692752, 2565520,
    (-2762073), (-4106252), (-506713),
    (-223997), (-5089133), (-3741779),
    (-549241), (-110675), (-946338),
    (-3635006), (-225305), (-42898),
    (-544819), (-3896540), (-2205746),
    (-921720), (-8826900), (-3664762),
    (-1537439), (-992129), (-2717498),
    (-1210529), (-252278), (-1823935),
    (-1497525), (-338349), (-201996),
    (-2800307), (-705489), (-136892),
    (-1074456), (-813254), (-175274),
    (-104329), (-4754575), 14925774,
    3383052, 6279169, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow40List : List Int :=
  [2872310, 2692752, 2565520,
    (-2762073), (-4106252), (-506713),
    (-223997), (-5089133), (-3741779),
    (-549241), (-110675), (-946338),
    (-3635006), (-225305), (-42898),
    (-544819), (-3896540), (-2205746),
    (-921720), (-8826900), (-3664762),
    (-1537439), (-992129), (-2717498),
    (-1210529), (-252278), (-1823935),
    (-1497525), (-338349), (-201996),
    (-2800307), (-705489), (-136892),
    (-1074456), (-813254), (-175274),
    (-104329), (-4754575), 14925774,
    3383052, 6279169, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row40_slice :
    (completeFactorFlat.drop 2680).take 67 = fullFactorRow40List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row40_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 40 j = fullFactorRow40 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2680 + j.val]! = fullFactorRow40 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow40List
    2680 67 j (fullFactorRow40 j) complete_factor_actual_toList full_factor_row40_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
