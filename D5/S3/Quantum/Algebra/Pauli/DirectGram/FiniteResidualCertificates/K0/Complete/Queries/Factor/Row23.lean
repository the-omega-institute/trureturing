/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row23
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row23_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row23.full_factor_row23_query
   digest: Exact full_factor_row23_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow23 : Index → Int :=
  ![(-13934427), 332796, 443759,
    669086, 264394, (-569635),
    (-332445), (-236036), 417060,
    (-490719), (-173329), (-108409),
    703326, (-440866), (-143636),
    (-88804), (-3318301), 557532,
    314777, 220759, 879997,
    551893, 403493, 10188212,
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
    0, 0, 0,
    0]

def fullFactorRow23List : List Int :=
  [(-13934427), 332796, 443759,
    669086, 264394, (-569635),
    (-332445), (-236036), 417060,
    (-490719), (-173329), (-108409),
    703326, (-440866), (-143636),
    (-88804), (-3318301), 557532,
    314777, 220759, 879997,
    551893, 403493, 10188212,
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
    0, 0, 0,
    0]

theorem full_factor_row23_slice :
    (completeFactorFlat.drop 1541).take 67 = fullFactorRow23List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row23_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 23 j = fullFactorRow23 j := by
  change IntegerResidualGenerated.K0.factorNumerators[1541 + j.val]! = fullFactorRow23 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow23List
    1541 67 j (fullFactorRow23 j) complete_factor_actual_toList full_factor_row23_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
