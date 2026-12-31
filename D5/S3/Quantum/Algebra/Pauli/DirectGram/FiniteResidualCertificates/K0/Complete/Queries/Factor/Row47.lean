/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row47
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row47_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Factor/Row47.full_factor_row47_query
   digest: Exact full_factor_row47_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow47 : Index → Int :=
  ![(-13934427), 332796, 443759,
    669086, 264394, (-569635),
    (-332445), (-236036), 417060,
    (-490719), (-173329), (-108409),
    703326, (-440866), (-143636),
    (-88804), 105645, (-775571),
    (-437880), (-307093), (-1224144),
    (-767726), (-561291), 378512,
    (-729566), (-263375), (-165295),
    (-1171974), (-473042), (-302857),
    906625, (-700054), (-232005),
    (-143769), (-1132660), (-420949),
    (-265459), (-4285165), 353277,
    170647, 113935, 525113,
    274298, 187396, 1045698,
    700502, 527873, 9330203,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow47List : List Int :=
  [(-13934427), 332796, 443759,
    669086, 264394, (-569635),
    (-332445), (-236036), 417060,
    (-490719), (-173329), (-108409),
    703326, (-440866), (-143636),
    (-88804), 105645, (-775571),
    (-437880), (-307093), (-1224144),
    (-767726), (-561291), 378512,
    (-729566), (-263375), (-165295),
    (-1171974), (-473042), (-302857),
    906625, (-700054), (-232005),
    (-143769), (-1132660), (-420949),
    (-265459), (-4285165), 353277,
    170647, 113935, 525113,
    274298, 187396, 1045698,
    700502, 527873, 9330203,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row47_slice :
    (completeFactorFlat.drop 3149).take 67 = fullFactorRow47List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row47_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 47 j = fullFactorRow47 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3149 + j.val]! = fullFactorRow47 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow47List
    3149 67 j (fullFactorRow47 j) complete_factor_actual_toList full_factor_row47_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
