/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row47
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row47.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row47_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow47 : Index → Int :=
  ![(-9704923), 1073181, 1022473,
    976343, 893242, (-3002377),
    (-1327225), (-866502), 1325421,
    (-1743726), (-351370), (-208356),
    1422249, (-1246521), (-237335),
    (-140338), (-354995), (-3106343),
    (-1298054), (-836956), (-3401068),
    (-1426814), (-920741), 853559,
    (-1117854), (-232965), (-138397),
    (-1677350), (-378979), (-226252),
    1162658, (-729127), (-141479),
    (-83733), (-1159640), (-249927),
    (-148765), (-2960349), 134896,
    30575, 18257, 222557,
    57005, 34352, 794339,
    422436, 290258, 14893323,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow47List : List Int :=
  [(-9704923), 1073181, 1022473,
    976343, 893242, (-3002377),
    (-1327225), (-866502), 1325421,
    (-1743726), (-351370), (-208356),
    1422249, (-1246521), (-237335),
    (-140338), (-354995), (-3106343),
    (-1298054), (-836956), (-3401068),
    (-1426814), (-920741), 853559,
    (-1117854), (-232965), (-138397),
    (-1677350), (-378979), (-226252),
    1162658, (-729127), (-141479),
    (-83733), (-1159640), (-249927),
    (-148765), (-2960349), 134896,
    30575, 18257, 222557,
    57005, 34352, 794339,
    422436, 290258, 14893323,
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
    IntegerResidualGenerated.H0.cnum 47 j = fullFactorRow47 j := by
  change IntegerResidualGenerated.H0.factorNumerators[3149 + j.val]! = fullFactorRow47 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow47List
    3149 67 j (fullFactorRow47 j) complete_factor_actual_toList full_factor_row47_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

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
