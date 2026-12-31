/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row57
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row57.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row57_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow57 : Index → Int :=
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
    422436, 290258, (-3677951),
    82736, 16269, 9635,
    137732, 30724, 18327,
    545475, 276762, 187400,
    14416901, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow57List : List Int :=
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
    422436, 290258, (-3677951),
    82736, 16269, 9635,
    137732, 30724, 18327,
    545475, 276762, 187400,
    14416901, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row57_slice :
    (completeFactorFlat.drop 3819).take 67 = fullFactorRow57List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row57_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 57 j = fullFactorRow57 j := by
  change IntegerResidualGenerated.H0.factorNumerators[3819 + j.val]! = fullFactorRow57 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow57List
    3819 67 j (fullFactorRow57 j) complete_factor_actual_toList full_factor_row57_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow57 : Index → Int :=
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
    700502, 527873, (-6996247),
    445998, 183302, 117783,
    671986, 300266, 196531,
    1406374, 831433, 593268,
    5852978, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow57List : List Int :=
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
    700502, 527873, (-6996247),
    445998, 183302, 117783,
    671986, 300266, 196531,
    1406374, 831433, 593268,
    5852978, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row57_slice :
    (completeFactorFlat.drop 3819).take 67 = fullFactorRow57List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row57_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 57 j = fullFactorRow57 j := by
  change IntegerResidualGenerated.K0.factorNumerators[3819 + j.val]! = fullFactorRow57 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow57List
    3819 67 j (fullFactorRow57 j) complete_factor_actual_toList full_factor_row57_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
