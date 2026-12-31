/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row30
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row30.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row30_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow30 : Index → Int :=
  ![(-9704923), 1073181, 1022473,
    976343, 893242, (-3002377),
    (-1327225), (-866502), 1325421,
    (-1743726), (-351370), (-208356),
    1422249, (-1246521), (-237335),
    (-140338), (-614635), 2293691,
    958470, 617999, 2511312,
    1053544, 679866, (-1566419),
    872253, 181781, 107990,
    1308823, 295714, 176543,
    15704907, 0, 0,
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

def fullFactorRow30List : List Int :=
  [(-9704923), 1073181, 1022473,
    976343, 893242, (-3002377),
    (-1327225), (-866502), 1325421,
    (-1743726), (-351370), (-208356),
    1422249, (-1246521), (-237335),
    (-140338), (-614635), 2293691,
    958470, 617999, 2511312,
    1053544, 679866, (-1566419),
    872253, 181781, 107990,
    1308823, 295714, 176543,
    15704907, 0, 0,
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

theorem full_factor_row30_slice :
    (completeFactorFlat.drop 2010).take 67 = fullFactorRow30List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row30_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 30 j = fullFactorRow30 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2010 + j.val]! = fullFactorRow30 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow30List
    2010 67 j (fullFactorRow30 j) complete_factor_actual_toList full_factor_row30_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow30 : Index → Int :=
  ![(-13934427), 332796, 443759,
    669086, 264394, (-569635),
    (-332445), (-236036), 417060,
    (-490719), (-173329), (-108409),
    703326, (-440866), (-143636),
    (-88804), (-3318301), 557532,
    314777, 220759, 879997,
    551893, 403493, (-4763292),
    749641, 270622, 169843,
    1204223, 486058, 311190,
    8869241, 0, 0,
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

def fullFactorRow30List : List Int :=
  [(-13934427), 332796, 443759,
    669086, 264394, (-569635),
    (-332445), (-236036), 417060,
    (-490719), (-173329), (-108409),
    703326, (-440866), (-143636),
    (-88804), (-3318301), 557532,
    314777, 220759, 879997,
    551893, 403493, (-4763292),
    749641, 270622, 169843,
    1204223, 486058, 311190,
    8869241, 0, 0,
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

theorem full_factor_row30_slice :
    (completeFactorFlat.drop 2010).take 67 = fullFactorRow30List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row30_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 30 j = fullFactorRow30 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2010 + j.val]! = fullFactorRow30 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow30List
    2010 67 j (fullFactorRow30 j) complete_factor_actual_toList full_factor_row30_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
