/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row05.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row05_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow05 : Index → Int :=
  ![2872310, (-2507452), 2817321,
    2690212, (-2687248), 22390213,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow05List : List Int :=
  [2872310, (-2507452), 2817321,
    2690212, (-2687248), 22390213,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row05_slice :
    (completeFactorFlat.drop 335).take 67 = fullFactorRow05List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row05_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 5 j = fullFactorRow05 j := by
  change IntegerResidualGenerated.H0.factorNumerators[335 + j.val]! = fullFactorRow05 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow05List
    335 67 j (fullFactorRow05 j) complete_factor_actual_toList full_factor_row05_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow05 : Index → Int :=
  ![5868668, (-2853536), 757222,
    1141718, (-2876457), 10344573,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow05List : List Int :=
  [5868668, (-2853536), 757222,
    1141718, (-2876457), 10344573,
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
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row05_slice :
    (completeFactorFlat.drop 335).take 67 = fullFactorRow05List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row05_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 5 j = fullFactorRow05 j := by
  change IntegerResidualGenerated.K0.factorNumerators[335 + j.val]! = fullFactorRow05 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow05List
    335 67 j (fullFactorRow05 j) complete_factor_actual_toList full_factor_row05_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
