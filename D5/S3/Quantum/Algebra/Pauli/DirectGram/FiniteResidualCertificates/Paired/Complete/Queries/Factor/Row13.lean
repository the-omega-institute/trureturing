/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row13.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row13_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow13 : Index → Int :=
  ![2872310, (-2507452), 2817321,
    2690212, 2541370, 14428317,
    (-2877974), (-1878936), 965154,
    5787314, (-414462), (-245768),
    (-4710267), 15008384, 0,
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

def fullFactorRow13List : List Int :=
  [2872310, (-2507452), 2817321,
    2690212, 2541370, 14428317,
    (-2877974), (-1878936), 965154,
    5787314, (-414462), (-245768),
    (-4710267), 15008384, 0,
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

theorem full_factor_row13_slice :
    (completeFactorFlat.drop 871).take 67 = fullFactorRow13List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row13_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 13 j = fullFactorRow13 j := by
  change IntegerResidualGenerated.H0.factorNumerators[871 + j.val]! = fullFactorRow13 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow13List
    871 67 j (fullFactorRow13 j) complete_factor_actual_toList full_factor_row13_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow13 : Index → Int :=
  ![5868668, (-2853536), 757222,
    1141718, 1517134, 4861319,
    (-2200522), (-1562370), 1844307,
    2062875, (-657621), (-411309),
    (-2358595), 8261068, 0,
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

def fullFactorRow13List : List Int :=
  [5868668, (-2853536), 757222,
    1141718, 1517134, 4861319,
    (-2200522), (-1562370), 1844307,
    2062875, (-657621), (-411309),
    (-2358595), 8261068, 0,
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

theorem full_factor_row13_slice :
    (completeFactorFlat.drop 871).take 67 = fullFactorRow13List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row13_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 13 j = fullFactorRow13 j := by
  change IntegerResidualGenerated.K0.factorNumerators[871 + j.val]! = fullFactorRow13 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow13List
    871 67 j (fullFactorRow13 j) complete_factor_actual_toList full_factor_row13_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
