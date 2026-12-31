/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row15.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row15_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow15 : Index → Int :=
  ![2872310, 2692752, 2565520,
    (-2762073), 2541370, 7582589,
    3351944, 12298711, 965154,
    5175159, 1042821, 2419803,
    (-4710267), 13958300, 2657634,
    4832642, 0, 0,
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

def fullFactorRow15List : List Int :=
  [2872310, 2692752, 2565520,
    (-2762073), 2541370, 7582589,
    3351944, 12298711, 965154,
    5175159, 1042821, 2419803,
    (-4710267), 13958300, 2657634,
    4832642, 0, 0,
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

theorem full_factor_row15_slice :
    (completeFactorFlat.drop 1005).take 67 = fullFactorRow15List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row15_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 15 j = fullFactorRow15 j := by
  change IntegerResidualGenerated.H0.factorNumerators[1005 + j.val]! = fullFactorRow15 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow15List
    1005 67 j (fullFactorRow15 j) complete_factor_actual_toList full_factor_row15_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow15 : Index → Int :=
  ![5868668, 1526088, 2034922,
    (-1884070), 1517134, 475194,
    277329, 5532901, 1844307,
    1192207, 421105, 1805106,
    (-2358595), 6675568, 2174928,
    4353358, 0, 0,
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

def fullFactorRow15List : List Int :=
  [5868668, 1526088, 2034922,
    (-1884070), 1517134, 475194,
    277329, 5532901, 1844307,
    1192207, 421105, 1805106,
    (-2358595), 6675568, 2174928,
    4353358, 0, 0,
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

theorem full_factor_row15_slice :
    (completeFactorFlat.drop 1005).take 67 = fullFactorRow15List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row15_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 15 j = fullFactorRow15 j := by
  change IntegerResidualGenerated.K0.factorNumerators[1005 + j.val]! = fullFactorRow15 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow15List
    1005 67 j (fullFactorRow15 j) complete_factor_actual_toList full_factor_row15_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
