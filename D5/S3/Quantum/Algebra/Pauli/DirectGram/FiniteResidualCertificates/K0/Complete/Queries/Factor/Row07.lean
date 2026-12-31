import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow07 : Index → Int :=
  ![5868668, 1526088, 2034922,
    (-1884070), (-2876457), 5088157,
    2969504, 8503111, 0,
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

def fullFactorRow07List : List Int :=
  [5868668, 1526088, 2034922,
    (-1884070), (-2876457), 5088157,
    2969504, 8503111, 0,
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

theorem full_factor_row07_slice :
    (completeFactorFlat.drop 469).take 67 = fullFactorRow07List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row07_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 7 j = fullFactorRow07 j := by
  change IntegerResidualGenerated.K0.factorNumerators[469 + j.val]! = fullFactorRow07 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow07List
    469 67 j (fullFactorRow07 j) complete_factor_actual_toList full_factor_row07_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
