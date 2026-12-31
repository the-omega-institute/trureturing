import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow11 : Index → Int :=
  ![5868668, 1526088, 2034922,
    (-1884070), 1517134, 475194,
    277329, 5532901, (-2760851),
    6714028, 2371492, 4872611,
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

def fullFactorRow11List : List Int :=
  [5868668, 1526088, 2034922,
    (-1884070), 1517134, 475194,
    277329, 5532901, (-2760851),
    6714028, 2371492, 4872611,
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

theorem full_factor_row11_slice :
    (completeFactorFlat.drop 737).take 67 = fullFactorRow11List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row11_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 11 j = fullFactorRow11 j := by
  change IntegerResidualGenerated.K0.factorNumerators[737 + j.val]! = fullFactorRow11 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow11List
    737 67 j (fullFactorRow11 j) complete_factor_actual_toList full_factor_row11_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
