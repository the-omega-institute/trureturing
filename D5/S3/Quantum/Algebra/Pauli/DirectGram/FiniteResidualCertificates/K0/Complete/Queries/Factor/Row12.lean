import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow12 : Index → Int :=
  ![(-13934427), 332796, 443759,
    669086, (-3134344), 723245,
    422094, 299686, (-4308470),
    838974, 296338, 185345,
    9393712, 0, 0,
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

def fullFactorRow12List : List Int :=
  [(-13934427), 332796, 443759,
    669086, (-3134344), 723245,
    422094, 299686, (-4308470),
    838974, 296338, 185345,
    9393712, 0, 0,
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

theorem full_factor_row12_slice :
    (completeFactorFlat.drop 804).take 67 = fullFactorRow12List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row12_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 12 j = fullFactorRow12 j := by
  change IntegerResidualGenerated.K0.factorNumerators[804 + j.val]! = fullFactorRow12 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow12List
    804 67 j (fullFactorRow12 j) complete_factor_actual_toList full_factor_row12_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
