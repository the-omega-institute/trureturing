import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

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
