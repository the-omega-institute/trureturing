import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow37 : Index → Int :=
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
    (-265459), 10384179, 0,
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

def fullFactorRow37List : List Int :=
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
    (-265459), 10384179, 0,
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

theorem full_factor_row37_slice :
    (completeFactorFlat.drop 2479).take 67 = fullFactorRow37List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row37_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 37 j = fullFactorRow37 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2479 + j.val]! = fullFactorRow37 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow37List
    2479 67 j (fullFactorRow37 j) complete_factor_actual_toList full_factor_row37_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
