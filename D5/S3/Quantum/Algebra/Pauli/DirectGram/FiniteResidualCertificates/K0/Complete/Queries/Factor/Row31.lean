import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow31 : Index → Int :=
  ![5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, 1421987, 3840362,
    (-2190492), (-1536234), (-388229),
    (-243479), (-178010), 1914265,
    1661614, (-745195), (-467686),
    (-488994), (-197372), (-126364),
    (-2186837), 8105635, 0,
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

def fullFactorRow31List : List Int :=
  [5868668, (-2853536), 757222,
    1141718, (-611834), (-2771388),
    744806, 528812, (-678519),
    (-1381089), 162215, 101457,
    (-944341), (-970990), 78241,
    48373, 1421987, 3840362,
    (-2190492), (-1536234), (-388229),
    (-243479), (-178010), 1914265,
    1661614, (-745195), (-467686),
    (-488994), (-197372), (-126364),
    (-2186837), 8105635, 0,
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

theorem full_factor_row31_slice :
    (completeFactorFlat.drop 2077).take 67 = fullFactorRow31List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row31_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 31 j = fullFactorRow31 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2077 + j.val]! = fullFactorRow31 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow31List
    2077 67 j (fullFactorRow31 j) complete_factor_actual_toList full_factor_row31_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
