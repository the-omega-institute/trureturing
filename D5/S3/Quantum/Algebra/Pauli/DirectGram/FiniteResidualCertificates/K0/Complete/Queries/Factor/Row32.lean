import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.FactorAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow32 : Index → Int :=
  ![5868668, 1526088, (-2527273),
    1141718, (-611834), (-714675),
    (-2779311), 528812, (-678519),
    (-972821), (-993650), 101457,
    (-944341), (-738543), (-635214),
    48373, 1421987, 108235,
    4419833, (-1536234), (-388229),
    (-243479), (-178010), 1914265,
    802455, 1634731, (-467686),
    (-488994), (-197372), (-126364),
    (-2186837), 6501307, 4840901,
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

def fullFactorRow32List : List Int :=
  [5868668, 1526088, (-2527273),
    1141718, (-611834), (-714675),
    (-2779311), 528812, (-678519),
    (-972821), (-993650), 101457,
    (-944341), (-738543), (-635214),
    48373, 1421987, 108235,
    4419833, (-1536234), (-388229),
    (-243479), (-178010), 1914265,
    802455, 1634731, (-467686),
    (-488994), (-197372), (-126364),
    (-2186837), 6501307, 4840901,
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

theorem full_factor_row32_slice :
    (completeFactorFlat.drop 2144).take 67 = fullFactorRow32List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row32_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 32 j = fullFactorRow32 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2144 + j.val]! = fullFactorRow32 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow32List
    2144 67 j (fullFactorRow32 j) complete_factor_actual_toList full_factor_row32_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
