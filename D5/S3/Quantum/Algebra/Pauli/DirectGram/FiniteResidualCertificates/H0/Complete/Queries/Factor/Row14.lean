import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow14 : Index → Int :=
  ![2872310, 2692752, (-2640776),
    2690212, 2541370, 7582589,
    12608070, (-1878936), 965154,
    5175159, 2623455, (-245768),
    (-4710267), 13958300, 5515201,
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

def fullFactorRow14List : List Int :=
  [2872310, 2692752, (-2640776),
    2690212, 2541370, 7582589,
    12608070, (-1878936), 965154,
    5175159, 2623455, (-245768),
    (-4710267), 13958300, 5515201,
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

theorem full_factor_row14_slice :
    (completeFactorFlat.drop 938).take 67 = fullFactorRow14List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row14_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 14 j = fullFactorRow14 j := by
  change IntegerResidualGenerated.H0.factorNumerators[938 + j.val]! = fullFactorRow14 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow14List
    938 67 j (fullFactorRow14 j) complete_factor_actual_toList full_factor_row14_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
