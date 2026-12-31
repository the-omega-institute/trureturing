import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow12 : Index → Int :=
  ![(-9704923), 1073181, 1022473,
    976343, 643237, 2001730,
    884880, 577710, 319748,
    1083414, 218313, 129456,
    16751615, 0, 0,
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
  [(-9704923), 1073181, 1022473,
    976343, 643237, 2001730,
    884880, 577710, 319748,
    1083414, 218313, 129456,
    16751615, 0, 0,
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
    IntegerResidualGenerated.H0.cnum 12 j = fullFactorRow12 j := by
  change IntegerResidualGenerated.H0.factorNumerators[804 + j.val]! = fullFactorRow12 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow12List
    804 67 j (fullFactorRow12 j) complete_factor_actual_toList full_factor_row12_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
