/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row20
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row20.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row20_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow20 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, (-2422849), (-1518110),
    (-634376), (-409031), 20687140,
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

def fullFactorRow20List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, (-2422849), (-1518110),
    (-634376), (-409031), 20687140,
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

theorem full_factor_row20_slice :
    (completeFactorFlat.drop 1340).take 67 = fullFactorRow20List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row20_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 20 j = fullFactorRow20 j := by
  change IntegerResidualGenerated.H0.factorNumerators[1340 + j.val]! = fullFactorRow20 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow20List
    1340 67 j (fullFactorRow20 j) complete_factor_actual_toList full_factor_row20_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow20 : Index → Int :=
  ![5868668, (-596113), (-794871),
    (-1198484), (-2738212), (-2368052),
    (-1382021), (-981235), 1157484,
    458811, 162059, 101360,
    1761134, 240148, 78241,
    48373, (-3004190), (-3011911),
    (-1700496), (-1192590), 8929540,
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

def fullFactorRow20List : List Int :=
  [5868668, (-596113), (-794871),
    (-1198484), (-2738212), (-2368052),
    (-1382021), (-981235), 1157484,
    458811, 162059, 101360,
    1761134, 240148, 78241,
    48373, (-3004190), (-3011911),
    (-1700496), (-1192590), 8929540,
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

theorem full_factor_row20_slice :
    (completeFactorFlat.drop 1340).take 67 = fullFactorRow20List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row20_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 20 j = fullFactorRow20 j := by
  change IntegerResidualGenerated.K0.factorNumerators[1340 + j.val]! = fullFactorRow20 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow20List
    1340 67 j (fullFactorRow20 j) complete_factor_actual_toList full_factor_row20_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
