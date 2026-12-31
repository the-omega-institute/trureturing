/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row22
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row22_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row22.full_factor_row22_query
   digest: Exact full_factor_row22_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow22 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), (-2422849), (-1518110),
    (-634376), (-409031), 14495177,
    6081007, 13448753, 0,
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

def fullFactorRow22List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), (-2422849), (-1518110),
    (-634376), (-409031), 14495177,
    6081007, 13448753, 0,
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

theorem full_factor_row22_slice :
    (completeFactorFlat.drop 1474).take 67 = fullFactorRow22List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row22_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 22 j = fullFactorRow22 j := by
  change IntegerResidualGenerated.H0.factorNumerators[1474 + j.val]! = fullFactorRow22 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow22List
    1474 67 j (fullFactorRow22 j) complete_factor_actual_toList full_factor_row22_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
