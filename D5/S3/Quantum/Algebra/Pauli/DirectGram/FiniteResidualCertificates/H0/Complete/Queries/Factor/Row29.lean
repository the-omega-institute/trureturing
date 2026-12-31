/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row29
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row29_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row29.full_factor_row29_query
   digest: Exact full_factor_row29_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow29 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), 3007275, 1356962,
    567037, 365612, 6611354,
    2773591, 10524373, (-4302900),
    (-5748521), (-1198011), (-711703),
    13074197, 2953971, 5480338,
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

def fullFactorRow29List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), 3007275, 1356962,
    567037, 365612, 6611354,
    2773591, 10524373, (-4302900),
    (-5748521), (-1198011), (-711703),
    13074197, 2953971, 5480338,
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

theorem full_factor_row29_slice :
    (completeFactorFlat.drop 1943).take 67 = fullFactorRow29List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row29_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 29 j = fullFactorRow29 j := by
  change IntegerResidualGenerated.H0.factorNumerators[1943 + j.val]! = fullFactorRow29 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow29List
    1943 67 j (fullFactorRow29 j) complete_factor_actual_toList full_factor_row29_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
