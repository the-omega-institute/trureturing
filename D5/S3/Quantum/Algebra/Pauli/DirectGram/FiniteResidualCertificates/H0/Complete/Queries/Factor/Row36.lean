/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row36
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row36_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row36.full_factor_row36_query
   digest: Exact full_factor_row36_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow36 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), 3007275, 1356962,
    567037, 365612, 6611354,
    2773591, 10524373, 1284760,
    (-1237475), (-257894), (-153207),
    4083347, 922587, 2328779,
    (-4530019), (-6131981), (-1189843),
    (-704202), 12121103, 2612355,
    4816370, 0, 0,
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

def fullFactorRow36List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), 3007275, 1356962,
    567037, 365612, 6611354,
    2773591, 10524373, 1284760,
    (-1237475), (-257894), (-153207),
    4083347, 922587, 2328779,
    (-4530019), (-6131981), (-1189843),
    (-704202), 12121103, 2612355,
    4816370, 0, 0,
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

theorem full_factor_row36_slice :
    (completeFactorFlat.drop 2412).take 67 = fullFactorRow36List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row36_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 36 j = fullFactorRow36 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2412 + j.val]! = fullFactorRow36 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow36List
    2412 67 j (fullFactorRow36 j) complete_factor_actual_toList full_factor_row36_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
