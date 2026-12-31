/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row34
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row34_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row34.full_factor_row34_query
   digest: Exact full_factor_row34_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow34 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, 3007275, 1356962,
    567037, 365612, 12289696,
    (-2802998), (-1808811), 1284760,
    (-1237475), (-257894), (-153207),
    4756235, (-490490), (-292825),
    (-4530019), (-6131981), (-1189843),
    (-704202), 13301990, 0,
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

def fullFactorRow34List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, 3007275, 1356962,
    567037, 365612, 12289696,
    (-2802998), (-1808811), 1284760,
    (-1237475), (-257894), (-153207),
    4756235, (-490490), (-292825),
    (-4530019), (-6131981), (-1189843),
    (-704202), 13301990, 0,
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

theorem full_factor_row34_slice :
    (completeFactorFlat.drop 2278).take 67 = fullFactorRow34List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row34_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 34 j = fullFactorRow34 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2278 + j.val]! = fullFactorRow34 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow34List
    2278 67 j (fullFactorRow34 j) complete_factor_actual_toList full_factor_row34_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
