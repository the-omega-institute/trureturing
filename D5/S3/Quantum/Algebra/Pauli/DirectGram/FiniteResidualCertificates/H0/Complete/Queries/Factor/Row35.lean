/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row35
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row35_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row35.full_factor_row35_query
   digest: Exact full_factor_row35_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow35 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, (-2072894),
    (-4181646), (-842623), (-499660),
    3539326, 1998035, 380422,
    224946, 3007275, 1356962,
    567037, 365612, 6611354,
    10732354, (-1808811), 1284760,
    (-1237475), (-257894), (-153207),
    4083347, 2487696, (-292825),
    (-4530019), (-6131981), (-1189843),
    (-704202), 12121103, 5479217,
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

def fullFactorRow35List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, (-2072894),
    (-4181646), (-842623), (-499660),
    3539326, 1998035, 380422,
    224946, 3007275, 1356962,
    567037, 365612, 6611354,
    10732354, (-1808811), 1284760,
    (-1237475), (-257894), (-153207),
    4083347, 2487696, (-292825),
    (-4530019), (-6131981), (-1189843),
    (-704202), 12121103, 5479217,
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

theorem full_factor_row35_slice :
    (completeFactorFlat.drop 2345).take 67 = fullFactorRow35List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row35_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 35 j = fullFactorRow35 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2345 + j.val]! = fullFactorRow35 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow35List
    2345 67 j (fullFactorRow35 j) complete_factor_actual_toList full_factor_row35_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
