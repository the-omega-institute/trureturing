/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row44
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row44_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row44.full_factor_row44_query
   digest: Exact full_factor_row44_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow44 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-3261693), (-3816642),
    (-1687177), (-1101503), (-2586829),
    (-1935670), (-390047), (-231291),
    (-2411563), (-1208489), (-230094),
    (-136056), (-2527517), (-4387229),
    (-1833301), (-1182070), (-4803482),
    (-2015153), (-1300405), 4629767,
    3040498, 633650, 376433,
    4562292, 1030800, 615392,
    4553746, 1718920, 333537,
    197402, 2733858, 589204,
    350714, (-4754575), (-7265440),
    (-1646773), (-983337), (-11986869),
    (-3070297), (-1850205), 7787894,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow44List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), (-3261693), (-3816642),
    (-1687177), (-1101503), (-2586829),
    (-1935670), (-390047), (-231291),
    (-2411563), (-1208489), (-230094),
    (-136056), (-2527517), (-4387229),
    (-1833301), (-1182070), (-4803482),
    (-2015153), (-1300405), 4629767,
    3040498, 633650, 376433,
    4562292, 1030800, 615392,
    4553746, 1718920, 333537,
    197402, 2733858, 589204,
    350714, (-4754575), (-7265440),
    (-1646773), (-983337), (-11986869),
    (-3070297), (-1850205), 7787894,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row44_slice :
    (completeFactorFlat.drop 2948).take 67 = fullFactorRow44List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row44_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 44 j = fullFactorRow44 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2948 + j.val]! = fullFactorRow44 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow44List
    2948 67 j (fullFactorRow44 j) complete_factor_actual_toList full_factor_row44_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
