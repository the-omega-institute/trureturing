/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row41
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row41_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row41.full_factor_row41_query
   digest: Exact full_factor_row41_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow41 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, (-3896540), (-3289076),
    (-1374414), (-886190), (-7867511),
    4202660, 2712031, (-2717498),
    (-839155), (-174883), (-103893),
    (-2294695), 957067, 571373,
    (-2800307), (-378751), (-73492),
    (-43496), (-1324005), 589204,
    350714, (-4754575), (-7265440),
    (-1646773), (-983337), 14737242,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow41List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), (-1842689), (-2164057),
    (-956639), (-624558), 3819483,
    3171347, 639042, 378940,
    3539326, 1998035, 380422,
    224946, (-3896540), (-3289076),
    (-1374414), (-886190), (-7867511),
    4202660, 2712031, (-2717498),
    (-839155), (-174883), (-103893),
    (-2294695), 957067, 571373,
    (-2800307), (-378751), (-73492),
    (-43496), (-1324005), 589204,
    350714, (-4754575), (-7265440),
    (-1646773), (-983337), 14737242,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row41_slice :
    (completeFactorFlat.drop 2747).take 67 = fullFactorRow41List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row41_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 41 j = fullFactorRow41 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2747 + j.val]! = fullFactorRow41 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow41List
    2747 67 j (fullFactorRow41 j) complete_factor_actual_toList full_factor_row41_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
