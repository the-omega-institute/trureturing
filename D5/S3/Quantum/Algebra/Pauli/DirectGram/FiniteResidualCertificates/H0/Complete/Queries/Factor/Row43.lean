/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row43
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_factor_row43_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Factor/Row43.full_factor_row43_query
   digest: Exact full_factor_row43_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow43 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), (-3896540), (-3289076),
    (-1374414), (-886190), (-2514176),
    (-1054746), (-8915247), (-2717498),
    (-839155), (-174883), (-103893),
    (-1660320), (-375131), (-1900179),
    (-2800307), (-378751), (-73492),
    (-43496), (-963768), (-207712),
    (-1118553), (-4754575), (-7265440),
    (-1646773), (-983337), 12922569,
    3309966, 6263996, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow43List : List Int :=
  [2872310, (-3918744), (-3733585),
    (-3565138), 3385929, 541171,
    239229, 156185, 3206818,
    87664, 17665, 10475,
    (-2145030), (-4839246), (-921383),
    (-544819), (-3896540), (-3289076),
    (-1374414), (-886190), (-2514176),
    (-1054746), (-8915247), (-2717498),
    (-839155), (-174883), (-103893),
    (-1660320), (-375131), (-1900179),
    (-2800307), (-378751), (-73492),
    (-43496), (-963768), (-207712),
    (-1118553), (-4754575), (-7265440),
    (-1646773), (-983337), 12922569,
    3309966, 6263996, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row43_slice :
    (completeFactorFlat.drop 2881).take 67 = fullFactorRow43List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row43_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 43 j = fullFactorRow43 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2881 + j.val]! = fullFactorRow43 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow43List
    2881 67 j (fullFactorRow43 j) complete_factor_actual_toList full_factor_row43_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
