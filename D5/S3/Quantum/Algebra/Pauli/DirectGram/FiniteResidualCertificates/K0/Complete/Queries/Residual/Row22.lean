/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row22
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row22_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row22.full_residual_row22_query
   digest: Exact full_residual_row22_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow22 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, (-50859582364217), 25438368488841,
    (-4921636129146), (-31279864968693), 27157358594751,
    78266102782659, 7219764254905558290, (-21450917130291),
    13472460890163, (-9794073436686), (-35581925769687),
    8349147976059, 58772526332850, (-4674721639071),
    (-21450917130291), 13472460890163, (-9794073436686),
    (-35581925769687), 8349147976059, 58772526332850,
    (-4674721639071), (-17583218043138), 53815862177091,
    67048774735374, 57307878663093, 11874840641631,
    25428968120457, 29627490156858, 31543812844929,
    41494760768934, 41494760768934, (-17583218043138),
    53815862177091, 67048774735374, 57307878663093,
    11874840641631, 25428968120457, 29627490156858,
    31543812844929, 41494760768934, 41494760768934,
    (-17583218043138), 53815862177091, 67048774735374,
    57307878663093, 11874840641631, 25428968120457,
    29627490156858, 31543812844929, 41494760768934,
    41494760768934]

def fullResidualRow22List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, (-50859582364217), 25438368488841,
    (-4921636129146), (-31279864968693), 27157358594751,
    78266102782659, 7219764254905558290, (-21450917130291),
    13472460890163, (-9794073436686), (-35581925769687),
    8349147976059, 58772526332850, (-4674721639071),
    (-21450917130291), 13472460890163, (-9794073436686),
    (-35581925769687), 8349147976059, 58772526332850,
    (-4674721639071), (-17583218043138), 53815862177091,
    67048774735374, 57307878663093, 11874840641631,
    25428968120457, 29627490156858, 31543812844929,
    41494760768934, 41494760768934, (-17583218043138),
    53815862177091, 67048774735374, 57307878663093,
    11874840641631, 25428968120457, 29627490156858,
    31543812844929, 41494760768934, 41494760768934,
    (-17583218043138), 53815862177091, 67048774735374,
    57307878663093, 11874840641631, 25428968120457,
    29627490156858, 31543812844929, 41494760768934,
    41494760768934]

theorem full_residual_row22_slice :
    (completeResidualFlat.drop 1474).take 67 = fullResidualRow22List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row22_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 22 j = fullResidualRow22 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1474 + j.val]! = fullResidualRow22 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow22List
    1474 67 j (fullResidualRow22 j) complete_residual_actual_toList full_residual_row22_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
