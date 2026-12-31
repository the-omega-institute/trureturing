/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row28
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row28_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row28.full_residual_row28_query
   digest: Exact full_residual_row28_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow28 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-67938554636876),
    6084207491373, 24706918846665, 31038074966052,
    (-27731830849371), (-17603189286903), 20900892549636,
    15368770367478, 1874848214250, 14428575428553,
    (-28301087929653), (-41094309092463), 5356205518455,
    23082345438999, 58772526332850, (-53942172743162),
    19470330852489, (-12113006542164), (-27556324802127),
    6880127959914, 7219786294627177887, 35540179266867,
    (-63316712989728), 32223056084604, 20423744971839,
    (-328344572754), (-7639349782680), 2728520232405,
    50984766571167, (-14229929495331), (-24791762786634),
    (-10604381798205), (-24262632843237), 1306767956967,
    7213805955180, 36690832111329, (-15388827149619),
    21351269433087, (-21262191902622), (-14229929495331),
    (-24791762786634), (-10604381798205), (-24262632843237),
    1306767956967, 7213805955180, 36690832111329,
    (-15388827149619), 21351269433087, (-21262191902622),
    (-14229929495331), (-24791762786634), (-10604381798205),
    (-24262632843237), 1306767956967, 7213805955180,
    36690832111329, (-15388827149619), 21351269433087,
    (-21262191902622)]

def fullResidualRow28List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-67938554636876),
    6084207491373, 24706918846665, 31038074966052,
    (-27731830849371), (-17603189286903), 20900892549636,
    15368770367478, 1874848214250, 14428575428553,
    (-28301087929653), (-41094309092463), 5356205518455,
    23082345438999, 58772526332850, (-53942172743162),
    19470330852489, (-12113006542164), (-27556324802127),
    6880127959914, 7219786294627177887, 35540179266867,
    (-63316712989728), 32223056084604, 20423744971839,
    (-328344572754), (-7639349782680), 2728520232405,
    50984766571167, (-14229929495331), (-24791762786634),
    (-10604381798205), (-24262632843237), 1306767956967,
    7213805955180, 36690832111329, (-15388827149619),
    21351269433087, (-21262191902622), (-14229929495331),
    (-24791762786634), (-10604381798205), (-24262632843237),
    1306767956967, 7213805955180, 36690832111329,
    (-15388827149619), 21351269433087, (-21262191902622),
    (-14229929495331), (-24791762786634), (-10604381798205),
    (-24262632843237), 1306767956967, 7213805955180,
    36690832111329, (-15388827149619), 21351269433087,
    (-21262191902622)]

theorem full_residual_row28_slice :
    (completeResidualFlat.drop 1876).take 67 = fullResidualRow28List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row28_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 28 j = fullResidualRow28 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1876 + j.val]! = fullResidualRow28 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow28List
    1876 67 j (fullResidualRow28 j) complete_residual_actual_toList full_residual_row28_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
