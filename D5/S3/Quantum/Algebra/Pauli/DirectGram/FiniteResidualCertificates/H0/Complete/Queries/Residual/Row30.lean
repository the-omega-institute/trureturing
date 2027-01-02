/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row30
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row30_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row30.full_residual_row30_query
   digest: Exact full_residual_row30_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow30 : Index → Int :=
  ![8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), (-7525709694672), (-435684396290),
    8061912175603, 8828190574489, 514193482491,
    (-265285488611), 13081690795888, 14799987943741,
    (-1179492556125), 818086452469, 12159733758601,
    19533169938139, 7404227017506, (-10113796840602),
    (-25235311364289), (-7241482729221), 17845195884633,
    4384840167396, (-7336643000856), (-825588339114),
    15719190606522, (-6867189495192), 18603257160033,
    22198942711920, 14025550580730, (-3726561186660),
    1917176035452841449, 19421809344663, 435685402020,
    21924314555154, 32038293704142, 22162927474413,
    7267249642521, 11075802638160, 4790827925026,
    420786806440, (-5074981057718), 4288824180784,
    (-5564304434546), 3417141905320, 58361689932,
    (-22018650698499), 20268993625749, 11075802638160,
    4790827925026, 420786806440, (-5074981057718),
    4288824180784, (-5564304434546), 3417141905320,
    58361689932, (-22018650698499), 20268993625749,
    11075802638160, 4790827925026, 420786806440,
    (-5074981057718), 4288824180784, (-5564304434546),
    3417141905320, 58361689932, (-22018650698499),
    20268993625749]

def fullResidualRow30List : List Int :=
  [8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), (-7525709694672), (-435684396290),
    8061912175603, 8828190574489, 514193482491,
    (-265285488611), 13081690795888, 14799987943741,
    (-1179492556125), 818086452469, 12159733758601,
    19533169938139, 7404227017506, (-10113796840602),
    (-25235311364289), (-7241482729221), 17845195884633,
    4384840167396, (-7336643000856), (-825588339114),
    15719190606522, (-6867189495192), 18603257160033,
    22198942711920, 14025550580730, (-3726561186660),
    1917176035452841449, 19421809344663, 435685402020,
    21924314555154, 32038293704142, 22162927474413,
    7267249642521, 11075802638160, 4790827925026,
    420786806440, (-5074981057718), 4288824180784,
    (-5564304434546), 3417141905320, 58361689932,
    (-22018650698499), 20268993625749, 11075802638160,
    4790827925026, 420786806440, (-5074981057718),
    4288824180784, (-5564304434546), 3417141905320,
    58361689932, (-22018650698499), 20268993625749,
    11075802638160, 4790827925026, 420786806440,
    (-5074981057718), 4288824180784, (-5564304434546),
    3417141905320, 58361689932, (-22018650698499),
    20268993625749]

theorem full_residual_row30_slice :
    (completeResidualFlat.drop 2010).take 67 = fullResidualRow30List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row30_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 30 j = fullResidualRow30 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2010 + j.val]! = fullResidualRow30 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow30List
    2010 67 j (fullResidualRow30 j) complete_residual_actual_toList full_residual_row30_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
