/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row09
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row09_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row09.full_residual_row09_query
   digest: Exact full_residual_row09_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow09 : Index → Int :=
  ![(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), 803910406068, 14338911545079,
    (-36958811836815), (-46257966098091), (-48896677700750),
    7219742131759461678, (-4115665736589), 2419398431637,
    (-84044587415679), 36929256372294, 22703818324671,
    29238882492897, 14162766397659, 35882809780653,
    (-11672080789446), 19273902264540, 22184394914484,
    6084207491373, (-18232753492503), 14162766397659,
    35882809780653, (-11672080789446), 19273902264540,
    22184394914484, 6084207491373, (-18232753492503),
    14162766397659, 35882809780653, (-11672080789446),
    19273902264540, 22184394914484, 6084207491373,
    (-18232753492503), 14162766397659, 35882809780653,
    (-11672080789446), 19273902264540, 22184394914484,
    6084207491373, (-18232753492503), 24094229887764,
    24094229887764, 24094229887764, 14162766397659,
    35882809780653, (-11672080789446), 19273902264540,
    22184394914484, 6084207491373, (-18232753492503),
    24094229887764, 24094229887764, 24094229887764,
    14162766397659, 35882809780653, (-11672080789446),
    19273902264540, 22184394914484, 6084207491373,
    (-18232753492503), 24094229887764, 24094229887764,
    24094229887764]

def fullResidualRow09List : List Int :=
  [(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), 803910406068, 14338911545079,
    (-36958811836815), (-46257966098091), (-48896677700750),
    7219742131759461678, (-4115665736589), 2419398431637,
    (-84044587415679), 36929256372294, 22703818324671,
    29238882492897, 14162766397659, 35882809780653,
    (-11672080789446), 19273902264540, 22184394914484,
    6084207491373, (-18232753492503), 14162766397659,
    35882809780653, (-11672080789446), 19273902264540,
    22184394914484, 6084207491373, (-18232753492503),
    14162766397659, 35882809780653, (-11672080789446),
    19273902264540, 22184394914484, 6084207491373,
    (-18232753492503), 14162766397659, 35882809780653,
    (-11672080789446), 19273902264540, 22184394914484,
    6084207491373, (-18232753492503), 24094229887764,
    24094229887764, 24094229887764, 14162766397659,
    35882809780653, (-11672080789446), 19273902264540,
    22184394914484, 6084207491373, (-18232753492503),
    24094229887764, 24094229887764, 24094229887764,
    14162766397659, 35882809780653, (-11672080789446),
    19273902264540, 22184394914484, 6084207491373,
    (-18232753492503), 24094229887764, 24094229887764,
    24094229887764]

theorem full_residual_row09_slice :
    (completeResidualFlat.drop 603).take 67 = fullResidualRow09List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row09_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 9 j = fullResidualRow09 j := by
  change IntegerResidualGenerated.K0.residualNumerators[603 + j.val]! = fullResidualRow09 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow09List
    603 67 j (fullResidualRow09 j) complete_residual_actual_toList full_residual_row09_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
