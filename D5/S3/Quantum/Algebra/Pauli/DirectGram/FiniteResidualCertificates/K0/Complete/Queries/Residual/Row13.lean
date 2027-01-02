/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row13
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row13_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row13.full_residual_row13_query
   digest: Exact full_residual_row13_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow13 : Index → Int :=
  ![(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), 803910406068, 14338911545079,
    (-36958811836815), (-46257966098091), (-50432046182100),
    36929256372294, 26383036304790, 19370066482602,
    (-52633574447366), 7219818426277452798, 9049850240739,
    8834549390106, (-42396249405906), 31631605284609,
    (-25369383586635), 12807151588440, 3480778782954,
    (-17603189286903), (-12088755324657), (-42396249405906),
    31631605284609, (-25369383586635), 12807151588440,
    3480778782954, (-17603189286903), (-12088755324657),
    (-42396249405906), 31631605284609, (-25369383586635),
    12807151588440, 3480778782954, (-17603189286903),
    (-12088755324657), (-42396249405906), 31631605284609,
    (-25369383586635), 12807151588440, 3480778782954,
    (-17603189286903), (-12088755324657), (-296784083835),
    (-296784083835), (-296784083835), (-42396249405906),
    31631605284609, (-25369383586635), 12807151588440,
    3480778782954, (-17603189286903), (-12088755324657),
    (-296784083835), (-296784083835), (-296784083835),
    (-42396249405906), 31631605284609, (-25369383586635),
    12807151588440, 3480778782954, (-17603189286903),
    (-12088755324657), (-296784083835), (-296784083835),
    (-296784083835)]

def fullResidualRow13List : List Int :=
  [(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), 803910406068, 14338911545079,
    (-36958811836815), (-46257966098091), (-50432046182100),
    36929256372294, 26383036304790, 19370066482602,
    (-52633574447366), 7219818426277452798, 9049850240739,
    8834549390106, (-42396249405906), 31631605284609,
    (-25369383586635), 12807151588440, 3480778782954,
    (-17603189286903), (-12088755324657), (-42396249405906),
    31631605284609, (-25369383586635), 12807151588440,
    3480778782954, (-17603189286903), (-12088755324657),
    (-42396249405906), 31631605284609, (-25369383586635),
    12807151588440, 3480778782954, (-17603189286903),
    (-12088755324657), (-42396249405906), 31631605284609,
    (-25369383586635), 12807151588440, 3480778782954,
    (-17603189286903), (-12088755324657), (-296784083835),
    (-296784083835), (-296784083835), (-42396249405906),
    31631605284609, (-25369383586635), 12807151588440,
    3480778782954, (-17603189286903), (-12088755324657),
    (-296784083835), (-296784083835), (-296784083835),
    (-42396249405906), 31631605284609, (-25369383586635),
    12807151588440, 3480778782954, (-17603189286903),
    (-12088755324657), (-296784083835), (-296784083835),
    (-296784083835)]

theorem full_residual_row13_slice :
    (completeResidualFlat.drop 871).take 67 = fullResidualRow13List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row13_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 13 j = fullResidualRow13 j := by
  change IntegerResidualGenerated.K0.residualNumerators[871 + j.val]! = fullResidualRow13 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow13List
    871 67 j (fullResidualRow13 j) complete_residual_actual_toList full_residual_row13_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
