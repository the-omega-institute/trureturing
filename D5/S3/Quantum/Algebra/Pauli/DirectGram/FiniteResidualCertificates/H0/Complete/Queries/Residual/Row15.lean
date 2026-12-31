/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row15
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row15_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row15.full_residual_row15_query
   digest: Exact full_residual_row15_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow15 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, 10692356686557, 8484885529263,
    (-11854404630783), 9286408964789, 5701675425849,
    (-5730113093991), (-30760485431676), (-18958118256979),
    (-15640173435447), 5345765271374, (-24426751975384),
    1917185474377849533, 19533169938139, 7341469157022,
    3875114150193, (-8873247707103), (-27503363769024),
    (-9609948536331), (-3374084479974), 19533169938139,
    7341469157022, 3875114150193, (-8873247707103),
    (-27503363769024), (-9609948536331), (-3374084479974),
    19533169938139, 7341469157022, 3875114150193,
    (-8873247707103), (-27503363769024), (-9609948536331),
    (-3374084479974), 19533169938139, 7341469157022,
    3875114150193, (-8873247707103), (-27503363769024),
    (-9609948536331), (-3374084479974), 11340842736366,
    11340842736366, 11340842736366, 19533169938139,
    7341469157022, 3875114150193, (-8873247707103),
    (-27503363769024), (-9609948536331), (-3374084479974),
    11340842736366, 11340842736366, 11340842736366,
    19533169938139, 7341469157022, 3875114150193,
    (-8873247707103), (-27503363769024), (-9609948536331),
    (-3374084479974), 11340842736366, 11340842736366,
    11340842736366]

def fullResidualRow15List : List Int :=
  [(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, 10692356686557, 8484885529263,
    (-11854404630783), 9286408964789, 5701675425849,
    (-5730113093991), (-30760485431676), (-18958118256979),
    (-15640173435447), 5345765271374, (-24426751975384),
    1917185474377849533, 19533169938139, 7341469157022,
    3875114150193, (-8873247707103), (-27503363769024),
    (-9609948536331), (-3374084479974), 19533169938139,
    7341469157022, 3875114150193, (-8873247707103),
    (-27503363769024), (-9609948536331), (-3374084479974),
    19533169938139, 7341469157022, 3875114150193,
    (-8873247707103), (-27503363769024), (-9609948536331),
    (-3374084479974), 19533169938139, 7341469157022,
    3875114150193, (-8873247707103), (-27503363769024),
    (-9609948536331), (-3374084479974), 11340842736366,
    11340842736366, 11340842736366, 19533169938139,
    7341469157022, 3875114150193, (-8873247707103),
    (-27503363769024), (-9609948536331), (-3374084479974),
    11340842736366, 11340842736366, 11340842736366,
    19533169938139, 7341469157022, 3875114150193,
    (-8873247707103), (-27503363769024), (-9609948536331),
    (-3374084479974), 11340842736366, 11340842736366,
    11340842736366]

theorem full_residual_row15_slice :
    (completeResidualFlat.drop 1005).take 67 = fullResidualRow15List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row15_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 15 j = fullResidualRow15 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1005 + j.val]! = fullResidualRow15 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow15List
    1005 67 j (fullResidualRow15 j) complete_residual_actual_toList full_residual_row15_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
