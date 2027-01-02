/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row05
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row05_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row05.full_residual_row05_query
   digest: Exact full_residual_row05_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow05 : Index → Int :=
  ![(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, 4265388342369, 1917213012679159338,
    29484428251949, 20821371482153, (-13998274213521),
    18304655977850, 17147942299059, 8484885529263,
    (-13998274213521), 18304655977850, 17147942299059,
    8484885529263, (-435684396290), (-5330172067857),
    (-2849015897871), (-11512072667667), (-27568977048678),
    6658945601022, 6658945601022, (-435684396290),
    (-5330172067857), (-2849015897871), (-11512072667667),
    (-27568977048678), 6658945601022, 6658945601022,
    (-435684396290), (-5330172067857), (-2849015897871),
    (-11512072667667), (-27568977048678), 6658945601022,
    6658945601022, (-435684396290), (-5330172067857),
    (-2849015897871), (-11512072667667), (-27568977048678),
    6658945601022, 6658945601022, (-16436775105465),
    (-16436775105465), (-16436775105465), (-435684396290),
    (-5330172067857), (-2849015897871), (-11512072667667),
    (-27568977048678), 6658945601022, 6658945601022,
    (-16436775105465), (-16436775105465), (-16436775105465),
    (-435684396290), (-5330172067857), (-2849015897871),
    (-11512072667667), (-27568977048678), 6658945601022,
    6658945601022, (-16436775105465), (-16436775105465),
    (-16436775105465)]

def fullResidualRow05List : List Int :=
  [(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, 4265388342369, 1917213012679159338,
    29484428251949, 20821371482153, (-13998274213521),
    18304655977850, 17147942299059, 8484885529263,
    (-13998274213521), 18304655977850, 17147942299059,
    8484885529263, (-435684396290), (-5330172067857),
    (-2849015897871), (-11512072667667), (-27568977048678),
    6658945601022, 6658945601022, (-435684396290),
    (-5330172067857), (-2849015897871), (-11512072667667),
    (-27568977048678), 6658945601022, 6658945601022,
    (-435684396290), (-5330172067857), (-2849015897871),
    (-11512072667667), (-27568977048678), 6658945601022,
    6658945601022, (-435684396290), (-5330172067857),
    (-2849015897871), (-11512072667667), (-27568977048678),
    6658945601022, 6658945601022, (-16436775105465),
    (-16436775105465), (-16436775105465), (-435684396290),
    (-5330172067857), (-2849015897871), (-11512072667667),
    (-27568977048678), 6658945601022, 6658945601022,
    (-16436775105465), (-16436775105465), (-16436775105465),
    (-435684396290), (-5330172067857), (-2849015897871),
    (-11512072667667), (-27568977048678), 6658945601022,
    6658945601022, (-16436775105465), (-16436775105465),
    (-16436775105465)]

theorem full_residual_row05_slice :
    (completeResidualFlat.drop 335).take 67 = fullResidualRow05List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row05_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 5 j = fullResidualRow05 j := by
  change IntegerResidualGenerated.H0.residualNumerators[335 + j.val]! = fullResidualRow05 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow05List
    335 67 j (fullResidualRow05 j) complete_residual_actual_toList full_residual_row05_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
