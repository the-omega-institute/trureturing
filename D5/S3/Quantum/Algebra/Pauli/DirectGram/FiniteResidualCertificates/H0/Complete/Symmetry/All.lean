/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Symmetry/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite complete_gram_symmetric consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Symmetry/All.complete_gram_symmetric
   digest: Exact complete_gram_symmetric prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Symmetry.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Symmetry.Rows08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Symmetry.Rows16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Symmetry.Rows24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Symmetry.Rows32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Symmetry.Rows40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Symmetry.Rows48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Symmetry.Rows56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Symmetry.Rows64

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric (i j : Index) :
    IntegerResidualGenerated.H0.gnum i j = IntegerResidualGenerated.H0.gnum j i := by
  fin_cases i
  · exact complete_gram_symmetric_row00 j
  · exact complete_gram_symmetric_row01 j
  · exact complete_gram_symmetric_row02 j
  · exact complete_gram_symmetric_row03 j
  · exact complete_gram_symmetric_row04 j
  · exact complete_gram_symmetric_row05 j
  · exact complete_gram_symmetric_row06 j
  · exact complete_gram_symmetric_row07 j
  · exact complete_gram_symmetric_row08 j
  · exact complete_gram_symmetric_row09 j
  · exact complete_gram_symmetric_row10 j
  · exact complete_gram_symmetric_row11 j
  · exact complete_gram_symmetric_row12 j
  · exact complete_gram_symmetric_row13 j
  · exact complete_gram_symmetric_row14 j
  · exact complete_gram_symmetric_row15 j
  · exact complete_gram_symmetric_row16 j
  · exact complete_gram_symmetric_row17 j
  · exact complete_gram_symmetric_row18 j
  · exact complete_gram_symmetric_row19 j
  · exact complete_gram_symmetric_row20 j
  · exact complete_gram_symmetric_row21 j
  · exact complete_gram_symmetric_row22 j
  · exact complete_gram_symmetric_row23 j
  · exact complete_gram_symmetric_row24 j
  · exact complete_gram_symmetric_row25 j
  · exact complete_gram_symmetric_row26 j
  · exact complete_gram_symmetric_row27 j
  · exact complete_gram_symmetric_row28 j
  · exact complete_gram_symmetric_row29 j
  · exact complete_gram_symmetric_row30 j
  · exact complete_gram_symmetric_row31 j
  · exact complete_gram_symmetric_row32 j
  · exact complete_gram_symmetric_row33 j
  · exact complete_gram_symmetric_row34 j
  · exact complete_gram_symmetric_row35 j
  · exact complete_gram_symmetric_row36 j
  · exact complete_gram_symmetric_row37 j
  · exact complete_gram_symmetric_row38 j
  · exact complete_gram_symmetric_row39 j
  · exact complete_gram_symmetric_row40 j
  · exact complete_gram_symmetric_row41 j
  · exact complete_gram_symmetric_row42 j
  · exact complete_gram_symmetric_row43 j
  · exact complete_gram_symmetric_row44 j
  · exact complete_gram_symmetric_row45 j
  · exact complete_gram_symmetric_row46 j
  · exact complete_gram_symmetric_row47 j
  · exact complete_gram_symmetric_row48 j
  · exact complete_gram_symmetric_row49 j
  · exact complete_gram_symmetric_row50 j
  · exact complete_gram_symmetric_row51 j
  · exact complete_gram_symmetric_row52 j
  · exact complete_gram_symmetric_row53 j
  · exact complete_gram_symmetric_row54 j
  · exact complete_gram_symmetric_row55 j
  · exact complete_gram_symmetric_row56 j
  · exact complete_gram_symmetric_row57 j
  · exact complete_gram_symmetric_row58 j
  · exact complete_gram_symmetric_row59 j
  · exact complete_gram_symmetric_row60 j
  · exact complete_gram_symmetric_row61 j
  · exact complete_gram_symmetric_row62 j
  · exact complete_gram_symmetric_row63 j
  · exact complete_gram_symmetric_row64 j
  · exact complete_gram_symmetric_row65 j
  · exact complete_gram_symmetric_row66 j

theorem complete_residual_symmetric (i j : Index) :
    IntegerResidualGenerated.H0.rnum i j = IntegerResidualGenerated.H0.rnum j i := by
  fin_cases i
  · exact complete_residual_symmetric_row00 j
  · exact complete_residual_symmetric_row01 j
  · exact complete_residual_symmetric_row02 j
  · exact complete_residual_symmetric_row03 j
  · exact complete_residual_symmetric_row04 j
  · exact complete_residual_symmetric_row05 j
  · exact complete_residual_symmetric_row06 j
  · exact complete_residual_symmetric_row07 j
  · exact complete_residual_symmetric_row08 j
  · exact complete_residual_symmetric_row09 j
  · exact complete_residual_symmetric_row10 j
  · exact complete_residual_symmetric_row11 j
  · exact complete_residual_symmetric_row12 j
  · exact complete_residual_symmetric_row13 j
  · exact complete_residual_symmetric_row14 j
  · exact complete_residual_symmetric_row15 j
  · exact complete_residual_symmetric_row16 j
  · exact complete_residual_symmetric_row17 j
  · exact complete_residual_symmetric_row18 j
  · exact complete_residual_symmetric_row19 j
  · exact complete_residual_symmetric_row20 j
  · exact complete_residual_symmetric_row21 j
  · exact complete_residual_symmetric_row22 j
  · exact complete_residual_symmetric_row23 j
  · exact complete_residual_symmetric_row24 j
  · exact complete_residual_symmetric_row25 j
  · exact complete_residual_symmetric_row26 j
  · exact complete_residual_symmetric_row27 j
  · exact complete_residual_symmetric_row28 j
  · exact complete_residual_symmetric_row29 j
  · exact complete_residual_symmetric_row30 j
  · exact complete_residual_symmetric_row31 j
  · exact complete_residual_symmetric_row32 j
  · exact complete_residual_symmetric_row33 j
  · exact complete_residual_symmetric_row34 j
  · exact complete_residual_symmetric_row35 j
  · exact complete_residual_symmetric_row36 j
  · exact complete_residual_symmetric_row37 j
  · exact complete_residual_symmetric_row38 j
  · exact complete_residual_symmetric_row39 j
  · exact complete_residual_symmetric_row40 j
  · exact complete_residual_symmetric_row41 j
  · exact complete_residual_symmetric_row42 j
  · exact complete_residual_symmetric_row43 j
  · exact complete_residual_symmetric_row44 j
  · exact complete_residual_symmetric_row45 j
  · exact complete_residual_symmetric_row46 j
  · exact complete_residual_symmetric_row47 j
  · exact complete_residual_symmetric_row48 j
  · exact complete_residual_symmetric_row49 j
  · exact complete_residual_symmetric_row50 j
  · exact complete_residual_symmetric_row51 j
  · exact complete_residual_symmetric_row52 j
  · exact complete_residual_symmetric_row53 j
  · exact complete_residual_symmetric_row54 j
  · exact complete_residual_symmetric_row55 j
  · exact complete_residual_symmetric_row56 j
  · exact complete_residual_symmetric_row57 j
  · exact complete_residual_symmetric_row58 j
  · exact complete_residual_symmetric_row59 j
  · exact complete_residual_symmetric_row60 j
  · exact complete_residual_symmetric_row61 j
  · exact complete_residual_symmetric_row62 j
  · exact complete_residual_symmetric_row63 j
  · exact complete_residual_symmetric_row64 j
  · exact complete_residual_symmetric_row65 j
  · exact complete_residual_symmetric_row66 j

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
