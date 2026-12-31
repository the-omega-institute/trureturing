/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows16
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows16.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_gram_symmetric_row16
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.All

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row16 (j : Index) :
    IntegerResidualGenerated.H0.gnum 16 j = IntegerResidualGenerated.H0.gnum j 16 := by
  refine (complete_gram_query 16 j).trans
    (Eq.trans ?_ (complete_gram_query j 16).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row16 (j : Index) :
    IntegerResidualGenerated.H0.rnum 16 j = IntegerResidualGenerated.H0.rnum j 16 := by
  refine (complete_residual_query 16 j).trans
    (Eq.trans ?_ (complete_residual_query j 16).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row17 (j : Index) :
    IntegerResidualGenerated.H0.gnum 17 j = IntegerResidualGenerated.H0.gnum j 17 := by
  refine (complete_gram_query 17 j).trans
    (Eq.trans ?_ (complete_gram_query j 17).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row17 (j : Index) :
    IntegerResidualGenerated.H0.rnum 17 j = IntegerResidualGenerated.H0.rnum j 17 := by
  refine (complete_residual_query 17 j).trans
    (Eq.trans ?_ (complete_residual_query j 17).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row18 (j : Index) :
    IntegerResidualGenerated.H0.gnum 18 j = IntegerResidualGenerated.H0.gnum j 18 := by
  refine (complete_gram_query 18 j).trans
    (Eq.trans ?_ (complete_gram_query j 18).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row18 (j : Index) :
    IntegerResidualGenerated.H0.rnum 18 j = IntegerResidualGenerated.H0.rnum j 18 := by
  refine (complete_residual_query 18 j).trans
    (Eq.trans ?_ (complete_residual_query j 18).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row19 (j : Index) :
    IntegerResidualGenerated.H0.gnum 19 j = IntegerResidualGenerated.H0.gnum j 19 := by
  refine (complete_gram_query 19 j).trans
    (Eq.trans ?_ (complete_gram_query j 19).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row19 (j : Index) :
    IntegerResidualGenerated.H0.rnum 19 j = IntegerResidualGenerated.H0.rnum j 19 := by
  refine (complete_residual_query 19 j).trans
    (Eq.trans ?_ (complete_residual_query j 19).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row20 (j : Index) :
    IntegerResidualGenerated.H0.gnum 20 j = IntegerResidualGenerated.H0.gnum j 20 := by
  refine (complete_gram_query 20 j).trans
    (Eq.trans ?_ (complete_gram_query j 20).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row20 (j : Index) :
    IntegerResidualGenerated.H0.rnum 20 j = IntegerResidualGenerated.H0.rnum j 20 := by
  refine (complete_residual_query 20 j).trans
    (Eq.trans ?_ (complete_residual_query j 20).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row21 (j : Index) :
    IntegerResidualGenerated.H0.gnum 21 j = IntegerResidualGenerated.H0.gnum j 21 := by
  refine (complete_gram_query 21 j).trans
    (Eq.trans ?_ (complete_gram_query j 21).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row21 (j : Index) :
    IntegerResidualGenerated.H0.rnum 21 j = IntegerResidualGenerated.H0.rnum j 21 := by
  refine (complete_residual_query 21 j).trans
    (Eq.trans ?_ (complete_residual_query j 21).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row22 (j : Index) :
    IntegerResidualGenerated.H0.gnum 22 j = IntegerResidualGenerated.H0.gnum j 22 := by
  refine (complete_gram_query 22 j).trans
    (Eq.trans ?_ (complete_gram_query j 22).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row22 (j : Index) :
    IntegerResidualGenerated.H0.rnum 22 j = IntegerResidualGenerated.H0.rnum j 22 := by
  refine (complete_residual_query 22 j).trans
    (Eq.trans ?_ (complete_residual_query j 22).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row23 (j : Index) :
    IntegerResidualGenerated.H0.gnum 23 j = IntegerResidualGenerated.H0.gnum j 23 := by
  refine (complete_gram_query 23 j).trans
    (Eq.trans ?_ (complete_gram_query j 23).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row23 (j : Index) :
    IntegerResidualGenerated.H0.rnum 23 j = IntegerResidualGenerated.H0.rnum j 23 := by
  refine (complete_residual_query 23 j).trans
    (Eq.trans ?_ (complete_residual_query j 23).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row16 (j : Index) :
    IntegerResidualGenerated.K0.gnum 16 j = IntegerResidualGenerated.K0.gnum j 16 := by
  refine (complete_gram_query 16 j).trans
    (Eq.trans ?_ (complete_gram_query j 16).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row16 (j : Index) :
    IntegerResidualGenerated.K0.rnum 16 j = IntegerResidualGenerated.K0.rnum j 16 := by
  refine (complete_residual_query 16 j).trans
    (Eq.trans ?_ (complete_residual_query j 16).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row17 (j : Index) :
    IntegerResidualGenerated.K0.gnum 17 j = IntegerResidualGenerated.K0.gnum j 17 := by
  refine (complete_gram_query 17 j).trans
    (Eq.trans ?_ (complete_gram_query j 17).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row17 (j : Index) :
    IntegerResidualGenerated.K0.rnum 17 j = IntegerResidualGenerated.K0.rnum j 17 := by
  refine (complete_residual_query 17 j).trans
    (Eq.trans ?_ (complete_residual_query j 17).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row18 (j : Index) :
    IntegerResidualGenerated.K0.gnum 18 j = IntegerResidualGenerated.K0.gnum j 18 := by
  refine (complete_gram_query 18 j).trans
    (Eq.trans ?_ (complete_gram_query j 18).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row18 (j : Index) :
    IntegerResidualGenerated.K0.rnum 18 j = IntegerResidualGenerated.K0.rnum j 18 := by
  refine (complete_residual_query 18 j).trans
    (Eq.trans ?_ (complete_residual_query j 18).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row19 (j : Index) :
    IntegerResidualGenerated.K0.gnum 19 j = IntegerResidualGenerated.K0.gnum j 19 := by
  refine (complete_gram_query 19 j).trans
    (Eq.trans ?_ (complete_gram_query j 19).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row19 (j : Index) :
    IntegerResidualGenerated.K0.rnum 19 j = IntegerResidualGenerated.K0.rnum j 19 := by
  refine (complete_residual_query 19 j).trans
    (Eq.trans ?_ (complete_residual_query j 19).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row20 (j : Index) :
    IntegerResidualGenerated.K0.gnum 20 j = IntegerResidualGenerated.K0.gnum j 20 := by
  refine (complete_gram_query 20 j).trans
    (Eq.trans ?_ (complete_gram_query j 20).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row20 (j : Index) :
    IntegerResidualGenerated.K0.rnum 20 j = IntegerResidualGenerated.K0.rnum j 20 := by
  refine (complete_residual_query 20 j).trans
    (Eq.trans ?_ (complete_residual_query j 20).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row21 (j : Index) :
    IntegerResidualGenerated.K0.gnum 21 j = IntegerResidualGenerated.K0.gnum j 21 := by
  refine (complete_gram_query 21 j).trans
    (Eq.trans ?_ (complete_gram_query j 21).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row21 (j : Index) :
    IntegerResidualGenerated.K0.rnum 21 j = IntegerResidualGenerated.K0.rnum j 21 := by
  refine (complete_residual_query 21 j).trans
    (Eq.trans ?_ (complete_residual_query j 21).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row22 (j : Index) :
    IntegerResidualGenerated.K0.gnum 22 j = IntegerResidualGenerated.K0.gnum j 22 := by
  refine (complete_gram_query 22 j).trans
    (Eq.trans ?_ (complete_gram_query j 22).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row22 (j : Index) :
    IntegerResidualGenerated.K0.rnum 22 j = IntegerResidualGenerated.K0.rnum j 22 := by
  refine (complete_residual_query 22 j).trans
    (Eq.trans ?_ (complete_residual_query j 22).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row23 (j : Index) :
    IntegerResidualGenerated.K0.gnum 23 j = IntegerResidualGenerated.K0.gnum j 23 := by
  refine (complete_gram_query 23 j).trans
    (Eq.trans ?_ (complete_gram_query j 23).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row23 (j : Index) :
    IntegerResidualGenerated.K0.rnum 23 j = IntegerResidualGenerated.K0.rnum j 23 := by
  refine (complete_residual_query 23 j).trans
    (Eq.trans ?_ (complete_residual_query j 23).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
