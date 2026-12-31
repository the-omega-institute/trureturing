/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows48
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows48.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_gram_symmetric_row48
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.All

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row48 (j : Index) :
    IntegerResidualGenerated.H0.gnum 48 j = IntegerResidualGenerated.H0.gnum j 48 := by
  refine (complete_gram_query 48 j).trans
    (Eq.trans ?_ (complete_gram_query j 48).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row48 (j : Index) :
    IntegerResidualGenerated.H0.rnum 48 j = IntegerResidualGenerated.H0.rnum j 48 := by
  refine (complete_residual_query 48 j).trans
    (Eq.trans ?_ (complete_residual_query j 48).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row49 (j : Index) :
    IntegerResidualGenerated.H0.gnum 49 j = IntegerResidualGenerated.H0.gnum j 49 := by
  refine (complete_gram_query 49 j).trans
    (Eq.trans ?_ (complete_gram_query j 49).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row49 (j : Index) :
    IntegerResidualGenerated.H0.rnum 49 j = IntegerResidualGenerated.H0.rnum j 49 := by
  refine (complete_residual_query 49 j).trans
    (Eq.trans ?_ (complete_residual_query j 49).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row50 (j : Index) :
    IntegerResidualGenerated.H0.gnum 50 j = IntegerResidualGenerated.H0.gnum j 50 := by
  refine (complete_gram_query 50 j).trans
    (Eq.trans ?_ (complete_gram_query j 50).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row50 (j : Index) :
    IntegerResidualGenerated.H0.rnum 50 j = IntegerResidualGenerated.H0.rnum j 50 := by
  refine (complete_residual_query 50 j).trans
    (Eq.trans ?_ (complete_residual_query j 50).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row51 (j : Index) :
    IntegerResidualGenerated.H0.gnum 51 j = IntegerResidualGenerated.H0.gnum j 51 := by
  refine (complete_gram_query 51 j).trans
    (Eq.trans ?_ (complete_gram_query j 51).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row51 (j : Index) :
    IntegerResidualGenerated.H0.rnum 51 j = IntegerResidualGenerated.H0.rnum j 51 := by
  refine (complete_residual_query 51 j).trans
    (Eq.trans ?_ (complete_residual_query j 51).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row52 (j : Index) :
    IntegerResidualGenerated.H0.gnum 52 j = IntegerResidualGenerated.H0.gnum j 52 := by
  refine (complete_gram_query 52 j).trans
    (Eq.trans ?_ (complete_gram_query j 52).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row52 (j : Index) :
    IntegerResidualGenerated.H0.rnum 52 j = IntegerResidualGenerated.H0.rnum j 52 := by
  refine (complete_residual_query 52 j).trans
    (Eq.trans ?_ (complete_residual_query j 52).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row53 (j : Index) :
    IntegerResidualGenerated.H0.gnum 53 j = IntegerResidualGenerated.H0.gnum j 53 := by
  refine (complete_gram_query 53 j).trans
    (Eq.trans ?_ (complete_gram_query j 53).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row53 (j : Index) :
    IntegerResidualGenerated.H0.rnum 53 j = IntegerResidualGenerated.H0.rnum j 53 := by
  refine (complete_residual_query 53 j).trans
    (Eq.trans ?_ (complete_residual_query j 53).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row54 (j : Index) :
    IntegerResidualGenerated.H0.gnum 54 j = IntegerResidualGenerated.H0.gnum j 54 := by
  refine (complete_gram_query 54 j).trans
    (Eq.trans ?_ (complete_gram_query j 54).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row54 (j : Index) :
    IntegerResidualGenerated.H0.rnum 54 j = IntegerResidualGenerated.H0.rnum j 54 := by
  refine (complete_residual_query 54 j).trans
    (Eq.trans ?_ (complete_residual_query j 54).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row55 (j : Index) :
    IntegerResidualGenerated.H0.gnum 55 j = IntegerResidualGenerated.H0.gnum j 55 := by
  refine (complete_gram_query 55 j).trans
    (Eq.trans ?_ (complete_gram_query j 55).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row55 (j : Index) :
    IntegerResidualGenerated.H0.rnum 55 j = IntegerResidualGenerated.H0.rnum j 55 := by
  refine (complete_residual_query 55 j).trans
    (Eq.trans ?_ (complete_residual_query j 55).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row48 (j : Index) :
    IntegerResidualGenerated.K0.gnum 48 j = IntegerResidualGenerated.K0.gnum j 48 := by
  refine (complete_gram_query 48 j).trans
    (Eq.trans ?_ (complete_gram_query j 48).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row48 (j : Index) :
    IntegerResidualGenerated.K0.rnum 48 j = IntegerResidualGenerated.K0.rnum j 48 := by
  refine (complete_residual_query 48 j).trans
    (Eq.trans ?_ (complete_residual_query j 48).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row49 (j : Index) :
    IntegerResidualGenerated.K0.gnum 49 j = IntegerResidualGenerated.K0.gnum j 49 := by
  refine (complete_gram_query 49 j).trans
    (Eq.trans ?_ (complete_gram_query j 49).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row49 (j : Index) :
    IntegerResidualGenerated.K0.rnum 49 j = IntegerResidualGenerated.K0.rnum j 49 := by
  refine (complete_residual_query 49 j).trans
    (Eq.trans ?_ (complete_residual_query j 49).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row50 (j : Index) :
    IntegerResidualGenerated.K0.gnum 50 j = IntegerResidualGenerated.K0.gnum j 50 := by
  refine (complete_gram_query 50 j).trans
    (Eq.trans ?_ (complete_gram_query j 50).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row50 (j : Index) :
    IntegerResidualGenerated.K0.rnum 50 j = IntegerResidualGenerated.K0.rnum j 50 := by
  refine (complete_residual_query 50 j).trans
    (Eq.trans ?_ (complete_residual_query j 50).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row51 (j : Index) :
    IntegerResidualGenerated.K0.gnum 51 j = IntegerResidualGenerated.K0.gnum j 51 := by
  refine (complete_gram_query 51 j).trans
    (Eq.trans ?_ (complete_gram_query j 51).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row51 (j : Index) :
    IntegerResidualGenerated.K0.rnum 51 j = IntegerResidualGenerated.K0.rnum j 51 := by
  refine (complete_residual_query 51 j).trans
    (Eq.trans ?_ (complete_residual_query j 51).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row52 (j : Index) :
    IntegerResidualGenerated.K0.gnum 52 j = IntegerResidualGenerated.K0.gnum j 52 := by
  refine (complete_gram_query 52 j).trans
    (Eq.trans ?_ (complete_gram_query j 52).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row52 (j : Index) :
    IntegerResidualGenerated.K0.rnum 52 j = IntegerResidualGenerated.K0.rnum j 52 := by
  refine (complete_residual_query 52 j).trans
    (Eq.trans ?_ (complete_residual_query j 52).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row53 (j : Index) :
    IntegerResidualGenerated.K0.gnum 53 j = IntegerResidualGenerated.K0.gnum j 53 := by
  refine (complete_gram_query 53 j).trans
    (Eq.trans ?_ (complete_gram_query j 53).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row53 (j : Index) :
    IntegerResidualGenerated.K0.rnum 53 j = IntegerResidualGenerated.K0.rnum j 53 := by
  refine (complete_residual_query 53 j).trans
    (Eq.trans ?_ (complete_residual_query j 53).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row54 (j : Index) :
    IntegerResidualGenerated.K0.gnum 54 j = IntegerResidualGenerated.K0.gnum j 54 := by
  refine (complete_gram_query 54 j).trans
    (Eq.trans ?_ (complete_gram_query j 54).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row54 (j : Index) :
    IntegerResidualGenerated.K0.rnum 54 j = IntegerResidualGenerated.K0.rnum j 54 := by
  refine (complete_residual_query 54 j).trans
    (Eq.trans ?_ (complete_residual_query j 54).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row55 (j : Index) :
    IntegerResidualGenerated.K0.gnum 55 j = IntegerResidualGenerated.K0.gnum j 55 := by
  refine (complete_gram_query 55 j).trans
    (Eq.trans ?_ (complete_gram_query j 55).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row55 (j : Index) :
    IntegerResidualGenerated.K0.rnum 55 j = IntegerResidualGenerated.K0.rnum j 55 := by
  refine (complete_residual_query 55 j).trans
    (Eq.trans ?_ (complete_residual_query j 55).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
