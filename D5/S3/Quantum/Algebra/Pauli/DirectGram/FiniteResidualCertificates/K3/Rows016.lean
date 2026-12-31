/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/Rows016
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K3_entry_i016 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/Rows016.K3_entry_i016
   digest: Exact K3_entry_i016 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K3.QueryProofs

/- Original complete K3 row claims from the actual lookup cache. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

local instance : NeZero IntegerResidualGenerated.K3.dimension := ⟨by decide⟩

/- Actual row indices 16 through 17; all j are quantified. -/

theorem K3_entry_i016 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 16 j := by
  intro j
  exact K3Queries.entry 16 j

theorem K3_symmetric_i016 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 16 j = IntegerResidualGenerated.K3.rnum j 16 := by
  intro j
  exact K3Queries.symmetric 16 j

theorem K3_dominates_i016 : IntegerResidualGenerated.K3.RowDominates 16 := by
  exact K3Queries.dominates 16

theorem K3_entry_i017 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 17 j := by
  intro j
  exact K3Queries.entry 17 j

theorem K3_symmetric_i017 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 17 j = IntegerResidualGenerated.K3.rnum j 17 := by
  intro j
  exact K3Queries.symmetric 17 j

theorem K3_dominates_i017 : IntegerResidualGenerated.K3.RowDominates 17 := by
  exact K3Queries.dominates 17


end PauliDirectGramDraft.FiniteResidualCertificates
