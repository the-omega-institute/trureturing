/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K4/Rows000
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K4_entry_i000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K4/Rows000.K4_entry_i000
   digest: Exact K4_entry_i000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.K4

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

local instance : NeZero IntegerResidualGenerated.K4.dimension := ⟨by decide⟩

/- Actual row indices 0 through 5; all j are quantified. -/

theorem K4_entry_i000 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.EntryIdentity 0 j := by
  decide

theorem K4_symmetric_i000 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.rnum 0 j = IntegerResidualGenerated.K4.rnum j 0 := by
  decide

theorem K4_dominates_i000 : IntegerResidualGenerated.K4.RowDominates 0 := by
  decide

theorem K4_entry_i001 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.EntryIdentity 1 j := by
  decide

theorem K4_symmetric_i001 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.rnum 1 j = IntegerResidualGenerated.K4.rnum j 1 := by
  decide

theorem K4_dominates_i001 : IntegerResidualGenerated.K4.RowDominates 1 := by
  decide

theorem K4_entry_i002 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.EntryIdentity 2 j := by
  decide

theorem K4_symmetric_i002 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.rnum 2 j = IntegerResidualGenerated.K4.rnum j 2 := by
  decide

theorem K4_dominates_i002 : IntegerResidualGenerated.K4.RowDominates 2 := by
  decide

theorem K4_entry_i003 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.EntryIdentity 3 j := by
  decide

theorem K4_symmetric_i003 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.rnum 3 j = IntegerResidualGenerated.K4.rnum j 3 := by
  decide

theorem K4_dominates_i003 : IntegerResidualGenerated.K4.RowDominates 3 := by
  decide

theorem K4_entry_i004 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.EntryIdentity 4 j := by
  decide

theorem K4_symmetric_i004 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.rnum 4 j = IntegerResidualGenerated.K4.rnum j 4 := by
  decide

theorem K4_dominates_i004 : IntegerResidualGenerated.K4.RowDominates 4 := by
  decide

theorem K4_entry_i005 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.EntryIdentity 5 j := by
  decide

theorem K4_symmetric_i005 :
    ∀ j : Fin IntegerResidualGenerated.K4.dimension,
      IntegerResidualGenerated.K4.rnum 5 j = IntegerResidualGenerated.K4.rnum j 5 := by
  decide

theorem K4_dominates_i005 : IntegerResidualGenerated.K4.RowDominates 5 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
