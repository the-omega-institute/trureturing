/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/Rows000
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K3_entry_i000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/Rows000.K3_entry_i000
   digest: Exact K3_entry_i000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K3.QueryProofs

/- Original complete K3 row claims from the actual lookup cache. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

local instance : NeZero IntegerResidualGenerated.K3.dimension := ⟨by decide⟩

/- Actual row indices 0 through 15; all j are quantified. -/

theorem K3_entry_i000 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 0 j := by
  intro j
  exact K3Queries.entry 0 j

theorem K3_symmetric_i000 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 0 j = IntegerResidualGenerated.K3.rnum j 0 := by
  intro j
  exact K3Queries.symmetric 0 j

theorem K3_dominates_i000 : IntegerResidualGenerated.K3.RowDominates 0 := by
  exact K3Queries.dominates 0

theorem K3_entry_i001 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 1 j := by
  intro j
  exact K3Queries.entry 1 j

theorem K3_symmetric_i001 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 1 j = IntegerResidualGenerated.K3.rnum j 1 := by
  intro j
  exact K3Queries.symmetric 1 j

theorem K3_dominates_i001 : IntegerResidualGenerated.K3.RowDominates 1 := by
  exact K3Queries.dominates 1

theorem K3_entry_i002 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 2 j := by
  intro j
  exact K3Queries.entry 2 j

theorem K3_symmetric_i002 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 2 j = IntegerResidualGenerated.K3.rnum j 2 := by
  intro j
  exact K3Queries.symmetric 2 j

theorem K3_dominates_i002 : IntegerResidualGenerated.K3.RowDominates 2 := by
  exact K3Queries.dominates 2

theorem K3_entry_i003 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 3 j := by
  intro j
  exact K3Queries.entry 3 j

theorem K3_symmetric_i003 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 3 j = IntegerResidualGenerated.K3.rnum j 3 := by
  intro j
  exact K3Queries.symmetric 3 j

theorem K3_dominates_i003 : IntegerResidualGenerated.K3.RowDominates 3 := by
  exact K3Queries.dominates 3

theorem K3_entry_i004 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 4 j := by
  intro j
  exact K3Queries.entry 4 j

theorem K3_symmetric_i004 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 4 j = IntegerResidualGenerated.K3.rnum j 4 := by
  intro j
  exact K3Queries.symmetric 4 j

theorem K3_dominates_i004 : IntegerResidualGenerated.K3.RowDominates 4 := by
  exact K3Queries.dominates 4

theorem K3_entry_i005 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 5 j := by
  intro j
  exact K3Queries.entry 5 j

theorem K3_symmetric_i005 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 5 j = IntegerResidualGenerated.K3.rnum j 5 := by
  intro j
  exact K3Queries.symmetric 5 j

theorem K3_dominates_i005 : IntegerResidualGenerated.K3.RowDominates 5 := by
  exact K3Queries.dominates 5

theorem K3_entry_i006 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 6 j := by
  intro j
  exact K3Queries.entry 6 j

theorem K3_symmetric_i006 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 6 j = IntegerResidualGenerated.K3.rnum j 6 := by
  intro j
  exact K3Queries.symmetric 6 j

theorem K3_dominates_i006 : IntegerResidualGenerated.K3.RowDominates 6 := by
  exact K3Queries.dominates 6

theorem K3_entry_i007 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 7 j := by
  intro j
  exact K3Queries.entry 7 j

theorem K3_symmetric_i007 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 7 j = IntegerResidualGenerated.K3.rnum j 7 := by
  intro j
  exact K3Queries.symmetric 7 j

theorem K3_dominates_i007 : IntegerResidualGenerated.K3.RowDominates 7 := by
  exact K3Queries.dominates 7

theorem K3_entry_i008 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 8 j := by
  intro j
  exact K3Queries.entry 8 j

theorem K3_symmetric_i008 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 8 j = IntegerResidualGenerated.K3.rnum j 8 := by
  intro j
  exact K3Queries.symmetric 8 j

theorem K3_dominates_i008 : IntegerResidualGenerated.K3.RowDominates 8 := by
  exact K3Queries.dominates 8

theorem K3_entry_i009 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 9 j := by
  intro j
  exact K3Queries.entry 9 j

theorem K3_symmetric_i009 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 9 j = IntegerResidualGenerated.K3.rnum j 9 := by
  intro j
  exact K3Queries.symmetric 9 j

theorem K3_dominates_i009 : IntegerResidualGenerated.K3.RowDominates 9 := by
  exact K3Queries.dominates 9

theorem K3_entry_i010 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 10 j := by
  intro j
  exact K3Queries.entry 10 j

theorem K3_symmetric_i010 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 10 j = IntegerResidualGenerated.K3.rnum j 10 := by
  intro j
  exact K3Queries.symmetric 10 j

theorem K3_dominates_i010 : IntegerResidualGenerated.K3.RowDominates 10 := by
  exact K3Queries.dominates 10

theorem K3_entry_i011 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 11 j := by
  intro j
  exact K3Queries.entry 11 j

theorem K3_symmetric_i011 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 11 j = IntegerResidualGenerated.K3.rnum j 11 := by
  intro j
  exact K3Queries.symmetric 11 j

theorem K3_dominates_i011 : IntegerResidualGenerated.K3.RowDominates 11 := by
  exact K3Queries.dominates 11

theorem K3_entry_i012 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 12 j := by
  intro j
  exact K3Queries.entry 12 j

theorem K3_symmetric_i012 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 12 j = IntegerResidualGenerated.K3.rnum j 12 := by
  intro j
  exact K3Queries.symmetric 12 j

theorem K3_dominates_i012 : IntegerResidualGenerated.K3.RowDominates 12 := by
  exact K3Queries.dominates 12

theorem K3_entry_i013 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 13 j := by
  intro j
  exact K3Queries.entry 13 j

theorem K3_symmetric_i013 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 13 j = IntegerResidualGenerated.K3.rnum j 13 := by
  intro j
  exact K3Queries.symmetric 13 j

theorem K3_dominates_i013 : IntegerResidualGenerated.K3.RowDominates 13 := by
  exact K3Queries.dominates 13

theorem K3_entry_i014 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 14 j := by
  intro j
  exact K3Queries.entry 14 j

theorem K3_symmetric_i014 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 14 j = IntegerResidualGenerated.K3.rnum j 14 := by
  intro j
  exact K3Queries.symmetric 14 j

theorem K3_dominates_i014 : IntegerResidualGenerated.K3.RowDominates 14 := by
  exact K3Queries.dominates 14

theorem K3_entry_i015 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 15 j := by
  intro j
  exact K3Queries.entry 15 j

theorem K3_symmetric_i015 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 15 j = IntegerResidualGenerated.K3.rnum j 15 := by
  intro j
  exact K3Queries.symmetric 15 j

theorem K3_dominates_i015 : IntegerResidualGenerated.K3.RowDominates 15 := by
  exact K3Queries.dominates 15


end PauliDirectGramDraft.FiniteResidualCertificates
