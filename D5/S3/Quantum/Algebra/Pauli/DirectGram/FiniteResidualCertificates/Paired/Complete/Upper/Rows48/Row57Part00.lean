/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row57Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows48/Row57Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_57_57
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_57_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 57 k) = 384830453046866 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 57
    fullFactorRow57 fullFactorRow57 full_factor_row57_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_57_57 :
    IntegerResidualGenerated.H0.EntryIdentity 57 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 57
    739714495112656635 1917165700752092934 384830453046866
    (full_gram_row57_query 57) (full_residual_row57_query 57)
    complete_dot_57_57 (by decide +kernel)

theorem complete_dot_57_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 58 k) = (-70623353643966) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 58
    fullFactorRow57 fullFactorRow58 full_factor_row57_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_57_58 :
    IntegerResidualGenerated.H0.EntryIdentity 57 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 58
    (-135399175439062260) (-11209497000834) (-70623353643966)
    (full_gram_row57_query 58) (full_residual_row57_query 58)
    complete_dot_57_58 (by decide +kernel)

theorem complete_dot_57_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 59 k) = (-70623355880603) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 59
    fullFactorRow57 fullFactorRow59 full_factor_row57_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_57_59 :
    IntegerResidualGenerated.H0.EntryIdentity 57 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 59
    (-135399175439062260) (-6921414307797) (-70623355880603)
    (full_gram_row57_query 59) (full_residual_row57_query 59)
    complete_dot_57_59 (by decide +kernel)

theorem complete_dot_57_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 60 k) = (-70623356180024) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 60
    fullFactorRow57 fullFactorRow60 full_factor_row57_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_57_60 :
    IntegerResidualGenerated.H0.EntryIdentity 57 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 60
    (-135399175439062260) (-6347364067176) (-70623356180024)
    (full_gram_row57_query 60) (full_residual_row57_query 60)
    complete_dot_57_60 (by decide +kernel)

theorem complete_dot_57_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 61 k) = (-70623358445632) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 61
    fullFactorRow57 fullFactorRow61 full_factor_row57_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_57_61 :
    IntegerResidualGenerated.H0.EntryIdentity 57 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 61
    (-135399175439062260) (-2003738143968) (-70623358445632)
    (full_gram_row57_query 61) (full_residual_row57_query 61)
    complete_dot_57_61 (by decide +kernel)

theorem complete_dot_57_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 62 k) = (-70623353255025) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 62
    fullFactorRow57 fullFactorRow62 full_factor_row57_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_57_62 :
    IntegerResidualGenerated.H0.EntryIdentity 57 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 62
    (-135399175439062260) (-11955175074975) (-70623353255025)
    (full_gram_row57_query 62) (full_residual_row57_query 62)
    complete_dot_57_62 (by decide +kernel)

theorem complete_dot_57_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 63 k) = (-70623359030748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 63
    fullFactorRow57 fullFactorRow63 full_factor_row57_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_57_63 :
    IntegerResidualGenerated.H0.EntryIdentity 57 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 63
    (-135399175439062260) (-881953163652) (-70623359030748)
    (full_gram_row57_query 63) (full_residual_row57_query 63)
    complete_dot_57_63 (by decide +kernel)

theorem complete_dot_57_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 64 k) = (-70623354074132) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 64
    fullFactorRow57 fullFactorRow64 full_factor_row57_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_57_64 :
    IntegerResidualGenerated.H0.EntryIdentity 57 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 64
    (-135399175439062260) (-10384782315468) (-70623354074132)
    (full_gram_row57_query 64) (full_residual_row57_query 64)
    complete_dot_57_64 (by decide +kernel)

theorem complete_dot_57_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 65 k) = (-70623358733239) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 65
    fullFactorRow57 factorRow65 full_factor_row57_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_57_65 :
    IntegerResidualGenerated.H0.EntryIdentity 57 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 65
    (-135399175439062260) (-1452337715961) (-70623358733239)
    (full_gram_row57_query 65) (full_residual_row57_query 65)
    complete_dot_57_65 (by decide +kernel)

theorem complete_dot_57_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 57 k * IntegerResidualGenerated.H0.cnum 66 k) = (-70623353950180) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 57 66
    fullFactorRow57 factorRow66 full_factor_row57_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_57_66 :
    IntegerResidualGenerated.H0.EntryIdentity 57 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 57 66
    (-135399175439062260) (-10622423213820) (-70623353950180)
    (full_gram_row57_query 66) (full_residual_row57_query 66)
    complete_dot_57_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_57_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 57 k) = 313169555363293 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 57
    fullFactorRow57 fullFactorRow57 full_factor_row57_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_57_57 :
    IntegerResidualGenerated.K0.EntryIdentity 57 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 57
    2268232945443962145 7219845210054152511 313169555363293
    (full_gram_row57_query 57) (full_residual_row57_query 57)
    complete_dot_57_57 (by decide +kernel)

theorem complete_dot_57_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 58 k) = (-112905102294430) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 58
    fullFactorRow57 fullFactorRow58 full_factor_row57_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_57_58 :
    IntegerResidualGenerated.K0.EntryIdentity 57 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 58
    (-815149241816210840) (-32708647075610) (-112905102294430)
    (full_gram_row57_query 58) (full_residual_row57_query 58)
    complete_dot_57_58 (by decide +kernel)

theorem complete_dot_57_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 59 k) = (-112905106570804) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 59
    fullFactorRow57 fullFactorRow59 full_factor_row57_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_57_59 :
    IntegerResidualGenerated.K0.EntryIdentity 57 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 59
    (-815149241816210840) (-1834197532508) (-112905106570804)
    (full_gram_row57_query 59) (full_residual_row57_query 59)
    complete_dot_57_59 (by decide +kernel)

theorem complete_dot_57_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 60 k) = (-112905106840046) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 60
    fullFactorRow57 fullFactorRow60 full_factor_row57_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_57_60 :
    IntegerResidualGenerated.K0.EntryIdentity 57 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 60
    (-815149241816210840) 109668589558 (-112905106840046)
    (full_gram_row57_query 60) (full_residual_row57_query 60)
    complete_dot_57_60 (by decide +kernel)

theorem complete_dot_57_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 61 k) = (-112905112016315) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 61
    fullFactorRow57 fullFactorRow61 full_factor_row57_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_57_61 :
    IntegerResidualGenerated.K0.EntryIdentity 57 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 61
    (-815149241816210840) 37481155756495 (-112905112016315)
    (full_gram_row57_query 61) (full_residual_row57_query 61)
    complete_dot_57_61 (by decide +kernel)

theorem complete_dot_57_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 62 k) = (-112905112468391) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 62
    fullFactorRow57 fullFactorRow62 full_factor_row57_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_57_62 :
    IntegerResidualGenerated.K0.EntryIdentity 57 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 62
    (-815149241816210840) 40745041855243 (-112905112468391)
    (full_gram_row57_query 62) (full_residual_row57_query 62)
    complete_dot_57_62 (by decide +kernel)

theorem complete_dot_57_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 63 k) = (-112905110685697) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 63
    fullFactorRow57 fullFactorRow63 full_factor_row57_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_57_63 :
    IntegerResidualGenerated.K0.EntryIdentity 57 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 63
    (-815149241816210840) 27874395846781 (-112905110685697)
    (full_gram_row57_query 63) (full_residual_row57_query 63)
    complete_dot_57_63 (by decide +kernel)

theorem complete_dot_57_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 64 k) = (-112905106277286) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 64
    fullFactorRow57 fullFactorRow64 full_factor_row57_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_57_64 :
    IntegerResidualGenerated.K0.EntryIdentity 57 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 64
    (-815149241816210840) (-3953330863922) (-112905106277286)
    (full_gram_row57_query 64) (full_residual_row57_query 64)
    complete_dot_57_64 (by decide +kernel)

theorem complete_dot_57_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 65 k) = (-112905107077356) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 65
    fullFactorRow57 fullFactorRow65 full_factor_row57_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_57_65 :
    IntegerResidualGenerated.K0.EntryIdentity 57 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 65
    (-815149241816210840) 1822992920188 (-112905107077356)
    (full_gram_row57_query 65) (full_residual_row57_query 65)
    complete_dot_57_65 (by decide +kernel)

theorem complete_dot_57_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 57 k * IntegerResidualGenerated.K0.cnum 66 k) = (-112905110481939) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 57 66
    fullFactorRow57 fullFactorRow66 full_factor_row57_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_57_66 :
    IntegerResidualGenerated.K0.EntryIdentity 57 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 57 66
    (-815149241816210840) 26403309339847 (-112905110481939)
    (full_gram_row57_query 66) (full_residual_row57_query 66)
    complete_dot_57_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
