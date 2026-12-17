/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ExactChildDimension
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ExactChildDimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite table at index k requires exactly k plus one retained complex child levels. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.SymmetricFamily
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RankLowerBound
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading

open Matrix
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open scoped BigOperators ComplexConjugate ComplexOrder

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

/-- The finite rational table at index k is physically attainable with
h complex child levels exactly when k+1 ≤ h. -/
theorem exact_child_dimension (k h : ℕ) :
    DensityAttainable (H := Fin h) (fun a b => (rationalTable k a b : ℝ)) ↔ k+1 ≤ h := by
  obtain ⟨source⟩ := four_projections_exist k
  constructor
  · intro physical
    let p : CellLabel → CellLabel → ℝ := fun a b => (rationalTable k a b : ℝ)
    have normalized : ∑ a, ∑ b, p a b = 1 := rational_total k
    obtain ⟨G,pos,bound,paired⟩ :=
      (attainable_iff_rank_bounded_gram (H := Fin h) normalized).1 physical
    let e := Fintype.equivFin (CellLabel × Fin h)
    let eAlg := Matrix.reindexAlgEquiv ℂ ℂ e
    let A := fun a => eAlg (G a)
    apply lower_bound_of_matching_gram k h A (normalizedFactors source)
    · intro a
      exact (pos a).submatrix e.symm
    · intro a
      change (Matrix.reindex e e (G a)).rank ≤ h
      rw [Matrix.rank_reindex]
      simpa using bound a
    · exact fun a => (factor_positive source a).isHermitian
    · intro a b
      change trace (eAlg (G a) * eAlg (G b)) = _
      rw [← map_mul, Matrix.trace_map eAlg, paired, normalized_factor_trace]
      norm_cast
    · intro i
      rw [source_pair, source_pair]
    · exact source_sum source
    · exact nonzero_source_pair source
    · exact orthogonal_source_pair source
  · intro bound
    apply gram_to_density (H := Fin h) (rational_total k) (normalizedFactors source)
    · exact factor_positive source
    · intro a
      simpa using (projection_factor_rank source a).trans bound
    · intro a b
      rw [normalized_factor_trace]
      norm_cast

/-- No fixed number of child levels realizes every rational table in the family. -/
theorem no_uniform_child_dimension :
    ¬ ∃ h : ℕ, ∀ k : ℕ,
      DensityAttainable (H := Fin h) (fun a b => (rationalTable k a b : ℝ)) := by
  rintro ⟨h, realizable⟩
  exact (Nat.not_succ_le_self h) ((exact_child_dimension h h).1 (realizable h))

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
