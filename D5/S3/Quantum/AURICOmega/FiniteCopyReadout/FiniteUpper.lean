/- GID: D5/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteCopyReadout/FiniteUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tracing out the tail copies preserves the flagged shift realization. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.ProcessReconstruction.ReconstructionChannels
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.FlaggedMixture
noncomputable section
namespace FiniteCopyUpperBound
open scoped Matrix BigOperators CStarAlgebra
open D5.S3.Quantum.Entanglement.LocalObservationPartialTraceEquivalence (partialTraceFirst)
open FiniteCopyFlaggedReadout (exact_flagged_mixture)
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open FiniteCopyFlaggedReadout (normalizedParent flaggedProbability)
variable {I M : Type*} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Nonempty M]

def tailAndFirst (N : ℕ) : (Fin (N+1) → I) ≃ (Fin N → I) × I where
  toFun x := (fun i => x i.succ, x 0)
  invFun q := Fin.cons q.2 q.1
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  right_inv q := by
    rcases q with ⟨i,t⟩
    simp

def copies (N : ℕ) (X : Matrix I I ℂ) : Matrix (Fin N → I) (Fin N → I) ℂ :=
  fun a b => ∏ k, X (a k) (b k)

omit [DecidableEq I] in
theorem copies_trace (N : ℕ) (X : Matrix I I ℂ) : (copies N X).trace = X.trace^N := by
  simp only [Matrix.trace, Matrix.diag, copies]
  rw [← Fintype.prod_sum (fun (_ : Fin N) j => X j j)]
  simp

/-- The canonical discard channel on a unit-trace tensor preparation
returns the first copy. -/
theorem discard_tail_of_copies (N : ℕ) (X : Matrix I I ℂ) (trace : X.trace = 1) :
    CStarMatrix.ofMatrix.symm ((UnitaryReconstruction.discard
      (tailAndFirst (I := I) N)).toCompletelyPositiveMap (CStarMatrix.ofMatrix (copies (N+1) X))) = X := by
  rw [UnitaryReconstruction.discard_apply]
  ext i j
  simp only [partialTraceFirst, Matrix.submatrix_apply]
  have tail_trace : (copies N X).trace = 1 := by rw [copies_trace, trace, one_pow]
  have split (a b : Fin (N+1) → I) : copies (N+1) X a b =
      X (a 0) (b 0) * copies N X (Fin.tail a) (Fin.tail b) := by
    unfold copies
    rw [Fin.prod_univ_succ]
    rfl
  simp_rw [split]
  simp only [tailAndFirst, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.tail_cons]
  rw [← Finset.mul_sum]
  change X i j * (copies N X).trace = X i j
  rw [tail_trace, mul_one]

/-- Any positive number of copies suffices for the same labelled realization.
The channel uses the first marginal and then applies the orthogonally flagged shifts. -/
theorem exact_flagged_mixture_on_copies (N : ℕ) (p : M → Equiv.Perm I) (w : M → ℝ)
    (positive : ∀ m, 0 < w m) (mass : ∑ m, w m = 1) :
    ∃ Φ : QuantumChannel (Fin (N+1) → I) (I × M),
      ∀ (X : Matrix I I ℂ), X.trace = 1 →
        let Y := CStarMatrix.ofMatrix.symm (Φ.toCompletelyPositiveMap
          (CStarMatrix.ofMatrix (copies (N+1) X)))
        Y.trace = 1 ∧ ∀ i j, flaggedProbability Y i j =
          ∑ m, w m * normalizedParent X ((p m).symm i) ((p m).symm j) := by
  obtain ⟨one, law⟩ := exact_flagged_mixture p w positive mass
  let oneChannel : QuantumChannel I (I × M) :=
    ⟨one, fun X => (law (CStarMatrix.ofMatrix.symm X)).1⟩
  let first := UnitaryReconstruction.discard (tailAndFirst (I := I) N)
  refine ⟨oneChannel.comp first, fun X trace => ?_⟩
  have first_matrix := discard_tail_of_copies N X trace
  have reduction : first.toCompletelyPositiveMap (CStarMatrix.ofMatrix (copies (N+1) X)) =
      CStarMatrix.ofMatrix X := by
    exact CStarMatrix.ofMatrix.symm.injective (by simpa using first_matrix)
  change (CStarMatrix.ofMatrix.symm ((oneChannel.comp first).toCompletelyPositiveMap
    (CStarMatrix.ofMatrix (copies (N+1) X)))).trace = 1 ∧ _
  simp only [QuantumChannel.comp_apply, reduction, oneChannel]
  exact ⟨(law X).1.trans trace, (law X).2⟩

end FiniteCopyUpperBound
