/- GID: D5/S3/Quantum/AURICOmega/FiniteCopyReadout/CyclicChildDimension
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteCopyReadout/CyclicChildDimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact child dimension for mixtures of distinct cyclic shifts. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.CyclicProbeReadouts
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.ProbeTensorCompatibility
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.FiniteUpper
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace FiniteCopyCyclicChildDimension
open scoped Matrix BigOperators CStarAlgebra ComplexOrder
open FiniteCopyCyclicProbeReadouts (actual_mixture_child_lower_bound)
open FiniteCopyProbeTensorCompatibility (probe_eq_identical_copies)
open FiniteCopyUpperBound (exact_flagged_mixture_on_copies)
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open FiniteCopyPhysicalLower (report action probe normalize)
open FiniteCopyCyclicProbeReadouts (target rayMatrix)
open FiniteCopyUpperBound (copies)
open FiniteCopyFlaggedReadout (flaggedProbability normalizedParent)
variable {d : ℕ} [NeZero d] {M H : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
  [Fintype H] [DecidableEq H]

private def cyclic (t : M ↪ ZMod d) (m : M) : Equiv.Perm (ZMod d) := Equiv.addRight (t m)

/-- For every positive copy count, any exact device on the stated finite
probes needs at least one child level per distinct cyclic shift. -/
theorem cyclic_probes_force_child_bound (N : ℕ) (t : M ↪ ZMod d) (w : M → ℝ)
    (positive : ∀ m, 0 < w m) (mass : ∑ m, w m = 1)
    (Φ : CompletelyPositiveMap (CStarMatrix (Fin (N+1) → ZMod d) (Fin (N+1) → ZMod d) ℂ)
      (CStarMatrix (ZMod d × H) (ZMod d × H) ℂ))
    (observations : ∀ z : ℂ, z = 0 ∨ z ^ (2*(N+1)+1) = 1 →
      let ρ := normalize (rayMatrix (0 : ZMod d) z)
      let Y := action Φ (copies (N+1) ρ)
      0 < Y.trace ∧ ∀ i j, report Y i j = target (cyclic t) w 0 z i j) :
    Fintype.card M ≤ Fintype.card H := by
  have distinct : Function.Injective (fun m => cyclic t m (0 : ZMod d)) := by
    simpa [cyclic] using t.injective
  apply actual_mixture_child_lower_bound 0 (cyclic t) distinct w positive mass Φ
  · intro z hz
    rw [probe_eq_identical_copies]
    exact (observations z hz).1
  · intro z hz i j
    rw [probe_eq_identical_copies]
    exact (observations z hz).2 i j

/-- A child with one level per shift works on all identical inputs. The
orthogonal flags realize the exact mixture with success probability one. -/
theorem cyclic_child_bound_attained (N : ℕ) (t : M ↪ ZMod d) (w : M → ℝ)
    (positive : ∀ m, 0 < w m) (mass : ∑ m, w m = 1) :
    ∃ Φ : QuantumChannel (Fin (N+1) → ZMod d) (ZMod d × M),
      ∀ (X : Matrix (ZMod d) (ZMod d) ℂ), X.trace = 1 →
        let Y := action Φ.toCompletelyPositiveMap (copies (N+1) X)
        Y.trace = 1 ∧ ∀ i j, flaggedProbability Y i j =
          ∑ m, w m * normalizedParent X (i-t m) (j-t m) := by
  obtain ⟨Φ, law⟩ := exact_flagged_mixture_on_copies N (cyclic t) w positive mass
  refine ⟨Φ, fun X trace => ?_⟩
  simpa [cyclic, action, sub_eq_add_neg] using law X trace


end FiniteCopyCyclicChildDimension
