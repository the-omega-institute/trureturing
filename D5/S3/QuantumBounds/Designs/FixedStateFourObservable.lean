/- GID: D5/S3/QuantumBounds/Designs/FixedStateFourObservable
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/FixedStateFourObservable
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Four-observable skew compression at a fixed density state. -/

import D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates
import D5.S3.QuantumBounds.Designs.FourObservableCompression
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The weighted covariance coordinates with their orthogonal-sum inner product. -/

noncomputable section

open scoped InnerProductSpace
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumBounds.Designs.FixedStateFourObservable

open FixedStateWeightedCoordinates (LivePair diagonalMean diagonalState)
open FixedStateObservableGram (pairing covariance alternating)
open D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition (DensityState)

variable {d : Type*} [Fintype d] [LinearOrder d]

private abbrev PairSpace (p : d → ℝ) := EuclideanSpace ℝ (LivePair p)

/-- The diagonal hyperplane and both lists of pair coordinates, with the sum inner product. -/
abbrev Space (p : d → ℝ) :=
  WithLp 2 ((diagonalMean p).ker × WithLp 2 (PairSpace p × PairSpace p))

private def spaceEquiv (p : d → ℝ) :
    Space p ≃ₗ[ℝ] FixedStateWeightedCoordinates.Coordinates p :=
  (WithLp.linearEquiv 2 ℝ _).trans
    ((LinearEquiv.refl ℝ _).prodCongr (WithLp.linearEquiv 2 ℝ _))

/-- The existing real-linear coordinate surjection into the orthogonal sum. -/
def observableCoordinates (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    selfAdjoint.submodule ℝ (Matrix d d ℂ) →ₗ[ℝ] Space p :=
  (spaceEquiv p).symm.toLinearMap ∘ₗ FixedStateWeightedCoordinates.coordinates p hp ht

/-- The oriented coefficient is the weight at the larger index minus the weight at the smaller. -/
def signedWeight (p : d → ℝ) (ij : LivePair p) : ℝ :=
  (p ij.1.1.2 - p ij.1.1.1) / (p ij.1.1.1 + p ij.1.1.2)

private def weightList (p : d → ℝ) (x : PairSpace p) : PairSpace p :=
  WithLp.toLp 2 (fun ij => signedWeight p ij * x ij)

private def block (p : d → ℝ) (x : Space p) : Space p :=
  WithLp.toLp 2 (0, WithLp.toLp 2 (weightList p x.snd.snd, -weightList p x.snd.fst))

/-- The block diagonal skew operator. Its sign agrees with the column convention
of compression, so the alternating form is the inner product with this map on the right. -/
def skewMap (p : d → ℝ) : Space p →ₗ[ℝ] Space p where
  toFun := block p
  map_add' x y := by
    apply (spaceEquiv p).injective
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : (diagonalMean p).ker) = 0 + 0
      simp
    · ext ij
      exact mul_add (signedWeight p ij) (x.snd.snd ij) (y.snd.snd ij)
    · ext ij
      change -(signedWeight p ij * (x.snd.fst ij + y.snd.fst ij)) =
        -(signedWeight p ij * x.snd.fst ij) + -(signedWeight p ij * y.snd.fst ij)
      rw [mul_add, neg_add]
  map_smul' c x := by
    apply (spaceEquiv p).injective
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : (diagonalMean p).ker) = c • 0
      simp
    · ext ij
      change signedWeight p ij * (c * x.snd.snd ij) = c * (signedWeight p ij * x.snd.snd ij)
      ring
    · ext ij
      change -(signedWeight p ij * (c * x.snd.fst ij)) = c * -(signedWeight p ij * x.snd.fst ij)
      ring

private theorem inner_skewMap (p : d → ℝ) (x y : Space p) :
    ⟪x, skewMap p y⟫_ℝ = ∑ ij : LivePair p, signedWeight p ij *
      (x.snd.fst ij * y.snd.snd ij - x.snd.snd ij * y.snd.fst ij) := by
  classical
  change ⟪x, block p y⟫_ℝ = _
  simp only [WithLp.prod_inner_apply, block, inner_zero_right,
    zero_add, PiLp.inner_apply, weightList, PiLp.neg_apply,
    RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  change x.snd.fst ij * (signedWeight p ij * y.snd.snd ij) +
    x.snd.snd ij * -(signedWeight p ij * y.snd.fst ij) = _
  ring

/-- The coordinate map preserves the real pairing and realizes the imaginary pairing
by the same skew operator that is compressed in the four-frame theorem. -/
theorem pairing_orthogonal_coordinates (p : d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (A B : selfAdjoint.submodule ℝ (Matrix d d ℂ)) :
    let x := observableCoordinates p hp ht A
    let y := observableCoordinates p hp ht B
    let z := pairing (diagonalState p hp ht) A.1 B.1
    z.re = ⟪x, y⟫_ℝ ∧ z.im = ⟪x, skewMap p y⟫_ℝ := by
  obtain ⟨hr, hi⟩ := FixedStateWeightedCoordinates.pairing_coordinates p hp ht A B
  refine ⟨?_, ?_⟩
  · rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    rw [hr, add_assoc]
    rfl
  · rw [inner_skewMap]
    exact hi

end D5.S3.QuantumBounds.Designs.FixedStateFourObservable
