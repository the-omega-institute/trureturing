/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/MagicCoefficients
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Magic Coefficients for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.WeightedLatticeCount
import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.DecorationCardinality
import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.NeighborhoodFamilies

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators
open D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup (ehrhart)

namespace ThawinrakRegroup

/-- A polynomial counts the lattice points in every natural dilate of the given set. -/
def CountsDilates {n : ℕ} (Q : Set (Fin n → ℝ)) (E : ℚ[X]) : Prop :=
  ∀ t : ℕ, E.eval (t : ℚ) = (ehrhart Q t : ℚ)

/-- The polynomial counts the actual dilates, and the magic coefficients count
global decorated permutations through their statistic. -/
theorem problem64 {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (N : Fin n ⊕ A → Finset (Fin n)) (hN : Diagonal N) (v : A → ℕ)
    (postnikov14 : Postnikov14) :
    CountsDilates (graphPolytope N v) (ehrhartPolynomial N v) ∧
    ehrhartPolynomial N v = magicExpansion n (finalMagic N v) ∧
    (finalMagic N v).natDegree ≤ n ∧
    ∀ i : ℕ, (n.factorial : ℚ) * (finalMagic N v).coeff i =
      (Nat.card {d : DecoratedPermutation N v // statistic d = i} : ℚ) := by
  have hraw := rawMagic_eq_final N hN v postnikov13 postnikov14
  refine ⟨ehrhartPolynomial_counts_actual N hN v postnikov14, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      ehrhart_eq_regrouped_expansion N hN v postnikov13 postnikov14
  · simpa only [← hraw, Fintype.card_fin] using rawMagic_degree N v
  · intro i
    simpa only [Fintype.card_fin] using finalMagic_coeff_card N v i

/-- Uniqueness binds the result to any polynomial presented as the source's
Ehrhart polynomial and any normalized magic expansion of degree at most n. -/
theorem problem64_coefficients {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (N : Fin n ⊕ A → Finset (Fin n)) (hN : Diagonal N) (v : A → ℕ)
    (postnikov14 : Postnikov14) (E p : ℚ[X])
    (hE : CountsDilates (graphPolytope N v) E)
    (hp : p.natDegree ≤ n) (hmagic : E = magicExpansion n p) (i : ℕ) :
    (n.factorial : ℚ) * p.coeff i =
      (Nat.card {d : DecoratedPermutation N v // statistic d = i} : ℚ) := by
  obtain ⟨hcounts, he, hd, hc⟩ := problem64 N hN v postnikov14
  have hpoly : E = ehrhartPolynomial N v := by
    apply Polynomial.eq_of_infinite_eval_eq
    let f (t : ℕ) : ℚ := t
    apply (Set.infinite_range_of_injective (show Function.Injective f from Nat.cast_injective)).mono
    rintro _ ⟨t, rfl⟩
    exact (hE t).trans (hcounts t).symm
  have h := magicExpansion_injective n hp hd (hmagic.symm.trans (hpoly.trans he))
  rw [h]
  exact hc i

end ThawinrakRegroup
