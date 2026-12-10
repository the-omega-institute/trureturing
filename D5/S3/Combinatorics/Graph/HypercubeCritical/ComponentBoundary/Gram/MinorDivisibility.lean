/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Gram/MinorDivisibility
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Gram/MinorDivisibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff]
   utility: none
   digest: A determinantal root divides the highest surviving principal-minor sum. -/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Div

/-! Rank-sensitive divisibility for Gram matrices and general square matrices. -/

set_option autoImplicit false

public section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility

open scoped BigOperators Matrix
open Polynomial

universe u v

variable {R : Type u} {ι : Type v} [CommRing R] [IsDomain R]
  [Fintype ι] [DecidableEq ι]

omit [IsDomain R] in
private theorem charpoly_X_pow_dvd (G : Matrix ι ι R) (r : ℕ)
    (hvanish : ∀ s : Finset ι, r < s.card →
      (G.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det = 0) :
    (X : R[X]) ^ (Fintype.card ι - r) ∣ G.charpoly := by
  classical
  apply X_pow_dvd_iff.mpr
  intro d hd
  have hdn : d ≤ Fintype.card ι := by omega
  have hc := G.charpoly_coeff_eq_sum_minors (Fintype.card ι - d) (by omega)
  rw [Nat.sub_sub_self hdn] at hc
  rw [hc]
  suffices (∑ s ∈ Finset.univ.powersetCard (Fintype.card ι - d),
      (G.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det) = 0 by
    rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro s hs
  apply hvanish s
  have hsCard := (Finset.mem_powersetCard.mp hs).2
  omega

/-- If all principal minors above size `r` vanish, a root of `det (t I - G)`
divides the size-`r` principal-minor sum. A zero root is allowed when `r` is
at least the matrix size. The matrix need not be symmetric, and `r` need
not be its exact rank. -/
theorem principal_minor_sum_dvd_of_det_sub_eq_zero (G : Matrix ι ι R) (q : R) (r : ℕ)
    (hq : q ≠ 0 ∨ Fintype.card ι ≤ r)
    (hroot : (q • (1 : Matrix ι ι R) - G).det = 0)
    (hvanish : ∀ s : Finset ι, r < s.card →
      (G.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det = 0) :
    q ∣ ∑ s ∈ Finset.univ.powersetCard r,
      (G.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  classical
  by_cases hr : r ≤ Fintype.card ι
  · obtain ⟨p, hp⟩ := charpoly_X_pow_dvd G r hvanish
    have heval : G.charpoly.eval q = 0 := by
      simpa only [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
        using hroot
    have hpRoot : p.IsRoot q := by
      rw [hp, eval_mul, eval_pow, eval_X] at heval
      apply (mul_eq_zero.mp heval).resolve_left
      rcases hq with hq | hqr
      · exact pow_ne_zero _ hq
      · rw [Nat.sub_eq_zero_of_le hqr, pow_zero]
        exact one_ne_zero
    have hc : G.charpoly.coeff (Fintype.card ι - r) = p.coeff 0 := by
      rw [hp]
      simpa using coeff_X_pow_mul p (Fintype.card ι - r) 0
    have hdiv := hpRoot.dvd_coeff_zero
    rw [← hc, G.charpoly_coeff_eq_sum_minors r hr] at hdiv
    have hu : IsUnit ((-1 : R) ^ r) := ((isUnit_one : IsUnit (1 : R)).neg).pow r
    exact (hu.dvd_mul_left).mp hdiv
  · rw [Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge hr)]
    simp

#print axioms principal_minor_sum_dvd_of_det_sub_eq_zero

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility
