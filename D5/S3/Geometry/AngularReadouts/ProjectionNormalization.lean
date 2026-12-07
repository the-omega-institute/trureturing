/- GID: D5/S3/Geometry/AngularReadouts/ProjectionNormalization
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ProjectionNormalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An isolated rational loop removes the clause power while keeping both reduced integers within the prescribed bit width. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralWitnessPolynomial
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Perm.Option

namespace D5.S3.Geometry.AngularReadouts.ProjectionNormalization

set_option autoImplicit false

/-- Adjoin an isolated vertex with loop weight `q`, using `zero` for the cross entries. -/
def loop {α E : Type*} (zero q : E) (B : Matrix α α E) :
    Matrix (Option α) (Option α) E :=
  Matrix.of fun i j => match i, j with
  | none, none => q
  | some i, some j => B i j
  | _, _ => zero

/-- Only permutations fixing the new vertex contribute to the permanent. -/
theorem permanent_loop {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (q : R) (B : Matrix α α R) :
    (loop 0 q B).permanent = q * B.permanent := by
  rw [Matrix.permanent, Finset.univ_perm_option]
  simp only [Finset.sum_map]
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp [loop]
  rw [← Finset.mul_sum]
  rfl

open ThreeLiteralWitnessPolynomial (Poly)

/-- The rational loop coefficient cancels the clause factor in the polynomial ring. -/
theorem normalize_pow_twelve {n : ℕ} (m : ℕ) (p : Poly n) :
    (MvPolynomial.C ((12^m : ℚ)⁻¹) : Poly n) * ((12 : Poly n)^m * p) = p := by
  have hcast : (MvPolynomial.C (12 : ℚ) : Poly n) = 12 := map_ofNat MvPolynomial.C 12
  have hnz : (12^m : ℚ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← mul_assoc, ← hcast, ← map_pow, ← map_mul, inv_mul_cancel₀ hnz, map_one, one_mul]

/-- The reduced numerator magnitude and denominator both fit the coefficient budget. -/
def Fits (m : Nat) (q : ℚ) : Prop :=
  q.num.natAbs < 2^(4*m+8) ∧ q.den < 2^(4*m+8)

theorem fits_small (m : ℕ) (z : ℤ) (hl : -2 ≤ z) (hu : z ≤ 5) :
    Fits m (z : ℚ) := by
  have hbound : (2 : ℕ)^8 ≤ 2^(4*m+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have habs : z.natAbs ≤ 5 := by omega
  simpa [Fits] using
    And.intro ((show z.natAbs < (2 : ℕ)^8 by omega).trans_le hbound)
      ((show 1 < (2 : ℕ)^8 by decide).trans_le hbound)

theorem fits_inverse (m : ℕ) : Fits m ((12^m : ℚ)⁻¹) := by
  have hpos : 0 < (12 : ℕ)^m := Nat.pow_pos (by decide)
  have hden : (12 : ℕ)^m < 2^(4*m+8) := calc
    (12 : ℕ)^m ≤ (2^4)^m := Nat.pow_le_pow_left (by decide) m
    _ = 2^(4*m) := (pow_mul _ _ _).symm
    _ < 2^(4*m+8) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcast : (((12 : ℕ)^m : ℕ) : ℚ) = (12^m : ℚ) := by norm_cast
  rw [← hcast, Fits, Rat.inv_natCast_num_of_pos hpos, Rat.inv_natCast_den_of_pos hpos]
  exact ⟨(Nat.succ_le_of_lt hpos).trans_lt hden, hden⟩

end D5.S3.Geometry.AngularReadouts.ProjectionNormalization
