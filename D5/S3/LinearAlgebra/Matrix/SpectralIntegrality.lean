/- GID: D5/S3/LinearAlgebra/Matrix/SpectralIntegrality
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/SpectralIntegrality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs]
   utility: none
   digest: Integrality of eigenvalues of integer matrices and divisibility of integral ratios. -/

import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum

/-! Algebraic integrality for spectra of finite integer matrices and their rational eigenvalues. -/

set_option autoImplicit false

open Matrix Polynomial

namespace D5.S3.LinearAlgebra.Matrix.SpectralIntegrality

variable {n K : Type*} [Fintype n] [DecidableEq n]
variable [Field K] [CharZero K]

omit [CharZero K] in
/-- An eigenvalue of a scalar-extended integer matrix is integral over the integers. -/
theorem integral_spectrum_integer_matrix (C : Matrix n n ℤ)
    {a : K} (ha : a ∈ spectrum K (C.map (Int.castRingHom K))) :
    IsIntegral ℤ a := by
  have h := Matrix.mem_spectrum_iff_isRoot_charpoly.mp ha
  rw [Matrix.charpoly_map] at h
  exact ⟨C.charpoly, C.charpoly_monic, by
    simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using h⟩

private theorem integer_of_rational_integral {q : ℚ} (hq : IsIntegral ℤ (q : K)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  exact IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_ratCast_iff.mp hq)

/-- An integral ratio of integers with nonzero denominator gives integer divisibility. -/
theorem rational_divisibility {x y : ℤ} (hy : y ≠ 0)
    (h : IsIntegral ℤ ((x : K) / (y : K))) : y ∣ x := by
  have h' : IsIntegral ℤ (((x : ℚ) / (y : ℚ) : ℚ) : K) := by
    simpa using h
  obtain ⟨z, hz⟩ := integer_of_rational_integral h'
  refine ⟨z, ?_⟩
  have hz' := (eq_div_iff (by exact_mod_cast hy : (y : ℚ) ≠ 0)).mp hz
  exact_mod_cast (show (x : ℚ) = (y : ℚ) * (z : ℚ) by rw [mul_comm, hz'])

/-- Entrywise divisibility of a matrix power forces divisibility of its original
integer eigenvalues when the power's exponent gives a strict valuation bound. -/
theorem spectrum_divisible_of_pow_entries [Nonempty n] [IsAlgClosed K]
    (A : Matrix n n ℤ) (p r m k : ℕ) [Fact p.Prime]
    (hgap : m * (r - 1) < k)
    (hspec : ∀ a ∈ spectrum K (A.map (Int.castRingHom K)), ∃ z : ℤ, a = (z : K))
    (hentry : ∀ x y, (p : ℤ) ^ k ∣ (A ^ m) x y) :
    ∀ a ∈ spectrum K (A.map (Int.castRingHom K)), ∃ z : ℤ, (p : ℤ) ^ r ∣ z ∧ a = (z : K) := by
  let B := A.map (Int.castRingHom K)
  classical
  let d := (p : ℤ) ^ k
  have hd : d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hdc : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  let Q : Matrix n n ℤ := fun x y => (hentry x y).choose
  have hQ : Q.map (Int.castRingHom K) = (d : K)⁻¹ • B ^ m := by
    dsimp only [B]
    rw [← Matrix.map_pow]
    ext x y
    change (Q x y : K) = (d : K)⁻¹ * ((A ^ m) x y : K)
    have hxy : ((A ^ m) x y : K) = (d : K) * (Q x y : K) := by
      exact_mod_cast (hentry x y).choose_spec
    rw [hxy, ← mul_assoc, inv_mul_cancel₀ hdc, one_mul]
  intro a ha
  obtain ⟨z, hz⟩ := hspec a ha
  refine ⟨z, ?_, hz⟩
  have hpow := spectrum.pow_mem_pow B m ha
  have hq : (d : K)⁻¹ * a ^ m ∈ spectrum K (Q.map (Int.castRingHom K)) := by
    rw [hQ, spectrum.smul_eq_smul _ _
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K (B ^ m))]
    exact ⟨a ^ m, hpow, rfl⟩
  have hint := integral_spectrum_integer_matrix Q hq
  rw [hz, ← Int.cast_pow, ← div_eq_inv_mul] at hint
  have hzpow : d ∣ z ^ m := rational_divisibility hd hint
  by_cases hzero : z = 0
  · simp [hzero]
  · have hv := ((padicValInt_dvd_iff k (z ^ m)).mp hzpow).resolve_left
      (pow_ne_zero _ hzero)
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow] at hv
    apply (padicValInt_dvd_iff r z).mpr
    right
    by_contra! hlt
    have hle : padicValNat p z.natAbs ≤ r - 1 := by
      change padicValNat p z.natAbs < r at hlt
      omega
    exact (not_le_of_gt hgap) (hv.trans (Nat.mul_le_mul_left m hle))

end D5.S3.LinearAlgebra.Matrix.SpectralIntegrality
