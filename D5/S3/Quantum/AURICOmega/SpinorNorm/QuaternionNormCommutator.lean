/- GID: D5/S3/Quantum/AURICOmega/SpinorNorm/QuaternionNormCommutator
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/SpinorNorm/QuaternionNormCommutator
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Over an ordered field, quaternion commutators are exactly the norm-one quaternions, and norm squares detect scalar multiples of squares. -/

import Mathlib.Algebra.Quaternion
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.LinearCombination

/-!
Over a linearly ordered field `F`, the quaternions `ℍ[F]` form a division ring.
A quaternion has reduced norm one exactly when it is a multiplicative commutator, so the
commutators of the unit group are exactly the kernel of the norm, and two units have the same
norm exactly when every homomorphism of the unit group into a commutative monoid agrees on them.
A quaternion has square norm exactly when it is a scalar multiple of a square.
-/

namespace D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator

open Quaternion
open scoped commutatorElement

universe u

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Every quaternion is reflected onto its conjugate by a nonzero pure quaternion orthogonal to
its imaginary part. -/
private theorem exists_reflector (x : ℍ[F]) : ∃ u : ℍ[F], u ≠ 0 ∧ u * x = star x * u := by
  by_cases h : x.imI = 0 ∧ x.imJ = 0
  · refine ⟨⟨0, 1, 0, 0⟩, fun h0 => by simpa using congrArg QuaternionAlgebra.imI h0, ?_⟩
    obtain ⟨hb, hc⟩ := h
    ext <;> simp [hb, hc]
  · refine ⟨⟨0, x.imJ, -x.imI, 0⟩, fun h0 => h ?_, ?_⟩
    · have h1 := congrArg QuaternionAlgebra.imI h0
      have h2 := congrArg QuaternionAlgebra.imJ h0
      simp at h1 h2
      exact ⟨h2, h1⟩
    · ext <;> simp <;> ring

/-- A quaternion has norm one exactly when it is a commutator of two nonzero quaternions. -/
theorem normSq_eq_one_iff_commutator (q : ℍ[F]) :
    normSq q = 1 ↔ ∃ x u : ℍ[F], x ≠ 0 ∧ u ≠ 0 ∧ q = x * u * x⁻¹ * u⁻¹ := by
  constructor
  · intro hq
    by_cases hneg : q = -1
    · refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_, ?_, ?_⟩
      · intro h0; simpa using congrArg QuaternionAlgebra.imI h0
      · intro h0; simpa using congrArg QuaternionAlgebra.imJ h0
      · subst hneg
        have hi : (⟨0, 1, 0, 0⟩ : ℍ[F])⁻¹ = ⟨0, -1, 0, 0⟩ := by
          rw [inv_eq_of_mul_eq_one_right]; ext <;> simp
        have hj : (⟨0, 0, 1, 0⟩ : ℍ[F])⁻¹ = ⟨0, 0, -1, 0⟩ := by
          rw [inv_eq_of_mul_eq_one_right]; ext <;> simp
        rw [hi, hj]; ext <;> simp
    · set x : ℍ[F] := 1 + q with hx
      have hx0 : x ≠ 0 := by
        intro h0; apply hneg; rw [hx] at h0; exact (neg_eq_of_add_eq_zero_right h0).symm
      have hsx0 : star x ≠ 0 := star_ne_zero.mpr hx0
      have hqx : q * star x = x := by
        rw [hx, star_add, star_one, mul_add, mul_one, self_mul_star, hq, coe_one, add_comm]
      obtain ⟨u, hu0, hu⟩ := exists_reflector x
      refine ⟨x, u, hx0, hu0, ?_⟩
      have hq' : q = x * (star x)⁻¹ := by
        calc q = q * star x * (star x)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hsx0, mul_one]
          _ = x * (star x)⁻¹ := by rw [hqx]
      have hinv : x⁻¹ * u⁻¹ = u⁻¹ * (star x)⁻¹ := by
        rw [← mul_inv_rev, hu, mul_inv_rev]
      rw [mul_assoc (x * u), hinv, ← mul_assoc, mul_assoc x, mul_inv_cancel₀ hu0, mul_one, hq']
  · rintro ⟨x, u, hx, hu, rfl⟩
    have hx' : normSq x ≠ 0 := normSq_ne_zero.mpr hx
    have hu' : normSq u ≠ 0 := normSq_ne_zero.mpr hu
    simp only [map_mul, normSq_inv]
    rw [mul_right_comm (normSq x), mul_inv_cancel₀ hx', one_mul, mul_inv_cancel₀ hu']

/-- In the quaternion unit group, the commutators are exactly the elements of norm one. -/
theorem commutatorSet_units_eq_ker_normSq :
    commutatorSet (ℍ[F])ˣ =
      ((Units.map (normSq : ℍ[F] →*₀ F).toMonoidHom).ker : Set (ℍ[F])ˣ) := by
  ext g
  have hker : g ∈ ((Units.map (normSq : ℍ[F] →*₀ F).toMonoidHom).ker : Set (ℍ[F])ˣ) ↔
      normSq (g : ℍ[F]) = 1 := by
    simp [MonoidHom.mem_ker, Units.ext_iff]
  rw [hker, normSq_eq_one_iff_commutator, mem_commutatorSet_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, b, a.ne_zero, b.ne_zero, ?_⟩
    simp only [commutatorElement_def, Units.val_mul, Units.val_inv_eq_inv_val]
  · rintro ⟨x, u, hx, hu, hq⟩
    refine ⟨Units.mk0 x hx, Units.mk0 u hu, Units.ext ?_⟩
    rw [hq, commutatorElement_def]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]

/-- Every homomorphism from the quaternion unit group to a commutative monoid factors through
the norm. -/
theorem map_eq_of_normSq_eq {A : Type*} [CommMonoid A] (f : (ℍ[F])ˣ →* A) {g h : (ℍ[F])ˣ}
    (hgh : normSq (g : ℍ[F]) = normSq (h : ℍ[F])) : f g = f h := by
  have hh : normSq (h : ℍ[F]) ≠ 0 := normSq_ne_zero.mpr h.ne_zero
  have hmem : g * h⁻¹ ∈ commutatorSet (ℍ[F])ˣ := by
    rw [commutatorSet_units_eq_ker_normSq, SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff]
    simp [hgh, hh]
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.mp hmem
  have hone : f (g * h⁻¹) = 1 := by
    rw [← hab, commutatorElement_def, map_mul, map_mul, map_mul, mul_right_comm (f a),
      ← map_mul f a, mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]
  calc f g = f (g * h⁻¹ * h) := by rw [inv_mul_cancel_right]
    _ = f h := by rw [map_mul, hone, one_mul]

/-- Two quaternion units have the same norm exactly when every homomorphism to a commutative
monoid takes the same value on them. -/
theorem normSq_eq_iff_forall_map_eq (g h : (ℍ[F])ˣ) :
    normSq (g : ℍ[F]) = normSq (h : ℍ[F]) ↔
      ∀ {A : Type u} [CommMonoid A] (f : (ℍ[F])ˣ →* A), f g = f h := by
  refine ⟨fun hgh A _ f => map_eq_of_normSq_eq f hgh, fun H => ?_⟩
  simpa using H ((normSq : ℍ[F] →*₀ F).toMonoidHom.comp (Units.coeHom (ℍ[F])))

/-- A quaternion has square norm exactly when it is a scalar multiple of a square. -/
theorem isSquare_normSq_iff (q : ℍ[F]) :
    IsSquare (normSq q) ↔ ∃ (c : F) (x : ℍ[F]), q = c • (x * x) := by
  constructor
  · rintro ⟨n, hn⟩
    by_cases hq : q = -(n : ℍ[F])
    · exact ⟨-n, 1, by rw [hq, mul_one, ← coe_mul_eq_smul, mul_one, coe_neg]⟩
    · set x : ℍ[F] := (n : ℍ[F]) + q with hxdef
      have hx0 : x ≠ 0 := by
        intro h0; apply hq; rw [hxdef] at h0; exact eq_neg_of_add_eq_zero_right h0
      have hsq : x * x = (2 * (n + q.re)) • q := by
        have hn' : n * n = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
          rw [← hn, normSq_def']
        ext
        · simp [hxdef]; linear_combination hn'
        · simp [hxdef]; ring
        · simp [hxdef]; ring
        · simp [hxdef]; ring
      have hc : (2 * (n + q.re) : F) ≠ 0 := by
        intro h0; apply hx0; apply mul_self_eq_zero.mp; rw [hsq, h0, zero_smul]
      refine ⟨(2 * (n + q.re))⁻¹, x, ?_⟩
      rw [hsq, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨c, x, rfl⟩
    exact ⟨c * normSq x, by rw [normSq_smul, map_mul]; ring⟩

end D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator
