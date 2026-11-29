/- GID: D5/S3/Zeros/FiniteBessel/TwoAverage
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/TwoAverage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A scalar identity for trivial and nontrivial finite character averages. -/
import OmegaBuild.Commands
import D5.S3.FiniteGroups.RegularRepresentation.RegularTrace
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

compile_only_with_mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open Matrix Finset Classical

namespace FiniteBesselTwoAverage

variable {G A : Type} [Group G] [Fintype G] [Group A] [Fintype A]

private theorem character_value_ne_zero (χ : A →* ℂ) (a : A) : χ a ≠ 0 := by
  intro h
  have hm := map_mul χ a a⁻¹
  simp only [mul_inv_cancel, map_one, h, zero_mul] at hm
  exact one_ne_zero hm

/-- The group homomorphism need not be injective. -/
def average (φ : A →* G) (χ : A →* ℂ) : MonoidAlgebra ℂ G :=
  (Fintype.card A : ℂ)⁻¹ •
    ∑ a : A, MonoidAlgebra.single (φ a) ((χ a)⁻¹)

private theorem average_eigen (φ : A →* G) (χ : A →* ℂ) (s : A) :
    MonoidAlgebra.single (φ s) 1 * average φ χ = χ s • average φ χ := by
  let f (a : A) := MonoidAlgebra.single (φ a) ((χ a)⁻¹)
  have hterm (a : A) : MonoidAlgebra.single (φ s) 1 * f a = χ s • f (s * a) := by
    simp only [f, map_mul, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.smul_single']
    congr 1
    field_simp [character_value_ne_zero χ s, character_value_ne_zero χ a]
  have hsum : MonoidAlgebra.single (φ s) 1 * ∑ a, f a = χ s • ∑ a, f a := by
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.smul_sum]
    exact congrArg (χ s • ·) (Equiv.sum_comp (Equiv.mulLeft s) f)
  change MonoidAlgebra.single (φ s) 1 *
      ((Fintype.card A : ℂ)⁻¹ • ∑ a, f a) =
    χ s • ((Fintype.card A : ℂ)⁻¹ • ∑ a, f a)
  rw [Algebra.mul_smul_comm, hsum]
  simp only [smul_smul, mul_comm]

/-- A twisted subgroup average is idempotent even after a noninjective group map. -/
theorem average_idempotent (φ : A →* G) (χ : A →* ℂ) :
    IsIdempotentElem (average φ χ) := by
  have hterm (a : A) :
      MonoidAlgebra.single (φ a) ((χ a)⁻¹) * average φ χ = average φ χ := by
    rw [show MonoidAlgebra.single (φ a) ((χ a)⁻¹) =
      (χ a)⁻¹ • MonoidAlgebra.single (φ a) 1 from by simp]
    rw [Algebra.smul_mul_assoc, average_eigen, smul_smul,
      inv_mul_cancel₀ (character_value_ne_zero χ a), one_smul]
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ((Fintype.card A : ℂ)⁻¹ •
    ∑ a : A, MonoidAlgebra.single (φ a) ((χ a)⁻¹)) * average φ χ = average φ χ
  rw [Algebra.smul_mul_assoc, Finset.sum_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hcard, one_smul]

private theorem commute_average (φ : A →* G) (χ : A →* ℂ)
    (y : MonoidAlgebra ℂ G)
    (hy : ∀ a, Commute y (MonoidAlgebra.single (φ a) 1)) :
    Commute y (average φ χ) := by
  change y * average φ χ = average φ χ * y
  simp only [average, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [show MonoidAlgebra.single (φ a) ((χ a)⁻¹) =
    (χ a)⁻¹ • MonoidAlgebra.single (φ a) 1 from by simp]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, (hy a).eq]

private theorem character_inverse_sum (χ : A →* ℂ) (hχ : χ ≠ 1) :
    (∑ a : A, (χ a)⁻¹) = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, χ s ≠ 1 := by
    by_contra h
    apply hχ
    ext s
    exact not_not.mp (fun hs ↦ h ⟨s, hs⟩)
  have hsum : (∑ a : A, χ a) = χ s * ∑ a : A, χ a := by
    calc
      _ = ∑ a : A, χ (s * a) := (Equiv.sum_comp (Equiv.mulLeft s) (fun a : A ↦ χ a)).symm
      _ = _ := by simp only [map_mul, Finset.mul_sum]
  have hz : (χ s - 1) * ∑ a : A, χ a = 0 := by
    rw [sub_mul, one_mul, ← hsum, sub_self]
  have hzero := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)
  simpa using (Equiv.sum_comp (Equiv.inv A) (fun a : A ↦ χ a)).trans hzero

private theorem coeff_mul_average (φ : A →* G) (χ : A →* ℂ)
    (y : MonoidAlgebra ℂ G) :
    (y * average φ χ).coeff 1 = (Fintype.card A : ℂ)⁻¹ *
      ∑ a : A, (χ a)⁻¹ * (y * MonoidAlgebra.single (φ a) 1).coeff 1 := by
  simp [average, Algebra.mul_smul_comm, Finset.mul_sum, MonoidAlgebra.coeff_sum,
    Finsupp.finset_sum_apply, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_mul_single_apply, mul_comm]

/-- Flatness off the identity is enough for the exact scalar identity. Neither the map
nor the subgroup character is identified abstractly with another object. -/
theorem two_average_identity_of_flat (φ : A →* G) (χ : A →* ℂ) (hχ : χ ≠ 1)
    (y : MonoidAlgebra ℂ G) (t : ℂ)
    (hflat : ∀ a : A, a ≠ 1 → (y * MonoidAlgebra.single (φ a) 1).coeff 1 = t) :
    y.coeff 1 = (y * average φ 1).coeff 1 +
      ((Fintype.card A : ℂ) - 1) * (y * average φ χ).coeff 1 := by
  let f (a : A) := (y * MonoidAlgebra.single (φ a) 1).coeff 1
  have hf (a : A) : f a = t + if a = 1 then y.coeff 1 - t else 0 := by
    by_cases ha : a = 1
    · subst a
      simp [f]
    · rw [if_neg ha, add_zero]
      exact hflat a ha
  have htriv : (∑ a : A, f a) =
      (Fintype.card A : ℂ) * t + (y.coeff 1 - t) := by
    simp only [hf, Finset.sum_add_distrib]
    simp [nsmul_eq_mul]
  have hweighted : (∑ a : A, (χ a)⁻¹ * f a) = y.coeff 1 - t := by
    simp only [hf, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, character_inverse_sum χ hχ, zero_mul, zero_add]
    simp
  rw [coeff_mul_average, coeff_mul_average]
  simp only [MonoidHom.one_apply, inv_one, one_mul]
  change y.coeff 1 = (Fintype.card A : ℂ)⁻¹ * (∑ a : A, f a) +
    ((Fintype.card A : ℂ) - 1) *
      ((Fintype.card A : ℂ)⁻¹ * ∑ a : A, (χ a)⁻¹ * f a)
  rw [htriv, hweighted]
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]
  ring

private theorem idempotent_coeff_one {y : MonoidAlgebra ℂ G} (hy : IsIdempotentElem y) :
    (y.coeff 1).im = 0 ∧ 0 ≤ (y.coeff 1).re := by
  let L : Module.End ℂ (MonoidAlgebra ℂ G) :=
    Algebra.lmul ℂ (MonoidAlgebra ℂ G) y
  have hL : IsIdempotentElem L := hy.map (Algebra.lmul ℂ (MonoidAlgebra ℂ G))
  have htrace := LinearMap.IsProj.trace
    ((LinearMap.isProj_range_iff_isIdempotentElem L).2 hL)
  have hregular : LinearMap.trace ℂ (MonoidAlgebra ℂ G) L =
      (Fintype.card G : ℂ) * y.coeff 1 := by
    simpa [L] using
      D5.S3.FiniteGroups.RegularRepresentation.RegularTrace.trace_lmul_list_prod
        ([y] : List (MonoidAlgebra ℂ G))
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : y.coeff 1 =
      (Module.finrank ℂ (LinearMap.range L) : ℂ) / (Fintype.card G : ℂ) := by
    apply (eq_div_iff hcard).2
    simpa only [mul_comm] using hregular.symm.trans htrace
  constructor
  · rw [heq]
    simp [Complex.div_im]
  · rw [heq]
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      zero_mul, add_zero, Complex.normSq_natCast]
    positivity

/-- Relative commutation with the row subgroup is sufficient; full centrality of y is
not required and is not preserved or assumed in a later iteration. -/
theorem two_average_bound_of_flat (φ : A →* G) (χ : A →* ℂ) (hχ : χ ≠ 1)
    (y : MonoidAlgebra ℂ G) (hy : IsIdempotentElem y)
    (hcomm : ∀ a, Commute y (MonoidAlgebra.single (φ a) 1)) (t : ℂ)
    (hflat : ∀ a : A, a ≠ 1 → (y * MonoidAlgebra.single (φ a) 1).coeff 1 = t) :
    ((y * average φ χ).coeff 1).im = 0 ∧
      0 ≤ ((y * average φ χ).coeff 1).re ∧
      ((Fintype.card A : ℝ) - 1) * ((y * average φ χ).coeff 1).re ≤ (y.coeff 1).re := by
  have hχidem : IsIdempotentElem (y * average φ χ) :=
    IsIdempotentElem.mul_of_commute (commute_average φ χ y hcomm) hy
      (average_idempotent φ χ)
  have h0idem : IsIdempotentElem (y * average φ 1) :=
    IsIdempotentElem.mul_of_commute (commute_average φ 1 y hcomm) hy
      (average_idempotent φ 1)
  obtain ⟨him, hnonneg⟩ := idempotent_coeff_one hχidem
  have h0 := (idempotent_coeff_one h0idem).2
  have heq := congrArg Complex.re (two_average_identity_of_flat φ χ hχ y t hflat)
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.natCast_re,
    Complex.one_re, him, mul_zero, sub_zero] at heq
  exact ⟨him, hnonneg, by linarith⟩

end FiniteBesselTwoAverage
