/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/QuarticPhaseMask
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/QuarticPhaseMask
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A shared quarter-turn mask reduces phase differences through four queries to the fourth moment. -/

import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

set_option autoImplicit false

open Complex MeasureTheory
open scoped BigOperators ComplexConjugate

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask

private noncomputable def root : ℂ := exp (2 * Real.pi * I / 9)

private theorem primitive : IsPrimitiveRoot root 9 :=
  isPrimitiveRoot_exp 9 (by decide)

private theorem root_norm : ‖root‖ = 1 := by
  rw [root, norm_exp]
  simp [mul_re, mul_im]

private theorem conj_root_mul : conj root * root = 1 := by
  rw [mul_comm, mul_conj, ← Complex.sq_norm, root_norm]
  norm_num

private theorem pow_conj_root (j : ℕ) : conj root^j * root^j = 1 := by
  rw [← mul_pow, conj_root_mul, one_pow]

private theorem paired_powers (k : ℕ) (a b : Fin 5) :
    (root^k)^a.val * conj ((root^k)^b.val) = (root^(a.val + 9 - b.val))^k := by
  have h₉ : root^9 = 1 := primitive.pow_eq_one
  have hne : root^(k*b.val) ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (by rw [root_norm]; norm_num))
  apply mul_right_cancel₀ hne
  rw [← pow_mul, ← pow_mul, map_pow, mul_assoc, pow_conj_root, mul_one, ← pow_mul, ← pow_add]
  have hidx : (a.val + 9 - b.val) * k + k * b.val = k*a.val + 9*k := by
    have hb : b.val ≤ a.val+9 := by omega
    rw [Nat.sub_mul, Nat.mul_comm k b.val, Nat.sub_add_cancel (Nat.mul_le_mul_right k hb), add_mul, Nat.mul_comm a.val k]
  rw [hidx, pow_add, pow_mul root 9 k, h₉, one_pow, mul_one]

private theorem sum_paired_powers (a b : Fin 5) :
    (∑ k ∈ Finset.range 9, (root^k)^a.val * conj ((root^k)^b.val)) =
      if a = b then (9 : ℂ) else 0 := by
  simp_rw [paired_powers]
  by_cases eq : a = b
  · subst b
    have hn : a.val + 9 - a.val = 9 := by omega
    simp [hn, primitive.pow_eq_one]
  · have ht : a.val + 9 - b.val < 18 := by omega
    have hp : 0 < a.val + 9 - b.val := by omega
    have not_nine : a.val + 9 - b.val ≠ 9 := fun h => eq (Fin.ext (by omega))
    have not_dvd : ¬ 9 ∣ a.val + 9 - b.val := by omega
    have hne : root^(a.val+9-b.val) ≠ 1 := fun h => not_dvd (primitive.dvd_of_pow_eq_one _ h)
    have pow9 : (root^(a.val+9-b.val))^9 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, primitive.pow_eq_one, one_pow]
    rw [ite_eq_right eq]
    exact (mul_right_cancel₀ (sub_ne_zero.mpr hne)) (by rw [geom_sum_mul, pow9, sub_self, zero_mul])

private theorem sum_normSq (c : Fin 5 → ℂ) :
    (∑ k ∈ Finset.range 9, (normSq (∑ a : Fin 5, (root^k)^a.val * c a) : ℂ)) =
      9 * ∑ a : Fin 5, (normSq (c a) : ℂ) := by
  simp only [← mul_conj, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  have factor (k : ℕ) (a b : Fin 5) :
      (root^k)^a.val * c a * (conj ((root^k)^b.val) * conj (c b)) =
        ((root^k)^a.val * conj ((root^k)^b.val)) * (c a * conj (c b)) := by ring
  simp_rw [factor]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_paired_powers, ite_mul, zero_mul]
  simp

/-- Constant unit output on the unit circle forces total squared coefficient mass one. -/
theorem coefficient_energy {ι : Type*} [Fintype ι] (coeff : Fin 5 → ι → ℂ)
    (normalized : ∀ z : ℂ, ‖z‖ = 1 →
      ∑ i, normSq (∑ a : Fin 5, z^a.val * coeff a i) = 1) :
    ∑ a : Fin 5, ∑ i, normSq (coeff a i) = 1 := by
  have all (k : ℕ) : ∑ i, normSq (∑ a : Fin 5, (root^k)^a.val * coeff a i) = 1 :=
    normalized _ (by rw [norm_pow, root_norm, one_pow])
  have h : (9 : ℂ) = 9 * ∑ i, ∑ a : Fin 5, (normSq (coeff a i) : ℂ) := by
    calc
      _ = ∑ k ∈ Finset.range 9, (1 : ℂ) := by simp
      _ = ∑ k ∈ Finset.range 9, ∑ i, (normSq (∑ a : Fin 5, (root^k)^a.val * coeff a i) : ℂ) := by
        apply Finset.sum_congr rfl
        intro k _
        exact_mod_cast (all k).symm
      _ = _ := by rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => sum_normSq (fun a => coeff a i)
  have h' : (1 : ℂ) = ∑ i, ∑ a : Fin 5, (normSq (coeff a i) : ℂ) :=
    mul_left_cancel₀ (by norm_num : (9 : ℂ) ≠ 0) ((mul_one (9 : ℂ)).trans h)
  rw [Finset.sum_comm] at h'
  exact_mod_cast h'.symm

private theorem I_pow_three : I^3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
private theorem I_pow_four : I^4 = 1 := by rw [pow_succ, I_pow_three, neg_mul, ← pow_two, I_sq, neg_neg]

private noncomputable def mask (k : Fin 4) : ℂ := I^k.val

/-- Averaging the four shared quarter turns preserves only the diagonal and the two degree-four corners. -/
private theorem mask_factor (a b : Fin 5) :
    (∑ k : Fin 4, mask k^a.val * conj (mask k^b.val)) =
      if a = b ∨ (a = 4 ∧ b = 0) ∨ (a = 0 ∧ b = 4) then 4 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ, mask, I_sq, I_pow_three, I_pow_four, map_pow,
      conj_I, pow_succ]

noncomputable def pairedMoment (a b : Fin 5) (z : ℂ) : ℂ :=
  (∑ k : Fin 4, (mask k*z)^a.val * conj ((mask k*z)^b.val)) / 4

/-- Shared masking acts on the actual random phase, so the matrix moments can be
computed before the outer average over any phase law. -/
theorem pairedMoment_eq (a b : Fin 5) (z : ℂ) (unit : ‖z‖ = 1) :
    pairedMoment a b z =
      if a = b then 1 else if a = 4 ∧ b = 0 then z^4 else if a = 0 ∧ b = 4 then conj (z^4) else 0 := by
  unfold pairedMoment
  have factor (k : Fin 4) : (mask k*z)^a.val * conj ((mask k*z)^b.val) =
      (mask k^a.val * conj (mask k^b.val)) * (z^a.val * conj (z^b.val)) := by
    simp only [mul_pow, map_mul]
    ring
  simp_rw [factor, ← Finset.sum_mul, mask_factor]
  have hunit : z * conj z = 1 := by
    rw [mul_conj, ← Complex.sq_norm, unit]
    norm_num
  by_cases eq : a = b
  · subst b
    simp only [true_or, ite_true, map_pow, ← mul_pow, hunit, one_pow]
    norm_num
  · by_cases plus : a = 4 ∧ b = 0
    · rcases plus with ⟨rfl,rfl⟩
      norm_num at eq ⊢
    · by_cases minus : a = 0 ∧ b = 4
      · rcases minus with ⟨rfl,rfl⟩
        norm_num at eq ⊢
      · simp [eq, plus, minus]

noncomputable def fourthMoment (μ : Measure ℂ) : ℂ := ∫ z, z^4 ∂μ
noncomputable def maskedMoment (μ : Measure ℂ) (a b : Fin 5) : ℂ :=
  ∫ z, pairedMoment a b z ∂μ

theorem maskedMoment_eq (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (unit : ∀ᵐ z ∂μ, ‖z‖ = 1) (a b : Fin 5) :
    maskedMoment μ a b = if a = b then 1 else
      if a = 4 ∧ b = 0 then fourthMoment μ else
        if a = 0 ∧ b = 4 then conj (fourthMoment μ) else 0 := by
  have evaluate : (∫ z, pairedMoment a b z ∂μ) = ∫ z,
      if a = b then (1:ℂ) else if a = 4 ∧ b = 0 then z^4 else
        if a = 0 ∧ b = 4 then conj (z^4) else 0 ∂μ := by
    apply integral_congr_ae
    filter_upwards [unit] with z hz
    exact pairedMoment_eq a b z hz
  unfold maskedMoment
  rw [evaluate]
  split_ifs <;> simp only [fourthMoment, integral_conj, integral_const, probReal_univ, one_smul, smul_zero]

noncomputable def averageContrast (μ ν : Measure ℂ) (r : Fin 5 → Fin 5 → ℂ) : ℂ :=
  ∑ a : Fin 5, ∑ b : Fin 5, (maskedMoment ν a b - maskedMoment μ a b) * r a b

/-- Under a common mask the averaged contrast through four queries is entirely
carried by the difference of fourth moments and its conjugate. -/
theorem averageContrast_eq (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (uμ : ∀ᵐ z ∂μ, ‖z‖=1) (uν : ∀ᵐ z ∂ν, ‖z‖=1) (r : Fin 5 → Fin 5 → ℂ) :
    averageContrast μ ν r =
      (fourthMoment ν - fourthMoment μ) * r 4 0 +
        conj (fourthMoment ν - fourthMoment μ) * r 0 4 := by
  unfold averageContrast
  have four_ne_zero : (4 : Fin 5) ≠ 0 := by decide
  have zero_ne_four := Ne.symm four_ne_zero
  have pair (a b : Fin 5) : (maskedMoment ν a b - maskedMoment μ a b) * r a b =
      (if a = 4 ∧ b = 0 then (fourthMoment ν - fourthMoment μ) * r a b else 0) +
      (if a = 0 ∧ b = 4 then conj (fourthMoment ν - fourthMoment μ) * r a b else 0) := by
    rw [maskedMoment_eq ν uν, maskedMoment_eq μ uμ]
    by_cases same : a=b
    · subst b
      have cross₁ : ¬(a=4 ∧ a=0) := fun h => four_ne_zero (h.1.symm.trans h.2)
      have cross₂ : ¬(a=0 ∧ a=4) := fun h => zero_ne_four (h.1.symm.trans h.2)
      simp [cross₁, cross₂]
    · by_cases plus : a=4 ∧ b=0
      · rcases plus with ⟨rfl,rfl⟩
        simp [four_ne_zero, zero_ne_four]
      · by_cases minus : a=0 ∧ b=4
        · rcases minus with ⟨rfl,rfl⟩
          simp [four_ne_zero, zero_ne_four]
        · simp [same, plus, minus]
  simp_rw [pair, Finset.sum_add_distrib]
  simp [ite_and, Finset.sum_ite_eq']

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask
