/- GID: D5/S3/Quantum/AURICOmega/FiniteGroupContrastBoundary
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteGroupContrastBoundary
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify the rational signed boundary for finite bi-invariant PSD kernels. -/

import D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! The rational equality cases for the finite-group realization class in AURICOmega. -/

namespace D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary

open FiniteGroupContrastNecessity Matrix

/-- Realizability by a finite group with a normalized, nonnegative, bi-invariant
PSD matrix whose entries are rational, which separates points and attains zero. -/
def Realizable (t d : ℚ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (K : Matrix G G ℝ),
    K.PosSemidef ∧ (∀ a, K a a = 1) ∧ (∀ a b, 0 ≤ K a b) ∧
    (∀ c a b, K (c * a) (c * b) = K a b) ∧
    (∀ c a b, K (a * c) (b * c) = K a b) ∧
    (∀ a b, ∃ q : ℚ, K a b = q) ∧
    (∀ a b, a ≠ b → K a b < 1) ∧ (∃ a b, K a b = 0) ∧
    ∃ g h, K 1 g = (t : ℝ) ∧ K 1 h - K g h = (d : ℝ)

/-- A unit-modulus additive character gives an affine real Gram kernel. -/
private theorem posSemidef_character_kernel {A : Type*} [AddGroup A] [Finite A]
    (χ : AddChar A ℂ) (hχ : ∀ a, ‖χ a‖ = 1) :
    Matrix.PosSemidef (fun a b : A ↦ (1 + (χ (b - a)).re) / 2) := by
  let J : A → ℝ := fun _ ↦ 1
  let C : A → ℝ := fun a ↦ (χ a).re
  let S : A → ℝ := fun a ↦ (χ a).im
  have h_outer (u : A → ℝ) : (vecMulVec u u).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star u
  have hsum := (((h_outer J).add (h_outer C)).add (h_outer S)).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hgram : (fun a b : A ↦ (1 + (χ (b - a)).re) / 2) =
      (1 / 2 : ℝ) • (vecMulVec J J + vecMulVec C C + vecMulVec S S) := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul, J, C, S]
    rw [sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_inv, Complex.inv_eq_conj (hχ a),
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hgram]
  exact hsum

/-- One rational Gram kernel on the six-cycle realizes all five pairs. -/
private theorem realizable_of_boundary_pair {t d : ℚ}
    (h : (t = 0 ∧ (d = -1 ∨ d = 1)) ∨
      (t = 3 / 4 ∧ (d = -1 / 2 ∨ d = 1 / 2)) ∨ (t = 1 ∧ d = 0)) :
    Realizable t d := by
  let ζ : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hζ2 : ζ ^ 2 = ζ - 1 := by
    apply Complex.ext <;>
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, ζ] <;> nlinarith
  have hζ3 : ζ ^ 3 = -1 := by
    rw [show 3 = 2 + 1 by decide, pow_succ, hζ2]
    linear_combination hζ2
  have hζ4 : ζ ^ 4 = -ζ := by
    rw [show 4 = 3 + 1 by decide, pow_succ, hζ3, neg_one_mul]
  have hζ5 : ζ ^ 5 = 1 - ζ := by
    rw [show 5 = 4 + 1 by decide, pow_succ, hζ4]
    linear_combination -hζ2
  have hζ6 : ζ ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, hζ3]
    norm_num
  let χ := AddChar.zmodChar 6 hζ6
  let f : ZMod 6 → ℚ := ![1, 3 / 4, 1 / 4, 0, 1 / 4, 3 / 4]
  have hval (j : ZMod 6) : (1 + (χ j).re) / 2 = (f j : ℝ) := by
    rw [AddChar.zmodChar_apply]
    have hFin (k : Fin 6) : (1 + (ζ ^ k.val).re) / 2 =
        (![1, 3 / 4, 1 / 4, 0, 1 / 4, 3 / 4] k : ℚ) := by
      fin_cases k <;> norm_num [hζ2, hζ3, hζ4, hζ5, ζ, Complex.sub_re]
    exact hFin j
  let K : Matrix (ZMod 6) (ZMod 6) ℝ := fun a b ↦ f (b - a)
  have hPSD : K.PosSemidef := by
    have hχ (a : ZMod 6) : ‖χ a‖ = 1 := by
      rw [AddChar.zmodChar_apply, norm_pow,
        Complex.norm_eq_one_of_pow_eq_one hζ6 (by decide)]
      exact one_pow _
    have hgram : K = fun a b ↦ (1 + (χ (b - a)).re) / 2 :=
      Matrix.ext fun a b ↦ (hval (b - a)).symm
    rw [hgram]
    exact posSemidef_character_kernel χ hχ
  have hnorm : f 0 = 1 := by decide +kernel
  have hnonneg (j : ZMod 6) : 0 ≤ f j := by
    fin_cases j <;> decide +kernel
  have hsep (j : ZMod 6) (hj : j ≠ 0) : f j < 1 := by
    fin_cases j <;> first | exact (hj rfl).elim | decide +kernel
  have hzero : f (3 - 0) = 0 := by decide +kernel
  have realize (g h : ZMod 6)
      (ht : f (g - 0) = t) (hd : f (h - 0) - f (h - g) = d) :
      Realizable t d := by
    refine ⟨Multiplicative (ZMod 6), inferInstance, inferInstance, K,
      hPSD, ?_, ?_, ?_, ?_, ?_, ?_, ⟨1, Multiplicative.ofAdd 3, ?_⟩,
      Multiplicative.ofAdd g, Multiplicative.ofAdd h, ?_, ?_⟩
    · intro a
      change (f (a.toAdd - a.toAdd) : ℝ) = 1
      simp [hnorm]
    · exact fun a b ↦ Rat.cast_nonneg.mpr (hnonneg (b.toAdd - a.toAdd))
    · intro c a b
      change K (c.toAdd + a.toAdd) (c.toAdd + b.toAdd) = K a.toAdd b.toAdd
      simp [K, add_comm c.toAdd, add_sub_add_right_eq_sub]
    · intro c a b
      change K (a.toAdd + c.toAdd) (b.toAdd + c.toAdd) = K a.toAdd b.toAdd
      simp [K, add_sub_add_right_eq_sub]
    · exact fun a b ↦ ⟨f (b.toAdd - a.toAdd), rfl⟩
    · intro a b hab
      change (f (b.toAdd - a.toAdd) : ℝ) < 1
      exact_mod_cast hsep (b.toAdd - a.toAdd) (sub_ne_zero.mpr hab.symm)
    · change (f (3 - 0) : ℝ) = 0
      exact_mod_cast hzero
    · change (f (g - 0) : ℝ) = (t : ℝ)
      exact_mod_cast ht
    · change (f (h - 0) : ℝ) - (f (h - g) : ℝ) = (d : ℝ)
      exact_mod_cast hd
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact realize 3 3 (by decide +kernel) (by decide +kernel)
  · exact realize 3 0 (by decide +kernel) (by decide +kernel)
  · exact realize 1 2 (by decide +kernel) (by decide +kernel)
  · exact realize 1 5 (by decide +kernel) (by decide +kernel)
  · exact realize 0 3 (by decide +kernel) (by decide +kernel)

/-- The five signed overlaps and contrasts on the boundary of finite-group
realizability. The witnesses have rational entries, separate points, and attain zero. -/
theorem finite_group_contrast_boundary_iff (t d : ℚ) :
    (d ^ 2 = 1 - t ∧ Realizable t d) ↔
    (t = 0 ∧ (d = -1 ∨ d = 1)) ∨
    (t = 3 / 4 ∧ (d = -1 / 2 ∨ d = 1 / 2)) ∨ (t = 1 ∧ d = 0) := by
  constructor
  · rintro ⟨hbd, G, _, _, K, hPSD, hdiag, hnn, hl, hr, _, _, _, g, h, ht, hd⟩
    have hbdR : (d : ℝ) ^ 2 = 1 - K 1 g := by rw [ht]; exact_mod_cast hbd
    have hcases := signed_boundary_of_psd_of_reflected_nonneg K hPSD hdiag hl hr
      (hnn h (h⁻¹ * g)) hd.symm hbdR
    rw [ht] at hcases
    rcases hcases with ⟨hzero, hd⟩ | ⟨hthree, hd⟩ | ⟨hone, hd⟩
    · exact Or.inl ⟨by exact_mod_cast hzero, hd⟩
    · have hcast : ((3 / 4 : ℚ) : ℝ) = 3 / 4 := by norm_num
      exact Or.inr (Or.inl ⟨Rat.cast_injective (hthree.trans hcast.symm), hd⟩)
    · exact Or.inr (Or.inr ⟨by exact_mod_cast hone, hd⟩)
  · intro h
    refine ⟨?_, realizable_of_boundary_pair h⟩
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

end D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary
