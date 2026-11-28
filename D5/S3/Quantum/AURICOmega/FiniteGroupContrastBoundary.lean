/- GID: D5/S3/Quantum/AURICOmega/FiniteGroupContrastBoundary
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteGroupContrastBoundary
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify the rational signed boundary for finite bi-invariant PSD kernels. -/

import D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity
import Mathlib.Data.ZMod.Basic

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

section CyclicWitness

/-- The rational values of `(1 + cos (2πj/6)) / 2` on the six residues. -/
private def c6Value (j : ZMod 6) : ℚ := ![1, 3 / 4, 1 / 4, 0, 1 / 4, 3 / 4] j

private def c6Cos (j : ZMod 6) : ℚ := ![1, 1 / 2, -1 / 2, -1, -1 / 2, 1 / 2] j

private def c6SinScaled (j : ZMod 6) : ℚ := ![0, 1 / 2, 1 / 2, 0, -1 / 2, -1 / 2] j

/-- The rational circulant kernel on the additive group of residues modulo six. -/
private def c6Kernel : Matrix (ZMod 6) (ZMod 6) ℝ := fun i j ↦ c6Value (j - i)

private theorem c6_gram_table : ∀ a b : ZMod 6,
    c6Value (b - a) = (1 + c6Cos a * c6Cos b + 3 * (c6SinScaled a * c6SinScaled b)) / 2 := by
  decide +kernel

private theorem c6_psd : c6Kernel.PosSemidef := by
  let J : ZMod 6 → ℝ := fun _ ↦ 1
  let C : ZMod 6 → ℝ := fun j ↦ c6Cos j
  let S : ZMod 6 → ℝ := fun j ↦ c6SinScaled j
  have h_outer (u : ZMod 6 → ℝ) : (vecMulVec u u).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star u
  have hsum := (((h_outer J).add (h_outer C)).add
    ((h_outer S).smul (show (0 : ℝ) ≤ 3 by norm_num))).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  convert hsum using 1
  ext a b
  have hg := congrArg (fun q : ℚ => (q : ℝ)) (c6_gram_table a b)
  push_cast at hg
  simp only [c6Kernel, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul, J, C, S]
  rw [hg]
  ring

private theorem c6_normalized (a : ZMod 6) : c6Kernel a a = 1 := by
  have hz : c6Value 0 = 1 := by decide +kernel
  simp [c6Kernel, hz]

private theorem c6_nonnegative (a b : ZMod 6) : 0 ≤ c6Kernel a b := by
  have h : ∀ j : ZMod 6, 0 ≤ c6Value j := by decide +kernel
  exact Rat.cast_nonneg.mpr (h (b - a))

private theorem c6_separates (a b : ZMod 6) (hab : a ≠ b) : c6Kernel a b < 1 := by
  have h : ∀ j : ZMod 6, j ≠ 0 → c6Value j < 1 := by decide +kernel
  change (c6Value (b - a) : ℝ) < (1 : ℝ)
  exact_mod_cast h (b - a) (sub_ne_zero.mpr hab.symm)

private theorem realizable_of_c6 {t d : ℚ} (g h : ZMod 6)
    (ht : c6Value (g - 0) = t) (hd : c6Value (h - 0) - c6Value (h - g) = d) :
    Realizable t d := by
  have hzero : c6Value (3 - 0) = 0 := by decide +kernel
  refine ⟨Multiplicative (ZMod 6), inferInstance, inferInstance, c6Kernel,
    c6_psd, c6_normalized, c6_nonnegative, ?_, ?_, ?_,
    c6_separates, ⟨1, Multiplicative.ofAdd 3, ?_⟩,
    Multiplicative.ofAdd g, Multiplicative.ofAdd h, ?_, ?_⟩
  · intro c a b
    change c6Kernel (c.toAdd + a.toAdd) (c.toAdd + b.toAdd) = c6Kernel a.toAdd b.toAdd
    simp [c6Kernel, add_comm c.toAdd, add_sub_add_right_eq_sub]
  · intro c a b
    change c6Kernel (a.toAdd + c.toAdd) (b.toAdd + c.toAdd) = c6Kernel a.toAdd b.toAdd
    simp [c6Kernel, add_sub_add_right_eq_sub]
  · exact fun a b ↦ ⟨c6Value (b.toAdd - a.toAdd), rfl⟩
  · change (c6Value (3 - 0) : ℝ) = 0
    exact_mod_cast hzero
  · change (c6Value (g - 0) : ℝ) = (t : ℝ)
    exact_mod_cast ht
  · change (c6Value (h - 0) : ℝ) - (c6Value (h - g) : ℝ) = (d : ℝ)
    exact_mod_cast hd

/-- The same separated rational kernel on the six-cycle realizes each
of the five signed boundary pairs and attains zero. -/
private theorem realizable_of_boundary_pair {t d : ℚ}
    (h : (t = 0 ∧ (d = -1 ∨ d = 1)) ∨
      (t = 3 / 4 ∧ (d = -1 / 2 ∨ d = 1 / 2)) ∨ (t = 1 ∧ d = 0)) :
    Realizable t d := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact realizable_of_c6 3 3 (by decide +kernel) (by decide +kernel)
  · exact realizable_of_c6 3 0 (by decide +kernel) (by decide +kernel)
  · exact realizable_of_c6 1 2 (by decide +kernel) (by decide +kernel)
  · exact realizable_of_c6 1 5 (by decide +kernel) (by decide +kernel)
  · exact realizable_of_c6 0 3 (by decide +kernel) (by decide +kernel)

end CyclicWitness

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
