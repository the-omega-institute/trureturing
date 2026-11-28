/- GID: D5/S3/Quantum/AURICOmega/FiniteGroupContrastBoundary
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteGroupContrastBoundary
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify the rational signed boundary for finite bi-invariant PSD kernels. -/

import OmegaMath.Geometry.FiniteGroupContrastWitness

/-! The rational equality cases for the finite-group realization class in AURICOmega. -/

namespace D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary

open Omega.Geometry.FiniteGroupContrast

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
