/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingFlipsAndZeros
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingFlipsAndZeros
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixtures at flipped configurations, and the zero set of the tensor reading of N cells. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalComparison
import D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank

/-! Mixtures at flipped configurations and the zero set of the tensor reading.

Flipping a set `A` of cells of a configuration `x` gives a configuration whose value against `x`
under a mixture of cell overlaps does not depend on `x`: it is the sum of the weights with the signs
`(-1) ^ |S ∩ A|`, whatever the weights.

The tensor reading `(1 + ∏ a, ⟪x a, y a⟫) / 2` of `N` unit-quaternion cells vanishes exactly at the
configurations obtained by flipping an odd number of cells. For `N = 0` there are none. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalComparison (mixture_eq_one_iff)
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank (tensorReading)

variable {N : ℕ}

/-- Whatever the weights, the value of the mixture at a configuration `x` and its flip in the cells
of `A` is the sum of the weights with the signs `(-1) ^ |S ∩ A|`. -/
theorem mixture_mul_signFlip (c : Finset (Fin N) → ℝ) (x : Fin N → unitary ℍ[ℝ])
    (A : Finset (Fin N)) :
    mixture c x (x * signFlip A) = ∑ S, c S * (-1) ^ (S ∩ A).card := by
  have h := mixture_translate c x 1 1 (signFlip A)
  rwa [mul_one, mul_one, mul_one, mixture_one_flip] at h

/-- The tensor reading of `x` and `y` is zero exactly when `y` is obtained from `x` by flipping an
odd number of cells. -/
theorem tensorReading_eq_zero_iff (x y : Fin N → unitary ℍ[ℝ]) :
    tensorReading N x y = 0 ↔ ∃ A : Finset (Fin N), Odd A.card ∧ y = x * signFlip A := by
  set c : Finset (Fin N) → ℝ := fun S => if S = Finset.univ then 1 else 0 with hc
  have hm : ∀ u v, mixture c u v = ∏ a, ⟪(u a : ℍ[ℝ]), (v a : ℍ[ℝ])⟫_ℝ := fun u v => by
    simp [mixture, hc]
  have hflip : ∀ A, tensorReading N x (x * signFlip A) = 0 ↔ Odd A.card := by
    intro A
    rw [tensorReading, ← hm, mixture_mul_signFlip]
    rcases Nat.even_or_odd A.card with h | h
    · simp [hc, h.neg_one_pow, h]
    · simp [hc, h.neg_one_pow, h]
  refine ⟨fun h => ?_, fun ⟨A, hA, hy⟩ => hy ▸ (hflip A).mpr hA⟩
  have hp : ∏ a, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ = -1 := by
    rw [tensorReading] at h
    linarith
  obtain ⟨a₀⟩ : Nonempty (Fin N) := by
    by_contra hN
    rw [not_nonempty_iff] at hN
    norm_num at hp
  have h1 : mixture c x (y * signFlip {a₀}) = 1 := by
    have hs : ∀ a, ⟪(x a : ℍ[ℝ]), ((y * signFlip {a₀}) a : ℍ[ℝ])⟫_ℝ =
        ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ * if a = a₀ then -1 else 1 := fun a => by
      by_cases ha : a = a₀ <;> simp [signFlip, ha, Unitary.coe_neg, inner_neg_right]
    rw [hm, Finset.prod_congr rfl fun a _ => hs a, Finset.prod_mul_distrib, hp]
    simp
  obtain ⟨A, -, hA⟩ := (mixture_eq_one_iff (fun S => by rw [hc]; positivity) (by simp [hc])
    x _).mp h1
  have hy : ∀ a, y a = x a ∨ y a = -x a := by
    intro a
    have ha := hA a ⟨Finset.univ, Finset.mem_univ a, by simp [hc]⟩
    simp only [Pi.mul_apply, signFlip] at ha
    split_ifs at ha
    · exact Or.inl (by simpa using ha)
    · exact Or.inr (by simpa [neg_eq_iff_eq_neg] using ha)
    · exact Or.inr (by simpa using ha)
    · exact Or.inl (by simpa using ha)
  classical
  have hB : y = x * signFlip (Finset.univ.filter fun a => y a ≠ x a) := by
    funext a
    by_cases ha : y a = x a
    · simp [signFlip, ha]
    · simpa [signFlip, ha] using (hy a).resolve_left ha
  refine ⟨_, (hflip _).mp ?_, hB⟩
  rwa [← hB]

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingFlipsAndZeros
