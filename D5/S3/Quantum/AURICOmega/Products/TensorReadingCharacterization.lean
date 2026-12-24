/- GID: D5/S3/Quantum/AURICOmega/Products/TensorReadingCharacterization
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/TensorReadingCharacterization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For N >= 1 the tensor reading is the marginal reading with 2 kappa - 1 a Gram kernel. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
import D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank

/-! The tensor reading among the marginal readings.

The single-cell reading is `(1 + ⟪u, v⟫) / 2`: one half plus one half of a Gram kernel. For
`N ≥ 1` cells the tensor reading `(1 + ∏ₐ ⟪xₐ, yₐ⟫) / 2` is the only marginal reading `κ` of this
shape, that is, with `2 κ - 1` of nonnegative finite Gram forms. It is also the only marginal
reading whose values at the `2 ^ N` flip configurations have mean at least one half; for every
marginal reading this mean is the weight of the empty set, which is at most one half by the
fair-law condition at any cell. In the first characterization the Gram forms of `κ` itself need
not be assumed, since `κ` is the mean of `2 κ - 1` and the constant one. The hypothesis `N ≥ 1`
is needed: for `N = 0` every constant `κ ≥ 1 / 2` satisfies the first two conditions, and the
tensor reading is the constant one. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank

/-- Weights supported on the empty set and the full set of cells define the function
`c ∅ + c univ * ∏ₐ ⟪xₐ, yₐ⟫`. -/
private theorem mixture_eq_of_support {N : ℕ} (hN : 1 ≤ N) (c : Finset (Fin N) → ℝ)
    (hc : ∀ S, S ≠ ∅ → S ≠ Finset.univ → c S = 0) (x y : Fin N → unitary ℍ[ℝ]) :
    mixture c x y = c ∅ + c Finset.univ * ∏ a, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hne : (∅ : Finset (Fin N)) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  unfold mixture
  rw [Finset.sum_eq_add ∅ Finset.univ hne
    (fun S _ hS => by rw [hc S hS.1 hS.2, zero_mul]) (by simp) (by simp)]
  simp only [Finset.prod_empty, mul_one]

/-- For `N ≥ 1` the following are equivalent for a function `κ` of two configurations: `κ` is
invariant under two-sided translation, reads a configuration that differs from the configuration
of ones in one cell as that cell alone, and `2 κ - 1` has nonnegative finite Gram forms; `κ` is a
marginal reading whose values at the `2 ^ N` flip configurations have mean at least one half;
`κ` is the tensor reading. -/
theorem tfae_tensorReading {N : ℕ} (hN : 1 ≤ N)
    (κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ) :
    List.TFAE [
      (∀ g h x y : Fin N → unitary ℍ[ℝ], κ (g * x * h) (g * y * h) = κ x y) ∧
        (∀ (a : Fin N) (v : unitary ℍ[ℝ]),
          κ 1 (Pi.mulSingle a v) = quaternionModel.kappa 1 v) ∧
        ∀ (n : ℕ) (p : Fin n → Fin N → unitary ℍ[ℝ]) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * (2 * κ (p i) (p j) - 1),
      IsMarginalReading κ ∧ 2 ^ N ≤ 2 * ∑ A : Finset (Fin N), κ 1 (signFlip A),
      κ = tensorReading N] := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hne : (∅ : Finset (Fin N)) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  have a0 : Fin N := ⟨0, hN⟩
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  tfae_have 1 → 2 := by
    rintro ⟨hT, hM, hg⟩
    have hG : ∀ (n : ℕ) (p : Fin n → Fin N → unitary ℍ[ℝ]) (c : Fin n → ℝ),
        0 ≤ ∑ i, ∑ j, c i * c j * κ (p i) (p j) := by
      intro n p c
      have e : ∑ i, ∑ j, c i * c j * κ (p i) (p j) =
          (∑ i, ∑ j, c i * c j * (2 * κ (p i) (p j) - 1) + (∑ i, c i) * ∑ j, c j) / 2 := by
        rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      linarith [hg n p c, mul_self_nonneg (∑ i, c i)]
    have hκ : IsMarginalReading κ := ⟨hT, hG, hM⟩
    refine ⟨hκ, ?_⟩
    obtain ⟨c, -, rfl⟩ := ((isMarginalReading_iff κ).mp hκ).exists
    have h1 := gram_nonneg_of_fintype (K := fun x y => 2 * mixture c x y - 1) hg
      (signFlip (N := N)) (fun _ => (1 : ℝ))
    have h2 := sum_flip_mixture c ∅
    simp only [Finset.empty_inter, Finset.card_empty, pow_zero, one_mul] at h2
    have h3 : ∑ A : Finset (Fin N), ∑ B : Finset (Fin N),
        (1 : ℝ) * 1 * (2 * mixture c (signFlip A) (signFlip B) - 1) =
          2 * (4 ^ N * c ∅) - 4 ^ N := by
      rw [← h2]
      simp only [one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      have h4 : (4 : ℝ) ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
      rw [h4]
    rw [h3] at h1
    have h4 : (0 : ℝ) < 4 ^ N := by positivity
    have hge : 1 / 2 ≤ c ∅ := by nlinarith
    have h5 := sum_mixture_one_flip c ∅
    simp only [Finset.empty_inter, Finset.card_empty, pow_zero, one_mul] at h5
    rw [h5]
    nlinarith
  tfae_have 2 → 3 := by
    rintro ⟨hκ, hsum⟩
    obtain ⟨c, hc, rfl⟩ := ((isMarginalReading_iff κ).mp hκ).exists
    have h5 := sum_mixture_one_flip c ∅
    simp only [Finset.empty_inter, Finset.card_empty, pow_zero, one_mul] at h5
    rw [h5] at hsum
    have hge : 1 / 2 ≤ c ∅ := by nlinarith
    have hnot : ∀ a, c ∅ = 1 / 2 ∧ ∀ S, a ∉ S → S ≠ ∅ → c S = 0 := by
      intro a
      have hs := hc.sum_notMem a
      have hmem : (∅ : Finset (Fin N)) ∈ Finset.univ.filter (fun S => a ∉ S) := by simp
      rw [← Finset.add_sum_erase _ _ hmem] at hs
      have hr : 0 ≤ ∑ S ∈ (Finset.univ.filter (fun S => a ∉ S)).erase ∅, c S :=
        Finset.sum_nonneg fun S _ => hc.nonneg S
      refine ⟨by linarith, fun S haS hS => ?_⟩
      have hz : ∑ S ∈ (Finset.univ.filter (fun S => a ∉ S)).erase ∅, c S = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun S _ => hc.nonneg S).mp hz S
        (Finset.mem_erase.mpr ⟨hS, by simpa using haS⟩)
    have hsupp : ∀ S, S ≠ ∅ → S ≠ Finset.univ → c S = 0 := by
      intro S hS hSu
      obtain ⟨a, ha⟩ := not_forall.mp fun h => hSu (Finset.eq_univ_iff_forall.mpr h)
      exact (hnot a).2 S ha hS
    have hu : c Finset.univ = 1 / 2 := by
      have hs := hc.sum_mem a0
      rwa [Finset.sum_eq_single_of_mem Finset.univ (by simp)
        (fun S hS hSu => hsupp S (Finset.nonempty_iff_ne_empty.mp
          ⟨a0, (Finset.mem_filter.mp hS).2⟩) hSu)] at hs
    funext x y
    rw [mixture_eq_of_support hN c hsupp, (hnot a0).1, hu]
    unfold tensorReading
    ring
  tfae_have 3 → 1 := by
    rintro rfl
    set c₀ : Finset (Fin N) → ℝ := fun S =>
      if S = ∅ then 1 / 2 else if S = Finset.univ then 1 / 2 else 0 with hc₀
    have hsupp : ∀ S, S ≠ ∅ → S ≠ Finset.univ → c₀ S = 0 := by
      intro S hS hSu
      simp [hc₀, hS, hSu]
    have he : c₀ ∅ = 1 / 2 := by simp [hc₀]
    have hu : c₀ Finset.univ = 1 / 2 := by simp [hc₀, hne.symm]
    have heq : tensorReading N = mixture c₀ := by
      funext x y
      rw [mixture_eq_of_support hN c₀ hsupp, he, hu]
      unfold tensorReading
      ring
    have hfair : IsFairLaw c₀ := by
      refine ⟨fun S => ?_, fun a => ?_, fun a => ?_⟩
      · simp only [hc₀]
        split_ifs <;> norm_num
      · rw [Finset.sum_eq_single_of_mem Finset.univ (by simp)
          (fun S hS hSu => hsupp S (Finset.nonempty_iff_ne_empty.mp
            ⟨a, (Finset.mem_filter.mp hS).2⟩) hSu), hu]
      · rw [Finset.sum_eq_single_of_mem (s := Finset.univ.filter fun S => a ∉ S) ∅ (by simp)
          (fun S hS hSe => hsupp S hSe fun h => (Finset.mem_filter.mp hS).2
            (h ▸ Finset.mem_univ a)), he]
    have hκ : IsMarginalReading (tensorReading N) := by
      rw [heq]
      exact hfair.isMarginalReading_mixture
    refine ⟨hκ.translate, hκ.marginal, fun n p c => ?_⟩
    refine le_of_le_of_eq (gram_prod_inner_nonneg Finset.univ n p c) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold tensorReading
    ring
  tfae_finish

end D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
