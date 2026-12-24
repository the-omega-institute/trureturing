/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingSelection
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingSelection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zero inheritance selects the product reading; identified zero partners the tensor one. -/

import D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization
import D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank

/-! Two selection principles among the marginal readings of several unit-quaternion cells.

A marginal reading of `N` cells has zero inheritance if a cell whose single-cell reading
vanishes forces the whole reading to vanish. For `N >= 1` this holds exactly when every flip
configuration of at least two cells reads zero against the configuration of ones, and exactly
when it is the product reading `prod_a (1 + <x a, y a>) / 2`, which is itself a marginal reading.

Every configuration `x` has a zero partner: flipping one cell of `x` gives a configuration that
reads zero against `x`. For `N >= 1` any two zero partners of every configuration read one against
each other exactly when this holds for the configuration of ones, exactly when some single-cell
flip reads one against every single-cell flip, and exactly when it is the tensor reading
`(1 + prod_a <x a, y a>) / 2`.

The hypothesis `N >= 1` is needed in both statements: for `N = 0` every nonnegative constant is a
marginal reading, every positive constant satisfies the first two conditions of each statement,
and the product and tensor readings are the constant one. -/

open scoped InnerProductSpace Quaternion symmDiff

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.TensorReadingCharacterization (tfae_tensorReading)
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank (tensorReading)
open D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank (productReading)

variable {N : ℕ}

/-- The single-cell reading of `1` against `-1` is zero. -/
private theorem kappa_one_neg_one : quaternionModel.kappa 1 (-1) = 0 := by
  change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
  rw [Unitary.coe_neg, inner_neg_right, OneMemClass.coe_one, real_inner_self_eq_norm_sq,
    norm_one]
  norm_num

/-- The configuration that is `-1` in one cell and `1` elsewhere is the flip of that cell. -/
private theorem mulSingle_neg_one (a : Fin N) :
    Pi.mulSingle a (-1 : unitary ℍ[ℝ]) = signFlip {a} := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp [signFlip]
  · simp [signFlip, hb]

/-- The product of two flip configurations is the flip of the symmetric difference. -/
private theorem signFlip_mul_signFlip (A B : Finset (Fin N)) :
    signFlip A * signFlip B = signFlip (A ∆ B) := by
  funext i
  simp only [Pi.mul_apply, signFlip, Finset.mem_symmDiff]
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]

/-- For `N >= 1` a marginal reading reads one at the pair of configurations of ones. -/
private theorem one_one {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}
    (hN : 1 ≤ N) (hκ : IsMarginalReading κ) : κ 1 1 = 1 := by
  have h := hκ.marginal ⟨0, hN⟩ 1
  rwa [Pi.mulSingle_one, quaternionModel.kappa_self] at h

/-- The product reading is the mixture of the uniform weights `2 ^ (-N)`. -/
private theorem productReading_eq_mixture :
    productReading N = mixture fun _ => (1 / 2 : ℝ) ^ N := by
  funext x y
  have h : ∀ a, quaternionModel.kappa (x a) (y a) =
      1 / 2 * (1 + ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) := fun a => by
    change (1 + _) / 2 = _
    ring
  simp only [productReading, mixture, h, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_one_add, Finset.powerset_univ, Finset.mul_sum]

/-- The product reading `prod_a (1 + <x a, y a>) / 2` of `N` cells is a marginal reading: it is the
mixture of the uniform weights `2 ^ (-N)`. -/
theorem isMarginalReading_productReading (N : ℕ) : IsMarginalReading (productReading N) := by
  refine ⟨fun g h x y => ?_, fun n p c => ?_, fun a v => ?_⟩
  · rw [productReading_eq_mixture, mixture_translate]
  · rw [productReading_eq_mixture]
    exact (gram_nonneg_mixture_iff _).mpr (fun _ => by positivity) n p c
  · rw [productReading, Fintype.prod_eq_single a fun b hb => by
      rw [Pi.one_apply, Pi.mulSingle_eq_of_ne hb, quaternionModel.kappa_self]]
    rw [Pi.one_apply, Pi.mulSingle_eq_same]

/-- Every configuration has a zero partner under a marginal reading: flipping one cell of `x`
gives a configuration that reads zero against `x`. -/
theorem eq_zero_mul_signFlip_singleton
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (x : Fin N → unitary ℍ[ℝ]) (a : Fin N) : κ x (x * signFlip {a}) = 0 := by
  have h := hκ.translate x 1 1 (signFlip {a})
  simp only [mul_one] at h
  rw [h, ← mulSingle_neg_one, hκ.marginal, kappa_one_neg_one]

/-- For `N >= 1` and a marginal reading of `N` cells the following are equivalent: zero
inheritance, that is, the reading of `x` and `y` is zero whenever the single-cell reading of some
cell of `x` and `y` vanishes; every flip configuration of at least two cells reads zero against
the configuration of ones; the reading is the product reading. -/
theorem tfae_zeroInheritance (hN : 1 ≤ N)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ) :
    List.TFAE [
      ∀ (a : Fin N) (x y : Fin N → unitary ℍ[ℝ]),
        quaternionModel.kappa (x a) (y a) = 0 → κ x y = 0,
      ∀ A : Finset (Fin N), 2 ≤ A.card → κ 1 (signFlip A) = 0,
      κ = productReading N] := by
  tfae_have 1 → 2 := by
    intro h1 A hA
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    refine h1 a 1 (signFlip A) ?_
    simp only [Pi.one_apply, signFlip, ha, ↓reduceIte, kappa_one_neg_one]
  tfae_have 2 → 3 := by
    intro h2
    have hne : ∀ A : Finset (Fin N), A ≠ ∅ → κ 1 (signFlip A) = 0 := by
      intro A hA
      rcases Nat.lt_or_ge A.card 2 with h | h
      · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
        simpa only [one_mul] using eq_zero_mul_signFlip_singleton hκ 1 a
      · exact h2 A h
    funext x y
    rw [hκ.eq_sum_flip x y, Finset.sum_eq_single (∅ : Finset (Fin N))
      (fun A _ hA => by rw [hne A hA, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), (signFlip_eq_one_iff ∅).mpr rfl, one_one hN hκ,
      one_mul]
    simp only [Finset.notMem_empty, ↓reduceIte]
    rfl
  tfae_have 3 → 1 := by
    intro h3 a x y h
    rw [h3]
    exact Finset.prod_eq_zero (Finset.mem_univ a) h
  tfae_finish

/-- For `N >= 1` and a marginal reading of `N` cells the following are equivalent: any two
zero partners of any configuration read one against each other; any two zero partners of the
configuration of ones read one against each other; some single-cell flip configuration reads one
against every single-cell flip configuration; the reading is the tensor reading. -/
theorem tfae_zeroPartner (hN : 1 ≤ N)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ) :
    List.TFAE [
      ∀ x y y' : Fin N → unitary ℍ[ℝ], κ x y = 0 → κ x y' = 0 → κ y y' = 1,
      ∀ y y' : Fin N → unitary ℍ[ℝ], κ 1 y = 0 → κ 1 y' = 0 → κ y y' = 1,
      ∃ a : Fin N, ∀ b : Fin N, κ (signFlip {a}) (signFlip {b}) = 1,
      κ = tensorReading N] := by
  have hz : ∀ a : Fin N, κ 1 (signFlip {a}) = 0 := fun a => by
    simpa only [one_mul] using eq_zero_mul_signFlip_singleton hκ 1 a
  tfae_have 1 → 2 := fun h1 => h1 1
  tfae_have 2 → 3 := fun h2 => ⟨⟨0, hN⟩, fun b => h2 _ _ (hz _) (hz b)⟩
  tfae_have 3 → 4 := by
    rintro ⟨a, h3⟩
    obtain ⟨c, hc, hκc⟩ := ((isMarginalReading_iff κ).mp hκ).exists
    have htot : ∑ S, c S = 1 := by
      have h := mixture_one_flip c ∅
      rw [(signFlip_eq_one_iff ∅).mpr rfl, ← hκc, one_one hN hκ] at h
      simpa only [Finset.inter_empty, Finset.card_empty, pow_zero, mul_one] using h.symm
    have hpair : ∀ b S, (-1 : ℝ) ^ (S ∩ ({a} ∆ {b})).card = -1 → c S = 0 := by
      intro b S hS
      have h := hκ.translate (signFlip {a}) 1 (signFlip {a}) (signFlip {b})
      rw [h3 b, mul_one, mul_one, signFlip_mul_signFlip, signFlip_mul_signFlip, symmDiff_self,
        Finset.bot_eq_empty, (signFlip_eq_one_iff ∅).mpr rfl, hκc, mixture_one_flip] at h
      have hsum : ∑ S, c S * (1 - (-1 : ℝ) ^ (S ∩ ({a} ∆ {b})).card) = 0 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, htot, h, sub_self]
      have hnn : ∀ S ∈ Finset.univ, 0 ≤ c S * (1 - (-1 : ℝ) ^ (S ∩ ({a} ∆ {b})).card) := by
        intro S _
        refine mul_nonneg (hc.nonneg S) ?_
        rcases neg_one_pow_eq_or ℝ (S ∩ ({a} ∆ {b})).card with h' | h' <;> rw [h'] <;> norm_num
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum S (Finset.mem_univ S)
      rw [hS] at h0
      linarith
    have hone : ∀ b S, (S ∩ ({a} ∆ {b})).card = 1 → c S = 0 := fun b S h =>
      hpair b S (by rw [h, pow_one])
    have hsupp : ∀ S, S ≠ ∅ → S ≠ Finset.univ → c S = 0 := by
      intro S hS hSu
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      obtain ⟨y, hy⟩ := not_forall.mp fun h => hSu (Finset.eq_univ_iff_forall.mpr h)
      by_cases ha : a ∈ S
      · refine hone y S (Finset.card_eq_one.mpr ⟨a, ?_⟩)
        ext i
        simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
          · rfl
          · exact absurd hi hy
        · rintro rfl
          exact ⟨ha, Or.inl ⟨rfl, fun h => hy (h ▸ ha)⟩⟩
      · refine hone x S (Finset.card_eq_one.mpr ⟨x, ?_⟩)
        ext i
        simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
          · exact absurd hi ha
          · rfl
        · rintro rfl
          exact ⟨hx, Or.inr ⟨rfl, fun h => ha (h ▸ hx)⟩⟩
    have he : c ∅ = 1 / 2 := by
      have hs := hc.sum_notMem a
      rwa [Finset.sum_eq_single_of_mem (s := Finset.univ.filter fun S => a ∉ S) ∅ (by simp)
        (fun S hS hSe => hsupp S hSe fun h => (Finset.mem_filter.mp hS).2
          (h ▸ Finset.mem_univ a))] at hs
    have h5 := sum_mixture_one_flip c ∅
    simp only [Finset.empty_inter, Finset.card_empty, pow_zero, one_mul] at h5
    have ht := (tfae_tensorReading hN κ).out 2 3
    refine ht.1 ⟨hκ, ?_⟩
    rw [hκc, h5, he]
    linarith
  tfae_have 4 → 1 := by
    intro h4 x y y' hy hy'
    have ht := (tfae_tensorReading hN κ).out 3 1
    have hg := (ht.1 h4).2.2
    have hd : ∀ z, κ z z = 1 := fun z => by
      rw [h4, tensorReading]
      simp only [real_inner_self_eq_norm_sq, CStarRing.norm_coe_unitary, one_pow,
        Finset.prod_const_one]
      norm_num
    have hs : ∀ z w, κ z w = κ w z := fun z w => by
      rw [h4, tensorReading, tensorReading]
      simp only [real_inner_comm]
    have g1 := hg 3 ![x, y, y'] ![2, 1, 1]
    have g2 := hg 2 ![y, y'] ![1, -1]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd, hs y x, hs y' x, hs y' y, hy,
      hy'] at g1 g2
    linarith
  tfae_finish

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
